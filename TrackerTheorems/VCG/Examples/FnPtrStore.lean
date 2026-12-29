/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.ReachMember
import TrackerTheorems.VCG.Changes
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.Examples.CallFacts

/-!
# Function pointers stored and called through over the frame

The assignment rules take a function pointer (`AsgVal` with chunk
`.fnPtr`, `asgL_fnPtr`), and the call rules take a callee designated
through one (`FnG.src_deref`). The examples below use nauty.c's shapes,
with `int (*)(int)` members (`tPF`) of a structure `e`:

* `e.i = e.j;`: the pointer to a function `fb` that member `j` holds is
  stored into member `i`, of a block below the frame's entry memory's
  `next` (`reach_vcg_assignLt`), and member `i` then reads it back in the
  frame after the store. This is `dispatch.refine = dispatch.refine1;`,
  nauty.c:277.
* `e.i = 0;`: the null pointer constant, converted (`nullToPointer`), is
  stored the same way, and member `i` then reads `.addr 0`.
* `(*e.j)(a, b, c, d);`: a call through the pointer that member `j`
  holds, of type `void (*)(int, int, int, int)`, over the frame
  (`reach_vcg_callGStmt`). This is
  `(*dispatch.check)(WORDSIZE,m,n,NAUTYVERSIONID);`, nauty.c:352.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples.CallEx

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {e : Ast.Expr} {c : CompositeId} {i j : Nat} {l₁ l₂ l₃ l₄ : SrcPos} {b : BlockId} {off off' : Nat}

/-- Member `i` of `e`, an `int (*)(int)` lvalue. -/
abbrev mbF (e : Ast.Expr) (c : CompositeId) (i : Nat) (l : SrcPos) : Ast.Expr := .mk (.member e c i) tPF .lvalue l

/-- What the frame after a pointer store into a block below its entry
memory's `next` (`reach_vcg_assignLt`) gives of that block: it reads back
the stored pointer, as the frame's memory has the entry memory's blocks
below `next` (`ChainB.blocks_lt`). -/
theorem ptrAt_storeLt {M' : Mem} {q : Ptr} (hF : FrB heap L (VerifiedCC.Logic.setMem m₀ b off (ptrFrags q)) A S M')
    (hb : b < m₀.next) (hr : ReadAt m₀ b off 8 8) : PtrAt M' b off q := by
  have e := hF.base.chain.blocks_lt (b := b) (by simpa using hb)
  unfold PtrAt; rw [ptrCellAt_of_blocks e]; exact ptrCellAt_storePtrMem hr q

/-- A slot of the frame's memory in a block below its entry memory's
`next` is readable in the entry memory too. -/
theorem readAt_lt (hF : FrB heap L m₀ A S M) (hb : b < m₀.next) (hs : SlotAt M b off 8 8) : ReadAt m₀ b off 8 8 := by
  obtain ⟨blk, hb', hok⟩ := hs.readAt
  exact ⟨blk, (hF.base.chain.blocks_lt hb).symm.trans hb', hok⟩

/-- **`e.i = e.j;`, a function's pointer** (nauty.c:277's shape, into
`dispatch`, a static below the frame's entry memory's `next`): the store
writes the pointer's fragments; the continuation gets the frame after it
(`reach_vcg_assignLt`), in which member `i` reads the pointer back. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {fb : BlockId}
    (hl : locVal ⟨L, A⟩ M (mbF e c i l₁) = some (.blk b off .whole))
    (hl' : locVal ⟨L, A⟩ M (mbF e c j l₂) = some (.blk b off' .whole))
    (hv : volFree ⟨L, A⟩ (mbF e c i l₁) = true) (hv' : volFree ⟨L, A⟩ (mbF e c j l₂) = true)
    (hs : SlotAt M b off 8 8) (hc : PtrAt M b off' (.blk fb 0 .whole)) (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (mbF e c i l₁)
      (.mk (.conv .lvalue (mbF e c j l₂) false false []) tPF .rvalue l₃)) tPF .rvalue l₄)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off (ptrFrags (.blk fb 0 .whole))) A S M' →
      PtrAt M' b off (.blk fb 0 .whole) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (mbF e c i l₁) (.mk (.conv .lvalue (mbF e c j l₂) false false []) tPF .rvalue l₃))
        tPF .rvalue l₄)) k A stk M, log) := by
  have hacc : accessOf L.target (L.enums A.unit) tPF = some (.fnPtr, 8) := by rw [hT]; rfl
  exact reach_vcg_assignLt hIK hF (asgL_fnPtr hl hv rfl hacc hs (pv_memberPtr hl' rfl hv' hacc (.inr rfl) hc))
    hb hsh hKb hK hI
    fun M' hF' _ _ hI' => h M' hF' (ptrAt_storeLt hF' hb (readAt_lt hF hb hs)) hI'

/-- **`e.i = 0;`, the null pointer** (the null pointer constant converted
to `int (*)(int)`), into a block below the frame's entry memory's `next`:
the continuation gets the frame after the store, in which member `i`
reads `.addr 0`. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hl : locVal ⟨L, A⟩ M (mbF e c i l₁) = some (.blk b off .whole))
    (hv : volFree ⟨L, A⟩ (mbF e c i l₁) = true) (hs : SlotAt M b off 8 8) (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (mbF e c i l₁)
      (.mk (.conv .nullToPointer (cI 0 l₂) false false []) tPF .rvalue l₃)) tPF .rvalue l₄)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off (ptrFrags (.addr 0))) A S M' →
      PtrAt M' b off (.addr 0) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (mbF e c i l₁)
        (.mk (.conv .nullToPointer (cI 0 l₂) false false []) tPF .rvalue l₃)) tPF .rvalue l₄)) k A stk M, log) := by
  have hacc : accessOf L.target (L.enums A.unit) tPF = some (.fnPtr, 8) := by rw [hT]; rfl
  have hn : ptrVal ⟨L, A⟩ M (.mk (.conv .nullToPointer (cI 0 l₂) false false []) tPF .rvalue l₃) = some (.addr 0) := by
    simp [ptrVal, pureVal, ptrDst]; rfl
  exact reach_vcg_assignLt hIK hF (asgL_fnPtr hl hv rfl hacc hs hn) hb hsh hKb hK hI
    fun M' hF' _ _ hI' => h M' hF' (ptrAt_storeLt hF' hb (readAt_lt hF hb hs)) hI'

/-- `void`. -/
abbrev tV : QualType := .mk .void {} none
/-- nauty's `check`: `void (int, int, int, int)`, with a prototype. -/
abbrev vFty : FunType := .mk tV [tI, tI, tI, tI] false true
/-- `void (*)(int, int, int, int)`. -/
abbrev tPV : QualType := .mk (.pointer (.mk (.function vFty) {} none)) {} none

/-- **`(*e.j)(a, b, c, d);`, a call through a function pointer member**
of nauty's `check` prototype over the frame (nauty.c:352's shape): the
designator is `FnG.src_deref` of the member's pointer (`pv_memberPtr`),
and `reach_vcg_callGStmt` applies as for a direct call. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) (hF : FrB true L m₀ A S M)
    {u : Nat} {sym : String} {d : FunctionDecl} {bd : FunctionBody} {fb : BlockId} {a₁ a₂ a₃ a₄ : Ast.Expr}
    {vs : List Val} {sb : Bool} {l₅ : SrcPos}
    {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hl' : locVal ⟨L, A⟩ M (.mk (.member e c j) tPV .lvalue l₂) = some (.blk b off' .whole))
    (hv' : volFree ⟨L, A⟩ (.mk (.member e c j) tPV .lvalue l₂) = true) (hc : PtrAt M b off' (.blk fb 0 .whole))
    (hS : OpenSpec L E I W u d bd Pre fun log vs m w log' M' => KeepsOn m M' [] [] ∧ R log vs m w log' M')
    (hstk : Internal stk) (hk : CallOK L A u sym d bd vFty fb #[a₁, a₂, a₃, a₄] vs M) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (callGE (.mk (.conv .functionDecay (.mk (.deref
      (.mk (.conv .lvalue (.mk (.member e c j) tPV .lvalue l₂) false false []) tPV .rvalue l₃) sb)
        (.mk (.function vFty) {} none) .lvalue l₄) false false []) tPV .rvalue l₅)
      #[a₁, a₂, a₃, a₄] vFty false tV .rvalue l₁)) k A stk M, log))
    (hpre : Pre log vs M) (hsc : ∀ w log' M', R log vs M w log' M' → ScalarVal w)
    (hav : argVals ⟨L, A⟩ M [a₁, a₂, a₃, a₄] = some vs)
    (h : ∀ w log' M', R log vs M w log' M' → ∀ cs, FrB true L (overlay m₀ M' [] cs) A (forget S []) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (callGE (.mk (.conv .functionDecay (.mk (.deref
        (.mk (.conv .lvalue (.mk (.member e c j) tPV .lvalue l₂) false false []) tPV .rvalue l₃) sb)
        (.mk (.function vFty) {} none) .lvalue l₄) false false []) tPV .rvalue l₅)
        #[a₁, a₂, a₃, a₄] vFty false tV .rvalue l₁)) k A stk M, log) := by
  have hacc : accessOf L.target (L.enums A.unit) tPV = some (.fnPtr, 8) := by rw [hT]; rfl
  exact reach_vcg_callGStmt hF hS hstk hk hIK hK hI hpre (fun w log' M' hpo => hsc w log' M' hpo.2)
    (FnG.src_deref (pv_memberPtr hl' rfl hv' hacc (.inr rfl) hc)) hav
    [] (fun _ _ _ hpo => ⟨[], hpo.1⟩)
    fun w log' M' _ hpo _ hF' hI' => h w log' M' hpo.2 _ hF' hI'

end

end VerifiedCC.Logic.VCG.Examples
