/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.ReachAsg
import TrackerTheorems.VCG.ReachAssignAgg

/-!
# Members: `p->f` and `s.f` as a value and as a store; stores below the frame

The semantics already reads a member: `pureVal` and `ptrVal` load
`.conv .lvalue (.member e c i)` at `locVal` of the member, and `locVal`
of a member is `memberPtr` of the designator's `locVal`, which for
`.deref p` is `ptrVal p`. A store through any lvalue whose `locVal` is a
block pointer is `AsgL` (`asgL_int`, `asgL_ptr`), with its Reach twin
`reach_assignLStmt`. What is added here:

* `memberPtr_of_add`, `locVal_memberDeref`: the member's designator, for a
  member of `*p` with `p` a block pointer (`p->f`);
* `locVal_var`, `locVal_derefV`, `locVal_memberV` (`@[c_val]`): a
  designator's place, one constructor at a time (a variable, `*p`, a
  member of any designator), for `c_val`'s `locVal` goals;
* `pv_memberInt`, `pv_memberPtr` (`@[c_val]`): a member's value, read
  from its cell (integer, or a data or function pointer), the member of
  any designator whose `locVal` is known;
* `reach_vcg_assignLt`: the statement `lhs = rhs;` through an lvalue
  designating a block below the frame's entry memory's `next` (an object
  the caller owns or reaches, as `options` and `stats` for `densenauty`,
  or a static), unshared and not protected; `reach_vcg_assignAggLt`: a
  structure assignment `lhs = src;` into such a block (`dispatch =
  *(options->dispatch)`). The frame is carried with its entry memory
  written too (`Fr.setMem_lt`), and the continuation is given `hK` again
  at the new entry memory, so later frame rules find it by assumption.
  Neither is `@[c_stmt]`: `hb`, `hsh` and `¬ K b` are the caller's facts.

Drafted by WP5 for nauty's `densenauty` and `nauty()`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {X : Ctx} {m : Mem}

/-- **The member `i` of a composite at a block pointer**: its offset added,
when the composite is complete, the member within it, and the whole
composite within the block (`addPtr`). -/
theorem memberPtr_of_add {c : CompositeId} {i : Nat} {b : BlockId} {off : Nat} {s : PtrSub} {mb : Member} {sz : Nat}
    (hmb : memberOf (X.L.comps X.act.unit) c i = some mb) (hsz : compSize (X.L.comps X.act.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr m (.blk b off s) sz).isSome) :
    memberPtr X m c i (.blk b off s) = some (.blk b (off + mb.offset) s) := by
  simp only [memberPtr, hmb, hsz]
  simp [hle, hadd]

/-- **`p->f`'s designator** (`(*p).f`): the member of `p`'s value. -/
theorem locVal_memberDeref {p : Ast.Expr} {sb : Bool} {dt t : QualType} {l₀ l : SrcPos} {c : CompositeId} {i : Nat}
    {b : BlockId} {off : Nat} {s : PtrSub} {mb : Member} {sz : Nat}
    (hp : ptrVal X m p = some (.blk b off s))
    (hmb : memberOf (X.L.comps X.act.unit) c i = some mb) (hsz : compSize (X.L.comps X.act.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr m (.blk b off s) sz).isSome) :
    locVal X m (.mk (.member (.mk (.deref p sb) dt .lvalue l₀) c i) t .lvalue l) = some (.blk b (off + mb.offset) s) := by
  simp only [locVal, hp]
  exact memberPtr_of_add hmb hsz hle hadd

/-- **`*p`'s designator**, at `p`'s value (`locVal_deref`), in the
`locVal … = some _` form `c_val` searches. -/
theorem locVal_derefV {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {q : Ptr}
    (hp : ptrVal X m p = some q) : locVal X m (.mk (.deref p sb) t .lvalue l) = some q := by
  rw [locVal_deref, hp]

/-- **`e.f`'s designator**: the member of `e`'s place, for any designator
`e` (a variable, `*p`, another member). -/
theorem locVal_memberV {e : Ast.Expr} {t : QualType} {l : SrcPos} {c : CompositeId} {i : Nat}
    {b : BlockId} {off : Nat} {s : PtrSub} {mb : Member} {sz : Nat}
    (he : locVal X m e = some (.blk b off s))
    (hmb : memberOf (X.L.comps X.act.unit) c i = some mb) (hsz : compSize (X.L.comps X.act.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr m (.blk b off s) sz).isSome) :
    locVal X m (.mk (.member e c i) t .lvalue l) = some (.blk b (off + mb.offset) s) := by
  rw [locVal_member, he]
  exact memberPtr_of_add hmb hsz hle hadd

/-- **An integer member's value**, read from its cell. -/
theorem pv_memberInt {e : Ast.Expr} {c : CompositeId} {i : Nat} {t ty : QualType} {cat : ValueCat} {l l' : SrcPos}
    {f₁ f₂ : Bool} {rp} {b : BlockId} {off : Nat} {s : PtrSub} {n : Nat} {sg : Bool} {al : Nat} {v : Int}
    (hl : locVal X m (.mk (.member e c i) t .lvalue l) = some (.blk b off s))
    (ht : intTy t = true) (hv : volFree X (.mk (.member e c i) t .lvalue l) = true)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n sg, al))
    (hc : cellValAt m b off n sg al = some v) :
    pureVal X m (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) f₁ f₂ rp) ty cat l') = some v := by
  simp only [pureVal, ht, hv, Bool.and_self, ↓reduceIte, hl, hacc]
  exact hc

/-- **A pointer member's value** (a data or a function pointer), read
from its cell. -/
theorem pv_memberPtr {e : Ast.Expr} {c : CompositeId} {i : Nat} {t ty : QualType} {cat : ValueCat} {l l' : SrcPos}
    {f₁ f₂ : Bool} {rp} {b : BlockId} {off : Nat} {s : PtrSub} {ch : Chunk} {al : Nat} {q : Ptr}
    (hl : locVal X m (.mk (.member e c i) t .lvalue l) = some (.blk b off s))
    (ht : ptrTy t = true) (hv : volFree X (.mk (.member e c i) t .lvalue l) = true)
    (hacc : accessOf X.L.target (X.L.enums X.act.unit) t = some (ch, al)) (hch : ch = .ptr ∨ ch = .fnPtr)
    (hc : ptrCellAt m b off al = some q) :
    ptrVal X m (.mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) f₁ f₂ rp) ty cat l') = some q := by
  rcases hch with rfl | rfl <;>
  · simp only [ptrVal, ht, hv, Bool.and_self, ↓reduceIte, hl, hacc]
    exact hc

end

attribute [c_val] pv_memberInt pv_memberPtr locVal_var locVal_derefV locVal_memberV


section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`lhs = rhs;` through an lvalue designating a block below the
caller's `next`** (`p->f = v;` for a `p` the caller passed), the block
unshared and not protected: the frame holds after the write, made on
both sides. The continuation knows the frame and that every block but
`b` is as it was, with every field but the blocks (`KeptOut`);
`reach_vcg_assignAt`'s continuation runs at the written memory itself. -/
theorem reach_vcg_assignLt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk}
    {al : Nat} {w : Val} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs b off c al w bs) (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S M' → KeptOut [b] M M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_assignLStmt hIK ha hKb hI
    (h _ (hF.setMem_lt hb hsh off bs (ha.ambJoin hF.base.ok)) (keptOut_setMem _ _ _ _) (by simpa using hK))

/-- **A structure assignment `lhs = src;` into a block below the frame's
entry memory's `next`** (`dispatch = *(options->dispatch)`, into a
static), the block unshared and not protected (`reach_assignAggStmt`):
the frame holds after the copy, made on both sides. As with
`reach_vcg_assignLt`, `reach_vcg_assignAggAt` keeps the written memory. -/
theorem reach_vcg_assignAggLt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs src : Ast.Expr}
    {b off b' off' n al : Nat} {bs : List AByte} (ha : AsgAgg ⟨L, A⟩ M lhs src b off b' off' n al bs)
    (hb : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {cst fe : Bool}
    {rp : List ConvKind} {ty ty' : QualType} {rc cat : ValueCat} {rl loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S M' → KeptOut [b] M M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) ty rc rl)) ty' cat loc)) k A stk M, log) :=
  reach_assignAggStmt hIK ha hKb hI
    (h _ (hF.setMem_lt hb hsh off bs (hF.base.ok.ambJoin_read ha.read ha.bytes)) (keptOut_setMem _ _ _ _)
      (by simpa using hK))

end

end VerifiedCC.Logic.VCG
