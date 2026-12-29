/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolTyped
import VerifiedCC.Proof.Lower.CatchUp

/-!
# The accesses `VolAccAt` does not cover are outside `Typed`, at every flag

Volatile part (c), c-2a-iii-2 (coordinator ruling Q3; issue #1225):
c-2a-ii's `OrdAccess`, and so `VolAccAt`, does not cover bit-field
accesses (`C.BFTouch`, `C.RedUB.volBitField`), the `va_list` access of
`va_end` (`C.vaAccessed`, `C.RedUB.volVa`;
`va_start`'s store is covered since varargs-defs PR 1b-ii,
`OrdAccess.va`, `va_arg`'s since varargs PR 2-i, `OrdAccess.vaArg`, and
`va_copy`'s since varargs PR 3, `OrdAccess.vaCopy`) and the stores of a compound literal
(`C.Red.litStore`, `litStoreBF`). `va_end` is typed at every flag: it
updates no byte, and its volatile case is `C.RedUB.volVa`. Bit-fields
and compound literals stay refused at `vol := true`:
`Typed` types no bit-field member or compound literal node at any flag (`typed_not_uncovered`,
`lvalue_not_uncovered`), so a redex whose nodes are typed has no
bit-field access (`bfAccessed_typed`), no `va_list` access
other than a `va_start`, `va_end`, `va_copy` or `va_arg`'s (`vaAccessed_typed`; their
volatile access is `C.RedUB.volVa`, undefined) and is no compound literal (`not_lit_typed`). The
runtime typing facts (`TRAt`, of a node's `SrcTAt`) carry the same: a
node they type is no uncovered one, also as the right operand of a
structure or union assignment (`AggSrcT`, an lvalue conversion;
`srcT_not_uncovered`), so `bfAccessed_tr`, `vaAccessed_tr` and
`not_lit_tr` hold of a redex with them. This
is a completeness limit (extending `OrdAccess` is #1225), not a
volatile-specific refusal: `Typed` refuses these nodes at `vol := false`
too.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend
variable {bf : Bool}

/-- The nodes of the accesses `VolAccAt` does not cover that `Typed`
refuses: a bit-field member and a compound literal (`va_start` and
`va_end` are typed since varargs-defs PR 1b, `va_arg` since varargs PR 2
and `va_copy` since varargs-defs PR 3: a volatile `va_list` access by
them is `C.RedUB.volVa`, an undefined redex). -/
def Uncovered : ExprNode → Prop
  | .bitField .. | .compoundLit .. => True
  | _ => False

section
variable {Y : Typed.Ctx} {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {fl vla vol am : Bool}

/-- **`Typed` types no node of the uncovered accesses as an expression**,
at any flag. -/
theorem typed_not_uncovered (h : Typed.expr Y (.mk n ty c l) fl vla vol am = true) (hu : Uncovered n) : False := by
  cases n <;> simp only [Uncovered] at hu
  all_goals first
    | (cases fl <;> cases vla <;> cases am <;> simp [Typed.expr, Typed.node', Typed.fltNode] at h; done)

/-- **Nor as an lvalue.** -/
theorem lvalue_not_uncovered (h : Typed.lvalue Y (.mk n ty c l) fl vla vol am = true) (hu : Uncovered n) : False := by
  cases n <;> simp only [Uncovered] at hu
  all_goals (try subst hu) <;> simp [Typed.lvalue] at h

theorem callee_not_uncovered (h : Typed.callee Y (.mk n ty c l) = true) (hu : Uncovered n) : False := by
  cases n <;> simp only [Uncovered] at hu
  all_goals (try subst hu) <;> simp [Typed.callee] at h

/-- A node typed at the flags as an expression, an lvalue or a callee:
the typing facts a runtime node carries (`SrcTAt`, at any `vol`). -/
def NodeTypedAt (Y : Typed.Ctx) (fl vla vol am : Bool) (n : ExprNode) (ty : QualType) : Prop :=
  ∃ c l, Typed.expr Y (.mk n ty c l) fl vla vol am = true ∨ Typed.lvalue Y (.mk n ty c l) fl vla vol am = true ∨
    Typed.callee Y (.mk n ty c l) = true

theorem nodeTyped_not_uncovered (h : NodeTypedAt Y fl vla vol am n ty) (hu : Uncovered n) : False := by
  obtain ⟨c, l, h | h | h⟩ := h
  · exact typed_not_uncovered h hu
  · exact lvalue_not_uncovered h hu
  · exact callee_not_uncovered h hu

/-- A bit-field access's lvalue is an operand of the redex, a bit-field node. -/
theorem bfAccessed_some {r : C.RExpr} {x c i bty p} (h : C.bfAccessed r = some (x, c, i, bty, p)) :
    ∃ n ty k ks, r = .op n ty (k :: ks) ∧ ∃ fp, k = .op (.bitField x c i) bty [.loc p fp] := by
  unfold C.bfAccessed at h
  split at h <;> cases h <;> exact ⟨_, _, _, _, rfl, _, rfl⟩

/-- **No bit-field access** (`C.bfAccessed`, so no `C.RedUB.volBitField`)
at a redex whose operands' nodes are typed. -/
theorem bfAccessed_typed {kids : List C.RExpr}
    (hk : ∀ k ∈ kids, ∀ n' ty' ks, k = .op n' ty' ks → NodeTypedAt Y fl vla vol am n' ty') :
    C.bfAccessed (.op n ty kids) = none := by
  rcases h : C.bfAccessed (.op n ty kids) with _ | ⟨x, c, i, bty, p⟩
  · rfl
  · obtain ⟨_, _, k, ks, he, fp, rfl⟩ := bfAccessed_some h
    cases he
    exact (nodeTyped_not_uncovered (hk _ (List.mem_cons_self ..) _ _ _ rfl) trivial).elim

/-- **No `va_list` access** (`C.vaAccessed`, so no `C.RedUB.volVa`) at a
redex whose node is typed, other than a `va_start`, `va_end`, `va_copy` or `va_arg`. -/
theorem vaAccessed_typed {kids : List C.RExpr} (h : NodeTypedAt Y fl vla vol am n ty)
    (hn : ∀ b args nm fe, n = .builtin b args nm fe → b ≠ .vaStart ∧ b ≠ .vaEnd ∧ b ≠ .vaCopy) (hva : ∀ ap, n ≠ .vaArg ap) :
    C.vaAccessed (.op n ty kids) = [] := by
  unfold C.vaAccessed
  split
  all_goals first
    | rfl
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).1 rfl)
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).2.1 rfl)
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).2.2 rfl)
    | (exfalso; rename_i heq; cases heq; exact hva _ rfl)

/-- **No compound literal** (so no `C.Red.litStore`, `litStoreBF`, nor
their undefinedness) at a redex whose node is typed. -/
theorem not_lit_typed (h : NodeTypedAt Y fl vla vol am n ty) : ∀ x st, n ≠ .compoundLit x st := by
  rintro x st rfl; exact nodeTyped_not_uncovered h trivial


/-- **A node with the runtime typing facts is no uncovered access**
(`SrcTAt`, at any `vol`): one typed as an expression, an lvalue or a
callee (`nodeTyped_not_uncovered`), or the right operand of a structure
or union assignment (`AggSrcT`), an lvalue conversion. -/
theorem srcT_not_uncovered {am mem : Bool} {vo : Bool} (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk n ty c l) false) (hu : Uncovered n) : False := by
  rcases h with h | h | h | ⟨_, _, _, _, _, _, _, _, he, -⟩ | ⟨⟨⟩, -⟩
  · exact typed_not_uncovered h hu
  · exact lvalue_not_uncovered h hu
  · exact callee_not_uncovered h hu
  · simp only [Ast.Expr.mk.injEq] at he
    rw [he.1] at hu; exact hu

/-- The same of a runtime node (`TRAt`). This and its consequences
(`bfAccessed_tr`, `vaAccessed_tr`, `not_lit_tr`) are the interface for
the lowering invariant's consumers, which hold `TRAt`: `NodeTypedAt` and
its `_typed` lemmas stay the interface of the source typing, without the
`AggSrcT` arm. They have no consumer in the lowering proof yet; the
first one wires them. -/
theorem tr_not_uncovered {am mem : Bool} {vo : Bool} {kids : List C.RExpr} (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op n ty kids) false) (hu : Uncovered n) :
    False := by
  cases h with
  | op hs _ => obtain ⟨_, _, hs⟩ := hs; exact srcT_not_uncovered hs hu

/-- **No bit-field access** at a redex with the runtime typing facts. -/
theorem bfAccessed_tr {am mem : Bool} {vo : Bool} {kids : List C.RExpr} (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op n ty kids) false) :
    C.bfAccessed (.op n ty kids) = none := by
  rcases hb : C.bfAccessed (.op n ty kids) with _ | ⟨x, c, i, bty, p⟩
  · rfl
  · obtain ⟨_, _, k, ks, he, fp, rfl⟩ := bfAccessed_some hb
    cases he
    exact (tr_not_uncovered ((tr_op h).2 _ (List.mem_cons_self ..)) trivial).elim

/-- **No `va_list` access** at a redex with the runtime typing facts,
other than a `va_start`, `va_end`, `va_copy` or `va_arg`'s (as `vaAccessed_typed`). -/
theorem vaAccessed_tr {am mem bf : Bool} {vo : Bool} {kids : List C.RExpr} (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op n ty kids) bf)
    (hn : ∀ b args nm fe, n = .builtin b args nm fe → b ≠ .vaStart ∧ b ≠ .vaEnd ∧ b ≠ .vaCopy) (hva : ∀ ap, n ≠ .vaArg ap) :
    C.vaAccessed (.op n ty kids) = [] := by
  unfold C.vaAccessed
  split
  all_goals first
    | rfl
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).1 rfl)
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).2.1 rfl)
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).2.2 rfl)
    | (exfalso; rename_i heq; cases heq; exact hva _ rfl)

/-- **No compound literal** at a redex with the runtime typing facts. -/
theorem not_lit_tr {am mem : Bool} {vo : Bool} {kids : List C.RExpr} (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op n ty kids) false) :
    ∀ x st, n ≠ .compoundLit x st := by
  rintro x st rfl; exact tr_not_uncovered h trivial

end

end VerifiedCC.Proof.Lower
