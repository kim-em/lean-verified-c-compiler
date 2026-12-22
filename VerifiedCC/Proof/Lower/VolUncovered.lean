/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.VolTyped

/-!
# The accesses `VolAccAt` does not cover are outside `Typed`, at every flag

Volatile part (c), c-2a-iii-2 (coordinator ruling Q3; issue #1225):
c-2a-ii's `OrdAccess`, and so `VolAccAt`, does not cover bit-field
accesses (`C.BFTouch`, `C.RedUB.volBitField`), the `va_list` accesses of
`va_arg`, `va_copy` and `va_end` (`C.vaAccessed`, `C.RedUB.volVa`;
`va_start`'s store is covered since varargs-defs PR 1b-ii,
`OrdAccess.va`) and the stores of a compound literal
(`C.Red.litStore`, `litStoreBF`). `va_end` is typed at every flag: it
updates no byte, and its volatile case is `C.RedUB.volVa`. Bit-fields,
compound literals, `va_arg` and `va_copy` stay refused at `vol := true`:
`Typed` types no bit-field member, compound literal, `va_arg` or
`va_copy` node at any flag (`typed_not_uncovered`,
`lvalue_not_uncovered`), so a redex whose nodes are typed has no
bit-field access (`bfAccessed_typed`), no `va_list` access
other than a `va_start` or `va_end`'s (`vaAccessed_typed`; their
volatile access is `C.RedUB.volVa`, undefined) and is no compound literal (`not_lit_typed`). This
is a completeness limit (extending `OrdAccess` is #1225), not a
volatile-specific refusal: `Typed` refuses these nodes at `vol := false`
too.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

/-- The nodes of the accesses `VolAccAt` does not cover that `Typed`
refuses: a bit-field member, a compound literal, `va_arg` and `va_copy`
(`va_start` and `va_end` are typed since varargs-defs PR 1b: a volatile
`va_list` access by them is `C.RedUB.volVa`, an undefined redex). -/
def Uncovered : ExprNode → Prop
  | .bitField .. | .compoundLit .. | .vaArg _ => True
  | .builtin b _ _ _ => b = .vaCopy
  | _ => False

section
variable {Y : Typed.Ctx} {n : ExprNode} {ty : QualType} {c : ValueCat} {l : SrcPos} {fl vla vol : Bool}

/-- **`Typed` types no node of the uncovered accesses as an expression**,
at any flag. -/
theorem typed_not_uncovered (h : Typed.expr Y (.mk n ty c l) fl vla vol = true) (hu : Uncovered n) : False := by
  cases n <;> simp only [Uncovered] at hu
  all_goals first
    | (cases fl <;> cases vla <;> simp [Typed.expr, Typed.node', Typed.fltNode] at h; done)
    | (rename_i b args _ _
       obtain ⟨as⟩ := args
       subst hu; rcases as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> cases fl <;> cases vla <;>
         simp +decide [Typed.expr, Typed.node', Typed.fltNode, Typed.bitBuiltinOk] at h)

/-- **Nor as an lvalue.** -/
theorem lvalue_not_uncovered (h : Typed.lvalue Y (.mk n ty c l) fl vla vol = true) (hu : Uncovered n) : False := by
  cases n <;> simp only [Uncovered] at hu
  all_goals (try subst hu) <;> simp [Typed.lvalue] at h

theorem callee_not_uncovered (h : Typed.callee Y (.mk n ty c l) = true) (hu : Uncovered n) : False := by
  cases n <;> simp only [Uncovered] at hu
  all_goals (try subst hu) <;> simp [Typed.callee] at h

/-- A node typed at the flags as an expression, an lvalue or a callee:
the typing facts a runtime node carries (`SrcTAt`, at any `vol`). -/
def NodeTypedAt (Y : Typed.Ctx) (fl vla vol : Bool) (n : ExprNode) (ty : QualType) : Prop :=
  ∃ c l, Typed.expr Y (.mk n ty c l) fl vla vol = true ∨ Typed.lvalue Y (.mk n ty c l) fl vla vol = true ∨
    Typed.callee Y (.mk n ty c l) = true

theorem nodeTyped_not_uncovered (h : NodeTypedAt Y fl vla vol n ty) (hu : Uncovered n) : False := by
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
    (hk : ∀ k ∈ kids, ∀ n' ty' ks, k = .op n' ty' ks → NodeTypedAt Y fl vla vol n' ty') :
    C.bfAccessed (.op n ty kids) = none := by
  rcases h : C.bfAccessed (.op n ty kids) with _ | ⟨x, c, i, bty, p⟩
  · rfl
  · obtain ⟨_, _, k, ks, he, fp, rfl⟩ := bfAccessed_some h
    cases he
    exact (nodeTyped_not_uncovered (hk _ (List.mem_cons_self ..) _ _ _ rfl) trivial).elim

/-- **No `va_list` access** (`C.vaAccessed`, so no `C.RedUB.volVa`) at a
redex whose node is typed, other than a `va_start` or `va_end`. -/
theorem vaAccessed_typed {kids : List C.RExpr} (h : NodeTypedAt Y fl vla vol n ty)
    (hn : ∀ b args nm fe, n = .builtin b args nm fe → b ≠ .vaStart ∧ b ≠ .vaEnd) :
    C.vaAccessed (.op n ty kids) = [] := by
  unfold C.vaAccessed
  split
  all_goals first
    | rfl
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).1 rfl)
    | (exfalso; rename_i heq; cases heq; exact (hn _ _ _ _ rfl).2 rfl)
    | (exfalso; rename_i heq; cases heq; exact nodeTyped_not_uncovered h (by simp [Uncovered]))

/-- **No compound literal** (so no `C.Red.litStore`, `litStoreBF`, nor
their undefinedness) at a redex whose node is typed. -/
theorem not_lit_typed (h : NodeTypedAt Y fl vla vol n ty) : ∀ x st, n ≠ .compoundLit x st := by
  rintro x st rfl; exact nodeTyped_not_uncovered h trivial

end

end VerifiedCC.Proof.Lower
