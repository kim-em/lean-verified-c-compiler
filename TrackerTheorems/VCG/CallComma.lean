/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallAsgCmp
import TrackerTheorems.VCG.ReachPtrCompound

/-!
# `A, B` as an operand under a wrapper

`A, B` (C11 6.5.17p2): `A` runs, a sequence point follows (a store `A` left pending is made
before `B` starts, `Red.commaL`), then `B` runs and gives the value. As an operand of `||` or `&&`
(`OpReach`) with `B` pure, it ends with no pending store, at the memory where `A` is done.

* `peForms`: the partial evaluations of a pure integer expression, as `Forms` (memory kept).
* `reach_wForms`: an evaluation over `Forms` under a wrapper with no pending store runs to its
  done forms (`reach_forms` under a wrapper), its forms not pending stores at the root.
* `OpReach.commaPure`: `A, B` is an operand, `A` any `Forms` whose done forms are values at one
  memory `m₁`, `B` pure with a value at `m₁` (`commaForms`).
* `OpReach.asgComma`: `(lhs = R, B)`, the assignment through an lvalue (`AsgL`) into a block
  not protected; naugraph.c:206's `(split1 = hint, ISELEMENT(active,split1))`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **The partial evaluations of a pure integer expression** are `Forms`, at one memory. -/
theorem peForms {m : Mem} {B : Ast.Expr} :
    Forms L a (fun r M => M = m ∧ PE ⟨L, a⟩ m B r) μ where
  nc := by rintro r M ⟨-, hpe⟩ -; exact not_exprConflict_of_reads hpe.reads
  inert := by rintro r M ⟨rfl, hpe⟩ - r₀ x r' hp; exact (plug_PE hp hpe).choose_spec.1.inert
  inertRet := by rintro r M ⟨rfl, hpe⟩ - r₀ x r' hp; exact (plugRet_PE hp hpe).choose_spec.inert
  step := by
    rintro r M ⟨rfl, hpe⟩ - r₀ x r' M' hp hr
    obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp hr
    exact ⟨⟨rfl, hpe'⟩, hlt⟩
  ex := by
    rintro r M ⟨rfl, hpe⟩ hd
    obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hpe hd
    exact ⟨r₀, x, r', _, hp, hr, he₀.not_builtin⟩

/-- **An evaluation over forms under a wrapper** with no pending store runs to its done forms,
the forms not done not pending stores at the root, their memories keeping `K` of the first.
From a form whose memory keeps the heap invariant of the first (`HeapOK`), its steps keep it. -/
theorem reach_wForms (hIK : IKeep I K) {F : RExpr → Mem → Prop} {μF : RExpr → Nat} (hF : Forms L a F μF)
    {w : Wrap} {c : ExprCont} {k : Cont} {stk : List Frame} {m : Mem} {log : List Event} {s₀ : State}
    (hm₀ : memOf s₀ = some m) (hI₀ : I (s₀, log)) (hw : w.PendFree) (hc : NotAsm c)
    (hnp : ∀ r M, F r M → r.done = none → NotPend r) (hkept : ∀ r M, F r M → Kept K m M)
    (hk : ∀ r M, F r M → r.done.isSome → I (.expr (w.plug r) c k a stk M, log) →
      Reach (openLTS L E) I W Q (.expr (w.plug r) c k a stk M, log)) :
    ∀ r M, F r M → (HeapOK m log → HeapOK M log) →
      Reach (openLTS L E) I W Q (.expr (w.plug r) c k a stk M, log) := by
  intro r
  induction hμ : μF r using Nat.strongRecOn generalizing r with
  | _ n ih =>
    intro M h hh
    have hI : I (.expr (w.plug r) c k a stk M, log) := hIK _ _ log m M hm₀ rfl (hkept r M h) hI₀ hh
    cases hd : r.done with
    | some fp => exact hk r M h (by simp [hd]) hI
    | none =>
      obtain ⟨r₀, x, r', M', hp, hr, hb⟩ := hF.ex h hd
      refine reach_wsteps hw hc hd (hnp r M h hd) (fun _ _ _ hp => hF.inert h hd hp)
        (fun _ _ _ hp => hF.inertRet h hd hp) (hF.nc h hd) ⟨r₀, x, r', M', hp, hb, hr⟩ hI
        fun r₀ x r' m' hp hr => ?_
      obtain ⟨h', hlt⟩ := hF.step h hd hp hr
      exact ih _ (hμ ▸ hlt) r' rfl m' h' fun h₀ => (Heap.hk_red hr).ok (hh h₀)

/-- **`A, B` is an operand** (`OpReach`), `A` any evaluation over `Forms` from `m₀` whose done
forms are values, all at the one memory `m₁` (`hAd`; an `A` whose final memory varies is not
covered), its memories keeping `K` of `m₀`, and `B` a pure integer expression of value `z` at
`m₁`. Its value is `z`, at `m₁`, with no pending store: a store of `A`'s is made at the sequence
point. -/
theorem OpReach.commaPure (hIK : IKeep I K) {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {FA : RExpr → Mem → Prop} {μA : RExpr → Nat} {m₀ m₁ : Mem} {log₀ : List Event} {z : Int}
    (hA : Forms L a FA μA) (h0 : FA (.src A) m₀)
    (hAd : ∀ r M, FA r M → r.done.isSome → M = m₁ ∧ ∃ v fp, r = .val v fp)
    (hkept : ∀ r M, FA r M → Kept K m₀ M) (hK₁ : Kept K m₀ m₁) (hBv : pureVal ⟨L, a⟩ m₁ B = some z) :
    OpReach L E I W Q a (.mk (.comma A B) ty cat loc) (fun M log => M = m₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ M' = m₁ ∧ log' = log₀ ∧ r = z := by
  intro w c kk stk M log hc _ hw ⟨hM, hl⟩ hI hcont
  subst M log
  have hF := commaForms (A := A) (ty := ty) (cat := cat) (loc := loc) hA (peForms (L := L) (a := a) (m := m₁) (B := B))
    (fun h hd => (hAd _ _ h hd).2)
    (fun h hd => by obtain ⟨rfl, -⟩ := hAd _ _ h hd; exact ⟨rfl, .src (good_of_pureVal hBv)⟩)
    (fun h hd => by
      obtain ⟨v, fp, -, -, rfl⟩ := h.2.done_val hd (by rw [hBv]; rfl)
      exact ⟨_, _, rfl⟩)
    (fun h => h.2.not_pend.elim)
  refine reach_wForms hIK hF rfl hI hw hc ?_ (CmF.kept hkept fun _ _ h => h.1 ▸ hK₁) ?_ _ _ (.src h0) id
  · intro r M h hd st e he
    subst he
    cases h with
    | lift h => exact h.2.not_pend
    | pval h => exact h.2.not_pend
  · intro r M h hd hI'
    obtain ⟨v, fp, fp', g, rfl, hM, hpe⟩ := h.done_inv hd
    obtain ⟨z', fp'', hz', -, he⟩ := hpe.done_val rfl (by rw [hBv]; rfl)
    rw [hBv] at hz'; cases hz'
    cases he
    exact hcont w [] w (.inl rfl) (.nil w) z _ M log₀ ⟨rfl, hM, rfl, rfl⟩ hI'

/-- **`(lhs = R, B)` is an operand**: the assignment through an lvalue (`AsgL`, at `m₀`) into a
block not protected, then `B` pure of value `z` after the store. -/
theorem OpReach.asgComma (hIK : IKeep I K) {lhs R B : Ast.Expr} {ty tya : QualType} {cat cata : ValueCat}
    {loc la : SrcPos} {m₀ : Mem} {b off : Nat} {ch : Chunk} {al : Nat} {v : Val} {bs : List AByte}
    {log₀ : List Event} {z : Int} (ha : AsgL ⟨L, a⟩ m₀ lhs R b off ch al v bs) (hK : ¬ K b)
    (hBv : pureVal ⟨L, a⟩ (setMem m₀ b off bs) B = some z) :
    OpReach L E I W Q a (.mk (.comma (.mk (.assign lhs R) tya cata la) B) ty cat loc)
      (fun M log => M = m₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ M' = setMem m₀ b off bs ∧ log' = log₀ ∧ r = z :=
  OpReach.commaPure hIK (ha.forms (ty := tya) (cat := cata) (loc := la)) .src
    (fun _ _ h hd => by obtain ⟨fp, rfl, rfl⟩ := h.done_inv hd; exact ⟨rfl, _, _, rfl⟩)
    (fun _ _ h => h.kept hK) (Kept.setMem hK _ _) hBv

end

end VerifiedCC.Logic.VCG
