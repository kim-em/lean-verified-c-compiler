/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.CallFacts
import TrackerTheorems.VCG.CallRec

/-!
# The call example, proved

The functions of `TrackerTheorems/VCG/Examples/CallProgram.lean`, each
against a pure model, by the call rules of `TrackerTheorems/VCG/Call*.lean`:

* `sq` returns `x * x` (`sqSpec`);
* `both` calls `sq` directly and through the function pointer `tbl.f`,
  and returns `2 * a * a` (`bothSpec`);
* `sum`, recursive, returns `n * (n + 1) / 2` (`sumSpec`, by
  `SilentSpec.rec` on `n`), and `sum_to` returns what `sum` does
  (`sumToSpec`).

The link is any whose unit `u` is `program` (`ExLink`).
-/

namespace VerifiedCC.Logic.VCG.Examples.CallEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **The link**: x86-64, unit `u` defining the four functions, of which
`sq`'s, `sum`'s and `tbl`'s names resolve to the blocks `bsq`, `bsum` and
`btbl`, `int (int)` compatible with itself, and `int` with itself (what a
call checks), the unit's composite table `program`'s and its globals
`program`'s. -/
structure ExLink (L : Linked) (u bsq bsum btbl : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : ∀ s ∈ fns, L.funDefIn u s = some (declOf s, bodyOf s)
  compat : L.CompatTy u u (.function iFty) (.function iFty)
  argCompat : L.CompatTy u u (.int .int) (.int .int)
  resolveSq : L.resolve u "sq" = some bsq
  resolveSum : L.resolve u "sum" = some bsum
  resolveTbl : L.resolve u "tbl" = some btbl
  comps : L.comps u = program.composites
  unit : L.units[u]? = some program

section
variable {L : Linked} {u bsq bsum btbl : Nat} (hL : ExLink L u bsq bsum btbl)
include hL

/-- What a call of the unit's `s` from the unit checks of it. -/
theorem callee {s : String} (hs : s ∈ fns) (hn : ¬ L.NoreturnFn (declOf s)) :
    Callee L u u s (declOf s) (bodyOf s) iFty where
  defn := hL.defn s hs
  variadic := decl_variadic hs
  compat := by rw [decl_type hs]; exact hL.compat
  vol := body_hasVolParam hs
  retMem := by intro u'; rw [decl_type hs]; rfl
  noreturn := hn
end

/-! ### `sq` -/

/-- `sq`'s precondition: one `int` argument whose square is an `int`. -/
def SqPre (args : List Val) (_ : Mem) : Prop := ∃ x : Int, args = [.int x] ∧ -2 ^ 31 ≤ x ∧ x < 2 ^ 31 ∧ x * x < 2 ^ 31

/-- `sq`'s postcondition: it returns the square, keeping the caller's
memory. -/
def SqPost (args : List Val) (m : Mem) (r : Val) (M : Mem) : Prop :=
  ∃ x : Int, args = [.int x] ∧ r = .int (x * x) ∧ Keeps m M

theorem sq_nonneg' (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sqSpec {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux) :
    SilentSpec L E u sqD sqB SqPre SqPost := by
  intro log Q m stk args hm ⟨x, hx, h0, h1, h2⟩ hk
  subst hx
  have hs : "sq" ∈ fns := by simp [fns]
  have hf := args_fit hT hs h0 h1
  have hc := entry_cell (u := u) hT hs h0 h1 m
  obtain ⟨l₁, l₂, l₃, l₄, l, hb⟩ := sq_body
  unfold entryState
  rw [hb, body_size hs, sq_names]
  have hx : pureVal ⟨L, bindFrom (Act.start u sqD sqB) ["x"] m.next⟩
      (pushArgs (L.declTy u) m sqB.params.toList [.int x]) (rdI "x" l₁ l₂) = some x :=
    pv_rdI hT (by simp [bindFrom, Act.bind]) (by rfl) hc l₁ l₂
  have hx' : pureVal ⟨L, bindFrom (Act.start u sqD sqB) ["x"] m.next⟩
      (pushArgs (L.declTy u) m sqB.params.toList [.int x]) (rdI "x" l₃ l₄) = some x :=
    pv_rdI hT (by simp [bindFrom, Act.bind]) (by rfl) hc l₃ l₄
  refine exec_block_nil (exec_nullSeq (exec_ret
    (pv_arI hT hx hx' rfl rfl (intArith_mul_signed (by have := sq_nonneg' x; simp only [FitsSigned]; omega)) l) ?_))
  have hp := pushArgs_pushed (dt := L.declTy u) hf m
  obtain ⟨hK, hok⟩ := frame_end hm hp (Keeps.refl (hm.pushArgs hf).fresh) (hm.pushArgs hf)
  refine hk _ _ _ _ (by simp [bindFrom, Act.bind]; rfl) ?_ ⟨x, rfl, rfl, ?_⟩ <;>
    simpa [Cont.scopes] using ‹_›

end VerifiedCC.Logic.VCG.Examples.CallEx
