/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.Isqrt
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Internal

/-!
# The calls of `isqrt`

A call of `isqrt` with an `unsigned long` argument `n < 2 ^ 63` meets the
generic callee interface, returning `isqrtN n` (`isqrtCallee`, from
`isqrtSpecOK`). The call has `isqrt`'s prototype, so its argument is
converted as if by assignment to the parameter's type (C17 6.5.2.2p7),
`unsigned long`, which leaves it as it is.
-/

namespace TrackerTheorems.Isqrt

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- What the proofs of the calls of `isqrt` use of the link, for the
unit `u` and `isqrt`'s block `bi`. -/
structure ILink (L : Linked) (u : Nat) (bi : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "isqrt" = some (iDecl, iBody)
  compat : L.CompatTy u u (.function iFty) (.function iFty)
  argCompat : L.CompatTy u u (.int .ulong) (.int .ulong)
  resolve : L.resolve u "isqrt" = some bi

/-- The block of `isqrt`, live, in `m`. -/
abbrev IBlock (u : Nat) (bi : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bi = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "isqrt"

theorem IBlock.keeps {u : Nat} {bi : BlockId} {m M : Mem} (h : IBlock u bi m) (hf : Mem.Fresh m)
    (hk : Keeps m M) : IBlock u bi M := by
  obtain ⟨blk, hb, ha, hkd⟩ := h
  exact ⟨blk, hk.blocks_of hf hb, ha, hkd⟩

section
variable {L : Linked} {u bi : Nat}

/-- **A call of `isqrt` returns `isqrtN n`**, as the generic callee
interface says (`CalleeSpec`), from an activation of unit `u`, with an
argument expression of type `unsigned long` of value `n < 2 ^ 63`,
`isqrt`'s block live. -/
theorem isqrtCallee (hL : ILink L u bi) (E : EnvSpec) (log : List Event) {a : Act} (ha : a.unit = u)
    {n : Nat} (hn : n < 2 ^ 63) {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = [.int .ulong]) :
    CalleeSpec L E log a (IBlock u bi) bi es iFty [.int (n : Int)] (.int ((isqrtN n : Nat) : Int)) where
  internal hok hI hb := by
    obtain ⟨blk', hb', -, hkd⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "isqrt", iDecl, iBody, hkd, hL.defn, iDecl_variadic, iBody_hasVolParam, rfl⟩
  step {_ _ _ _ _ _ _ _ kas _ _} hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    obtain ⟨blk, hblk, hal, hkd⟩ := hI
    obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hp (.hole ([] :: fps).flatten)
    have hc : L.CompatTy a.unit u (.int .ulong) (.int .ulong) := by rw [ha]; exact hL.argCompat
    have hv' : valsOf (RExpr.val (Val.ptr (.blk bi 0 .whole)) [] :: kas) =
        some (.ptr (.blk bi 0 .whole) :: [.int (n : Int)], [] :: fps) := by
      simp [valsOf, hv]
    refine ⟨_, .internal hp' hv' (noConflict_reads ?_) rfl hblk hal hkd hL.defn iDecl_variadic
      (by rw [ha, iDecl_type]; exact hL.compat) ?_ ?_ iBody_hasVolParam rfl
      (bindParams_i (n := n) hL.target (by omega) hs)⟩
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact reads_nil
      · exact hfps f hf
    · rw [hty, iBody_incoming]
      exact .cons (.inl hc) .nil
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; simp [Passable, Val.Indet]
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨blk', hb', -, hkd'⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_i_inv hL.target (by omega) hbind
    refine isqrtSpecOK (u := u) hL.target n hn _ log _ hok fun k m₂ a' hfn hK hokF => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact iDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hK hokF hpr
end

end TrackerTheorems.Isqrt
