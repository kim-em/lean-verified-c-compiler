/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.Fnv
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Internal

/-!
# A call of `fnv1a`

A call of `fnv1a` with an `unsigned long` argument `key` (C17 6.5.2.2p7:
converted as by assignment to the parameter's type, which it already
has) meets the generic callee interface, returning `fnv key`
(`fnCallee`, from `fnSpecOK`).
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- What the proof of the call uses of the link: unit `u` defines
`fnv1a`, whose block is `bf`. -/
structure FLink (L : Linked) (u bf : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "fnv1a" = some (fnDecl, fnBody)
  compat : L.CompatTy u u (.function fnvFty) (.function fnvFty)
  argCompat : L.CompatTy u u (.int .ulong) (.int .ulong)
  resolve : L.resolve u "fnv1a" = some bf

/-- `fnv1a`'s block, live. -/
abbrev FBlock (u bf : Nat) (m : Mem) : Prop :=
  ∃ blk, m.blocks bf = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "fnv1a"

section
variable {L : Linked} {u bf : Nat}

/-- **A call of `fnv1a` returns `fnv key`**, as the generic callee
interface says (`CalleeSpec`), from an activation of unit `u`, with an
argument expression of type `unsigned long` of value `key < 2 ^ 64`,
`fnv1a`'s block live. -/
theorem fnCallee (hL : FLink L u bf) (E : EnvSpec) (log : List Event) {a : Act} (ha : a.unit = u)
    {key : Nat} (hk : key < 2 ^ 64) {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = [.int .ulong]) :
    CalleeSpec L E log a (FBlock u bf) bf es fnvFty [.int (key : Int)] (.int ((fnv key : Nat) : Int)) where
  internal hok hI hb := by
    obtain ⟨blk', hb', -, hkd⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "fnv1a", fnDecl, fnBody, hkd, hL.defn, fnDecl_variadic, fnBody_hasVolParam, rfl⟩
  step := by
    intro m r c k stk fn gen ty kas x e' hok hI hp hargs
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    obtain ⟨blk, hblk, hal, hkd⟩ := hI
    obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hp (.hole ([] :: fps).flatten)
    have hc : L.CompatTy a.unit u (.int .ulong) (.int .ulong) := by rw [ha]; exact hL.argCompat
    refine ⟨_, .internal hp' (show valsOf (.val (.ptr (.blk bf 0 .whole)) [] :: kas) =
      some (.ptr (.blk bf 0 .whole) :: [.int (key : Int)], [] :: fps) by simp [valsOf, hv]) (noConflict_reads ?_) rfl hblk hal hkd hL.defn fnDecl_variadic
      (by rw [ha, fnDecl_type]; exact hL.compat) ?_ ?_ fnBody_hasVolParam rfl (bindParams_fn hL.target hk hs)⟩
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact reads_nil
      · exact hfps f hf
    · rw [hty, fnBody_incoming]
      exact .cons (.inl hc) .nil
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; simp [Passable, Val.Indet]
  ret hok hI hb hkd hdef hbind hex hk' := by
    obtain ⟨blk', hb', -, hkd'⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_fn_inv hL.target hk hbind
    refine fnSpecOK (u := u) hL.target key hk _ log _ hok fun k m₂ a' hfn hK hokF => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact fnDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk' _ fp e' hK hokF hpr
end

end TrackerTheorems.Bytes
