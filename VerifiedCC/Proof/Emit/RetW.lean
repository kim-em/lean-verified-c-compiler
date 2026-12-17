/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Assemble
import VerifiedCC.Bridge.Inv

/-!
# A return's width is the result's (`EmitGaps.retW`)

Selection keeps a function's signature and turns a `Cfg` return of a
value of type `t` into an `Mx` return of width `Mx.width t`; its new
entry block ends in a jump. So the selected units have `EmitGaps.retW`
when every return of the `Cfg` units returns a value of the function's
result type (`Bridge.RetTyped`, lane C's `ProgOk.rets`): `retW_of_progOk`.

Owner: lane E (with lane D's `select`).
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Bridge

theorem block_selFunc {opt : List Rules.Rule} {f : Cfg.Func} {l : IR.Label} {b : Mx.Block} (h : (Select.selFunc opt f).block l = some b) :
    b = Select.entryBlock f ∨ ∃ cb, (l, cb) ∈ f.blocks ∧ b = Select.selBlock opt cb := by
  unfold Mx.Func.block at h
  obtain ⟨⟨l', b'⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hf
  have hl : l' = l := by simpa using List.find?_some hf
  subst hl
  simp only [Select.selFunc, List.mem_cons, List.mem_map, Prod.mk.injEq] at hm
  rcases hm with ⟨-, rfl⟩ | ⟨⟨l'', cb⟩, hcb, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨cb, hcb, rfl⟩

/-- **A selected function's returns have its result's width**, when the
`Cfg` function's returns are of its result type. -/
theorem retW_selFunc {opt : List Rules.Rule} {f : Cfg.Func} (hr : ∀ l blk, (l, blk) ∈ f.blocks → Bridge.RetTyped f blk.term)
    {l : IR.Label} {b : Mx.Block} {w' : Bits} {r : Mx.VReg} (hb : (Select.selFunc opt f).block l = some b)
    (ht : b.term = .ret (some (w', r))) :
    (Select.selFunc opt f).sig.ret.map (fun t => (Mx.width t).n) = some w'.n := by
  rcases block_selFunc hb with rfl | ⟨cb, hcb, rfl⟩
  · simp [Select.entryBlock] at ht
  · have hty := hr l cb hcb
    unfold Select.selBlock at ht
    cases hterm : cb.term with
    | ret v =>
      cases v with
      | none => simp [hterm, Select.selTerm_retNone] at ht
      | some e =>
        obtain ⟨t, e⟩ := e
        cases hfl : t.isFlt
        case true => simp [hterm, Select.selTerm_ret_flt _ _ hfl] at ht
        simp only [hterm, Select.selTerm_ret _ _ hfl, Mx.Term.ret.injEq, Option.some.injEq,
          Prod.mk.injEq] at ht
        rw [hterm] at hty
        simp only [Bridge.RetTyped] at hty
        show f.sig.ret.map _ = _
        rw [← hty, ← ht.1]; rfl
    | jump e => simp [hterm, Select.selTerm_jump] at ht
    | branch c t e => simp [hterm, Select.selTerm_branch] at ht
    | trap => simp [hterm, Select.selTerm_trap] at ht

/-- **`EmitGaps.retW`** of a context whose units are the selections of
`Bridge.ProgOk` units. -/
theorem retW_of_progOk {E : ECtx} {gs : List Cfg.Unit} (hP : E.P = gs.map select) (hok : Bridge.ProgOk gs) :
    ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
      ∀ (l : IR.Label) (b : Mx.Block) (w' : Bits) (r : Mx.VReg), fn.block l = some b →
        b.term = .ret (some (w', r)) → fn.sig.ret.map (fun t => (Mx.width t).n) = some w'.n := by
  intro u un fn hu hfn l b w' r hb ht
  rw [hP, List.getElem?_map] at hu
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hu
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  have hmem : (u, f) ∈ Bridge.funcsOf gs := by
    unfold Bridge.funcsOf
    exact List.mem_flatMap.2 ⟨(g, u), List.mem_zipIdx_iff_getElem?.2 hg, List.mem_map_of_mem hf⟩
  exact retW_selFunc (fun l blk h => hok.rets u f hmem l blk h) hb ht

end VerifiedCC.Proof.Emit
