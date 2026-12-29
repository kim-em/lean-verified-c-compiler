/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StmtAt

/-!
# A witness of the volatile premise

docs/design/BITFIELDS.md, BF-4b-iv-c-2. `BfVolSafe` (BfSafe.lean) is a
premise of the simulation at `bf := true`. It holds wherever no block is
of a declared object of a volatile type (`NoVolObjs`): by the source
invariant's volatile facts (`InvAt.vdecl`, `InvAt.volSyms`), a block with
a volatile bit is of a declared object with a volatile part, so no byte
of the memory has one and every bit-field access meets `NoVolHit`
(`bfVolAt_vol_of_inv`). Along C's run from a startup memory the source
invariant holds at every state (`invAt_init`, `InvAt.star`), so
`NoVolObjs` at every memory C reaches gives the premise
(`bfVolSafe_of_noVolObjs`). The fixtures are `BfSafeTests`.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem VerifiedCC.Proof.CStep
variable {bf : Bool}

/-- **No object of a volatile type**: no block of `m` is of a declared
object whose type has a volatile part (`C.hasVolatile`). -/
def NoVolObjs (m : C.Mem) : Prop :=
  ∀ b blk O, m.blocks b = some blk → blk.ty = .declared O → C.hasVolatile O.type = false

/-- With the source invariant's volatile facts, a memory with no object
of a volatile type has no volatile bit an access hits. -/
theorem noVolHit_of_noVolObjs {L : C.Linked} {m : C.Mem} (hD : VolDeclOK m) (hS : VolSyms L m) (hno : NoVolObjs m)
    (b : C.BlockId) (off n : Nat) : IR.NoVolHit m b off n :=
  IR.NoVolHit.of_none fun blk hb j k hv => by
    obtain ⟨-, O, hO, -⟩ := hS b blk hb ⟨j, k, hv⟩
    rcases hD b blk O hb hO with h | h
    · exact h j k hv
    · rw [hno b blk O hb hO] at h; cases h

/-- The volatile condition of every bit-field access, in a memory with
no object of a volatile type. -/
theorem bfVolCond_of_noVolObjs {L : C.Linked} {a : C.Act} {m : C.Mem} {x : Ast.Expr} {c i : Nat} {k : C.RExpr}
    (hD : VolDeclOK m) (hS : VolSyms L m) (hno : NoVolObjs m) : BfVolCond L a m x c i k :=
  fun _ _ _ _ _ _ _ => .inl (noVolHit_of_noVolObjs hD hS hno _ _ _)

/-- **The witness of `BfVolAt`**: at a state of the source invariant
whose memory has no object of a volatile type. -/
theorem bfVolAt_vol_of_inv {F : Progress.Flags} {ps : List Program} [Profiles ps] {s : C.State}
    (hinv : InvAt F ps s bf) (hno : ∀ m, memOf s = some m → NoVolObjs m) : BfVolAt (srcL ps) s := by
  cases s with
  | expr e c k a stk m =>
    exact fun _ _ _ _ _ _ _ _ _ _ _ => bfVolCond_of_noVolObjs (hinv.vdecl m rfl) (hinv.volSyms m rfl) (hno m rfl)
  | _ => trivial

/-- **`BfVolSafe` from no object of a volatile type**: from the setting
and a startup memory as in `refinesAt`, if no memory C reaches has an
object of a volatile type, the volatile premise holds. -/
theorem bfVolSafe_of_noVolObjs {fl vo am : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf)
    {E : C.EnvSpec} {m₀ : C.Mem} (hk : RetainedOK (srcL ps)) (hm : Progress.InitMemUpTo (srcL ps) m₀)
    (hpos : CStep.ObjPos m₀) (hA : ∀ (u : Nat) P, (srcL ps).units[u]? = some P → Admit P)
    (hno : ∀ ls s, Star (C.openLTS (srcL ps) E) (.wait [] m₀, []) ls s → ∀ m, memOf s.1 = some m → NoVolObjs m) :
    BfVolSafe (srcL ps) E m₀ := fun ls s hs =>
  bfVolAt_vol_of_inv (InvAt.star hS.units hS.objs hS.novol hs (invAt_init hS hk hm hpos hA)) (hno ls s hs)

end VerifiedCC.Proof.Lower
