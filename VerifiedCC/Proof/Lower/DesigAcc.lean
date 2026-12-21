/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigSyms
import VerifiedCC.Proof.Lower.DesigTyped
import VerifiedCC.Proof.Lower.DesigRed
import VerifiedCC.Proof.Lower.VolAccess

/-!
# `VolAccAt` from the designation invariant (building blocks)

The proof of `VolAccAt` (VolAccess.lean) is by contraposition at each
ordinary access (`OrdAccess`): an access that hits a volatile byte makes
its redex undefined. The C semantics judges the touch by the bits
(`Block.VolBits`, which a hit is) unless the access lies in the object
its lvalue names (`namedObj`), so the bits fallbacks need nothing
(`volTouch_of_hit`, `volTouchAgg_of_hit`); the named in-range branch
needs the root's volatility (D2, `GlobalTys`, `VolDeclOK`, the root
lemma `namedObj_ninv`), and a local root has no volatile bit
(`StateLocals`, `ActNoVol`: `hit_local`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem

/-- A hit (`¬ NoVolHit`) is a block's volatile bits. -/
theorem hit_bits {m : C.Mem} {b : C.BlockId} {off n : Nat} (h : ¬ IR.NoVolHit m b off n) :
    ∃ blk, m.blocks b = some blk ∧ blk.VolBits off n (fun _ => 255) := by
  cases hb : m.blocks b with
  | none => exact absurd (fun blk h' => by rw [hb] at h'; cases h') h
  | some blk =>
    exact ⟨blk, rfl, Classical.byContradiction fun hv => h fun blk' h' => by
      rw [hb] at h'; cases h'; exact hv⟩

/-- **`VolTouch` of a hit**: by the bits wherever the designation does
not judge, and by the named in-range branch's premise `hN` otherwise. -/
theorem volTouch_of_hit {X : Ctx} {e : Option Ast.Expr} {blk : C.Block} {off n : Nat}
    (hv : blk.VolBits off n (fun _ => 255))
    (hN : ∀ t v p loc lo hi, e.bind (namedObj X) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout X t = true →
      (v = true ∧ ∃ j k, off ≤ j ∧ j < off + n ∧ ((fun _ => (255 : BitVec 8)) j).getLsbD k = true) ∨
        ∃ r ∈ volRanges X.L.target (X.L.comps X.act.unit) (hi.getD blk.size - lo) t,
          blk.VolBits (max (r.1 + lo) off) (min (r.2 + lo) (off + n) - max (r.1 + lo) off) (fun _ => 255)) :
    VolTouch X e blk off n (fun _ => 255) := by
  unfold VolTouch
  split
  · next t v p loc he =>
    split
    · next lo hi hl =>
      split
      · next hc => exact hN t v p loc lo hi he hl hc.1 hc.2.1 hc.2.2
      · exact hv
    · exact hv
  · exact hv

/-- **`VolTouchAgg` of an access**: by its candidate referents
(`Block.VolAggAt`, `hA`) wherever the designation does not judge, and
by the named in-range branch's premise `hN` otherwise. -/
theorem volTouchAgg_of {X : Ctx} {e : Option Ast.Expr} {blk : C.Block} {off n : Nat}
    (hA : blk.VolAggAt off n)
    (hN : ∀ t v p loc lo hi, e.bind (namedObj X) = some (t, v, p, loc) → loc off = some (lo, hi) → lo ≤ off →
      off + n ≤ hi.getD blk.size → hasLayout X t = true → v = true ∨ (arrayQuals t).volatile = true) :
    VolTouchAgg X e blk off n := by
  unfold VolTouchAgg
  split
  · next t v p loc he =>
    split
    · next lo hi hl =>
      split
      · next hc => exact hN t v p loc lo hi he hl hc.1 hc.2.1 hc.2.2
      · exact hA
    · exact hA
  · exact hA

/-- A volatile designation's hit is judged by it: an access of `n > 0`
bytes touches its first byte's bits. -/
theorem volTouch_vol {off n : Nat} (hn : 0 < n) :
    ∃ j k, off ≤ j ∧ j < off + n ∧ ((fun _ => (255 : BitVec 8)) j).getLsbD k = true :=
  ⟨off, 0, Nat.le_refl _, Nat.lt_add_of_pos_right hn, show (255 : BitVec 8).getLsbD 0 = true by decide⟩

/-- `Resolve` of a block pointer lands in its block. -/
theorem resolve_norm_blk {m : C.Mem} {b o n al b' off : Nat} (h : m.Resolve (m.norm (.blk b o)) n al b' off) :
    b' = b := by
  simp only [Mem.norm] at h
  cases h; rfl

/-- **A local root's block has no volatile bit**, so an access there
hits none (`ActNoVol`). -/
theorem noHit_local {L : C.Linked} {a : C.Act} {m : C.Mem} {x : String} {b : C.BlockId} {off n : Nat}
    (hA : ActNoVol m a) (hx : varBlock L a (.local x) = some b) : IR.NoVolHit m b off n :=
  IR.NoVolHit.of_none fun blk hb => hA x b hx blk hb

/-- **The shapes of an ordinary access** (`accessed` with a designator):
its first operand is the location and its source is the first source
operand, or an overflow builtin's third, pointer, operand, whose
object is `addrObj` of the third argument. -/
theorem accessed_loc {r : C.RExpr} {p : C.Ptr} {t : QualType} {e : Ast.Expr} (h : C.accessed r = some (p, t, some e)) :
    (∃ n ty fp ks es, r = .op n ty (.loc p fp :: ks) ∧ (C.kidsOf n = some (e :: es) ∨ C.vmKids n = some (e :: es))) ∨
    (∃ o args nm fe ty k₁ k₂ fp q, r = .op (.builtin (.overflow o) args nm fe) ty [k₁, k₂, .val (.ptr p) fp] ∧
      args.toList[2]? = some q ∧ C.addrObj q = some e) := by
  unfold C.accessed at h
  split at h <;> (try cases h)
  all_goals first
    | (exact .inl ⟨_, _, _, _, _, rfl, .inl rfl⟩)
    | (exact .inl ⟨_, _, _, _, _, rfl, .inr rfl⟩)
    | skip
  obtain ⟨_, -, he⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, he⟩ := he
  obtain ⟨q, hq, hq'⟩ := Option.bind_eq_some_iff.1 he
  exact .inr ⟨_, _, _, _, _, _, _, _, q, rfl, hq, hq'⟩

/-- **A named lvalue's evaluated location is in its root's block** (D2,
`KidOK`; settled items 17, 27). -/
theorem named_root_block {L : C.Linked} {a : C.Act} {X : Ctx} {e : Ast.Expr} {p : C.Ptr} {fp o}
    (hk : KidOK L a e (.loc p fp)) (hc : ChainL e) (hn : namedObj X e = some o) :
    ∃ r b₀ o₀, rootL e = some r ∧ p = .blk b₀ o₀ ∧ varBlock L a r = some b₀ := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (namedObj_root e hc hn)
  obtain ⟨-, b₀, o₀, hb, rfl⟩ := rootAt_blk (hk true (varBlock L a r) ⟨r, by simp [hr], rfl⟩)
  exact ⟨r, b₀, o₀, hr, rfl, hb⟩

/-- **A named pointer operand's value is in its root's block** (D2). -/
theorem named_root_block_ptr {L : C.Linked} {a : C.Act} {q : Ast.Expr} {p : C.Ptr} {fp r}
    (hk : KidOK L a q (.val (.ptr p) fp)) (hr : rootP q = some r) :
    ∃ b₀ o₀, p = .blk b₀ o₀ ∧ varBlock L a r = some b₀ := by
  obtain ⟨-, b₀, o₀, hb, rfl⟩ := rootAt_ptr (hk false (varBlock L a r) ⟨r, by simp [hr], rfl⟩)
  exact ⟨b₀, o₀, rfl, hb⟩

end VerifiedCC.Proof.Lower
