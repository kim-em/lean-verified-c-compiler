/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.DesigMem
import VerifiedCC.Frontend.IntKindFacts
import VerifiedCC.Proof.CStep.Sub

/-!
# The volatile blocks have covering declared types (`VolSyms`)

`VolAccAt`'s fallback for an aggregate access whose designation is lost
(`Block.VolAggAt`) reads the subobjects of the block's declared type at
the block's size, so it needs the declared type to cover the block: a
block with a volatile bit is a symbol's or has the shape of an
automatic volatile object (`AutoVolBlk`), of a declared type whose size
(`ObjType.size`) is at least the block's (c-2a-ii settled item 30,
option (B); the `AutoVolBlk` case, c-2a-iii-2d-2b). It is memory-level:
kept backward along each step that adds only blocks with no volatile
bit or new `AutoVolBlk`s (`NVBack`, `VolSyms.back`), and
set up by the startup memory (`volSyms_init`, for a link whose retained
declarations, `Linked.retained`, have `RetainedOK`'s facts).

At startup, an object a unit defines has a block of its definition's
size (`InitBlock.objUnit`). An object no unit defines has the type of
one of its declarations that `typedSize` sizes, and the size of each one
`objSize` sizes (`InitBlock.objEnv`); with a volatile bit, its type has
a volatile part (D1), so has a used or retained declaration of it
(compatible, `Linked.WF.sameObjType`), which is sized
(`used_sized_of_volatile'` for a used one, `RetainedOK` for a retained one),
and compatible types sized both ways have one size (`typedSize_compat`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem

/-- **Every block with a volatile bit is a symbol's or has the shape of an
automatic volatile object, of a declared type whose size covers the
block** (c-2a-ii settled item 30; `AutoVolBlk`, c-2a-iii-2d-2b). The
`AutoVolBlk` disjunct is a shape condition on the block's declared type
and extent, not on its owner: it holds of any block of that shape. That
such blocks are the activations' automatic objects in an execution is
what the allocation proofs show (`nvBack_alloc_auto`). -/
def VolSyms (L : C.Linked) (m : C.Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → (∃ j k, blk.VolatileAt j k) →
    ((∃ s, L.syms[b]? = some s) ∨ AutoVolBlk blk) ∧
      ∃ O, blk.ty = .declared O ∧ ∃ n, O.size O.type.ty = some n ∧ blk.size ≤ n

/-- `VolSyms` carries back along a memory that adds blocks with no
volatile bit or of automatic volatile objects and keeps the others'
types and sizes. -/
theorem VolSyms.back {L : C.Linked} {m m' : C.Mem} (h : VolSyms L m) (hk : NVBack m m') : VolSyms L m' := by
  intro b blk' hb ⟨j, k, hv⟩
  rcases hk b blk' hb with h₁ | ⟨blk, hb₀, he⟩ | ⟨-, hA⟩
  · exact absurd hv (h₁ j k)
  · obtain ⟨hs, O, hO, n, hn, hle⟩ := h b blk hb₀ ⟨j, k, (volatileAt_congr he j k).1 hv⟩
    have hs' := hs.imp id (fun hA => hA.congr he)
    simp only [tySize, Prod.mk.injEq] at he
    exact ⟨hs', O, he.1.trans hO, n, hn, he.2.1 ▸ hle⟩
  · obtain ⟨O, hO, hA', n, hn, hle⟩ := hA
    exact ⟨.inr ⟨O, hO, hA', n, hn, hle⟩, O, hO, n, hn, hle⟩

/-- **Compatible types sized both ways have one size**: `t`, of unit `u`,
sized by `typedSize`, and `t'`, of unit `u'`, by `objSize`
(`CompMatch` asks complete compatible structures for one size). -/
theorem typedSize_compat {L : C.Linked} {u u' : Nat} {R : Nat → Nat → Bool} (hR : L.CompRel u u' R) :
    ∀ (t t' : CType) {m n : Nat}, tyCompatIn R (L.enumRel u u') t t' = true →
      typedSize L.target (L.comps u) (L.enums u) t = some m → objSize L.target (L.comps u') (L.enums u') t' = some n → m = n
  | t, t', m, n, hc, ht, ho => by
    cases t <;> cases t'
    case array.array ea k eb k' =>
      rcases ea with ⟨a, qa, wa⟩; rcases eb with ⟨b, qb, wb⟩
      cases k <;> cases k' <;> simp only [typedSize, objSize, scalarSize, layoutSize] at ht ho
      case fixed.fixed =>
        simp only [tyCompatIn, qtCompatIn, arrayLenCompat, Bool.and_eq_true, beq_iff_eq] at hc
        simp only [Option.map_eq_some_iff] at ht ho
        obtain ⟨m₁, h₁, rfl⟩ := ht
        obtain ⟨n₁, h₂, rfl⟩ := ho
        rw [hc.2, typedSize_compat hR a b hc.1.2 h₁ h₂]
      all_goals first | cases ho | cases ht
    case composite.composite a b =>
      simp only [tyCompatIn] at hc
      obtain ⟨c, c', hc₁, hc₂, hm⟩ := hR a b hc
      simp only [typedSize, layoutSize, objSize, compSize, hc₁, hc₂] at ht ho
      split at ht <;> split at ho <;> cases ht <;> cases ho
      next h₁ h₂ => exact (hm.2.2 (by simp [h₁, h₂])).1
    case int.int a b =>
      simp only [tyCompatIn] at hc; obtain rfl := IntKind.eq_of_beq' hc
      simp only [typedSize, layoutSize, objSize, scalarSize] at ht ho; cases ht; cases ho; rfl
    case enum.int a k =>
      simp only [tyCompatIn, Option.any_eq_true] at hc
      obtain ⟨k', hk', hkk⟩ := hc
      obtain rfl := IntKind.eq_of_beq' hkk
      simp only [Linked.enumRel, Linked.enumInt] at hk'
      simp only [typedSize, layoutSize, objSize, scalarSize, hk', Option.map_some] at ht ho
      cases ht; cases ho; rfl
    case float.float a b =>
      cases a <;> cases b <;> simp only [tyCompatIn] at hc <;> try cases hc
      all_goals simp only [typedSize, layoutSize, objSize, scalarSize, Option.map_eq_some_iff] at ht ho <;>
        cases ht <;> obtain ⟨_, _, rfl⟩ := ho <;> rfl
    case complex.complex a b =>
      cases a <;> cases b <;> simp only [tyCompatIn] at hc <;> try cases hc
      all_goals simp only [typedSize, objSize, scalarSize, Option.map_eq_some_iff] at ht ho <;>
        cases ht <;> obtain ⟨_, _, rfl⟩ := ho <;> rfl
    case atomic.atomic a sz _ b sz' _ =>
      simp only [typedSize, objSize, scalarSize, Option.map_eq_some_iff] at ht ho
      obtain ⟨_, -, rfl⟩ := ht
      split at ho
      · next hok =>
        cases ho
        simp only [tyCompatIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc.2 with h | h
        · exact h
        · split at h
          · cases b <;> simp [tyCompatIn, atomicScalarOk] at hc hok
          · cases h
      · cases ho
    case int.enum k b =>
      simp only [tyCompatIn, Option.any_eq_true] at hc
      obtain ⟨k', hk', hkk⟩ := hc
      obtain rfl := IntKind.eq_of_beq' hkk
      simp only [Linked.enumRel, Linked.enumInt] at hk'
      simp only [typedSize, layoutSize, objSize, scalarSize, hk', Option.map_some, Option.some.injEq] at ht ho
      rw [← ht, ← ho]
    case enum.enum a b =>
      simp only [typedSize, layoutSize, objSize, scalarSize, Option.map_eq_some_iff] at ht ho
      obtain ⟨k₁, h₁, rfl⟩ := ht
      obtain ⟨k₂, h₂, rfl⟩ := ho
      simp only [tyCompatIn, Linked.enumRel] at hc
      split at hc
      · subst_vars
        obtain rfl := beq_iff_eq.1 hc
        rw [h₁] at h₂; cases h₂; rfl
      · unfold enumKind at h₁ h₂
        cases he : (L.enums u)[a]? <;> cases he' : (L.enums u')[b]? <;> simp only [he, he'] at hc h₁ h₂ <;>
          try cases hc
        all_goals try cases h₁
        all_goals try cases h₂
        rename_i e e'
        split at h₁ <;> split at h₂ <;> cases h₁ <;> cases h₂
        rename_i hc₁ hc₂
        simp only [enumMatch, hc₁, hc₂, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          beq_iff_eq] at hc
        rw [IntKind.eq_of_beq' hc.2.1.1.1]
    all_goals first
      | (simp only [typedSize, layoutSize, objSize, scalarSize] at ht ho; cases ht; cases ho; rfl)
      | (simp [tyCompatIn] at hc; done)
      | (simp [objSize, scalarSize] at ho; done)
      | (simp [typedSize, layoutSize, scalarSize] at ht; done)

/-- **A used declaration of a global with a volatile part is sized**
(`objSize`), from `Linked.WF.objTypes`.

The one place the startup fact (`volSyms_init`) reads how a used
declaration gets its extent (a retained one's comes from `RetainedOK`); it takes the signature of #1207 PR 1's
`Linked.WF.used_sized_of_volatile` (VerifiedCC/C/DeclType.lean), which
replaces it when #1207 lands. The startup fact does not assume for ever
that a declaration's size is its block's for an array of unknown size:
once #1207 admits a used declaration `T a[];` of unknown size, such a declaration's extent
comes from the linked definition, and `C.Linked.WF.volSized` (#1207)
still refuses one with a volatile part, so this lemma, not
`volSyms_init`, is what changes. -/
theorem _root_.VerifiedCC.C.Linked.WF.used_sized_of_volatile' {L : C.Linked} {s : Sym}
    {d : Nat × GlobalVar} (hwf : L.WF) (hs : s ∈ L.syms) (hd : d ∈ L.objDecls s) (hu : L.DeclUsed d)
    (_hv : hasVolatile d.2.type = true) : ∃ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n :=
  Option.isSome_iff_exists.1 (hwf.objTypes s hs d hd hu)

open VolFree in
/-- **`VolSyms` at startup**, for units each of which `Admit`s and that
link (`Linked.WF`), whose retained declarations (`Linked.retained`)
have `RetainedOK`'s facts, from a valid startup memory (`InitMem`). A
function's block, the environment's own storage and a string literal's
block have no volatile bit; a unit's object's block is of its
definition's size; an object no unit defines whose block has a volatile
bit is sized by a used declaration (`used_sized_of_volatile'`, the one
lemma #1207 replaces) or a retained one (`RetainedOK`),
which has the volatile part its block's declared type has (D1,
`compat_transfer`), and its declared type has that size
(`typedSize_compat`). -/
theorem volSyms_init {L : C.Linked} {m₀ : C.Mem} (hwf : L.WF) (hk : RetainedOK L)
    (hA : ∀ (u : Nat) P, L.units[u]? = some P → Admit P) (hm : C.InitMem L m₀) : VolSyms L m₀ := by
  intro b blk hb ⟨j, k, hv⟩
  have hD := volDeclOK_init hwf hk hA hm
  have hnv : ∀ {blk : C.Block}, IR.NoVolTy blk.ty → ¬ blk.VolatileAt j k := fun h => IR.NoVolTy.block h j k
  by_cases hs : b < L.syms.length
  · refine ⟨.inl ⟨_, List.getElem?_eq_getElem hs⟩, ?_⟩
    obtain ⟨blk', hb', hib, -⟩ := hm.blocks b _ (List.getElem?_eq_getElem hs)
    rw [hb] at hb'; cases hb'
    have hsym : L.syms[b] ∈ L.syms := List.getElem_mem hs
    cases hib with
    | fnUnit _ _ _ _ _ hty => unfold C.Block.VolatileAt at hv; rw [hty] at hv; exact hv.elim
    | fnEnv _ _ _ _ _ _ hty => unfold C.Block.VolatileAt at hv; rw [hty] at hv; exact hv.elim
    | @objUnit u g n bs _ _ hn _ hsz _ _ _ _ hty =>
      exact ⟨_, hty, n, CStep.typedSize_of_objSize _ hn, Nat.le_of_eq hsz⟩
    | @objEnv u g _ hd0 _ hsz _ _ _ _ _ hdt =>
      obtain ⟨d, hd, hdty, hts⟩ := hdt
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hts
      refine ⟨_, hdty, t, ht, ?_⟩
      have hvd : hasVolatile d.2.type = true := by
        rcases hD b blk _ hb hdty with h | h
        · exact absurd hv (h j k)
        · exact h
      obtain ⟨d₀, hd₀, P₀, hP₀, hg₀, hk₀⟩ := kept_decl hwf hsym (List.ne_nil_of_mem hd0)
      have hv₀ : hasVolatile d₀.2.type = true := by
        obtain ⟨hcvr, R, -, -, hty⟩ := hwf.sameObjType _ hsym d₀ hd₀ d hd
        cases h₀ : hasVolatile d₀.2.type
        · have := (compat_transfer (congrArg Quals.volatile hcvr).symm
            ((hwf.sameObjType _ hsym d hd d₀ hd₀).2.choose_spec.2.2) h₀).1
          rw [hvd] at this; cases this
        · rfl
      obtain ⟨n₀, hn₀⟩ : ∃ n, objSize L.target (L.comps d₀.1) (L.enums d₀.1) d₀.2.type.ty = some n := by
        rcases hk₀ with hk₀ | hk₀
        · have hu : L.DeclUsed d₀ := by
            simp only [Bool.or_eq_true, List.contains_iff_mem] at hk₀
            rcases hk₀ with h | h
            · exact .inl fun he => by rw [he] at h; exact absurd h (by decide)
            · exact .inr ⟨P₀, hP₀, h⟩
          exact hwf.used_sized_of_volatile' hsym hd₀ hu hv₀
        · exact (hk _ _ hP₀ _ hg₀ hk₀).2 hv₀
      obtain ⟨-, R, hR, -, hty⟩ := hwf.sameObjType _ hsym d hd d₀ hd₀
      rw [hsz d₀ hd₀ n₀ hn₀, typedSize_compat hR _ _ hty ht hn₀]
      exact Nat.le_refl _
  · exfalso
    by_cases hss : b < L.syms.length + L.strs.length
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hs)
      have hlt : i < L.strs.length := Nat.lt_of_add_lt_add_left hss
      obtain ⟨blk', hb', -, -, -, -, hty⟩ := hm.strs i _ (List.getElem?_eq_getElem hlt)
      rw [hb] at hb'; cases hb'
      refine hnv ?_ hv
      rw [hty]
      exact C.VolFree.noVolTy_nil (fun _ => False) (fun _ _ h => h.elim) (by simp [C.strTy, C.hasVolatile])
        (by simp [C.strTy, C.topComps]) _ _ _
    by_cases hn : b < m₀.next
    · obtain ⟨blk', hb', hst⟩ := hm.envStatic b (Nat.le_of_not_lt hss) hn
      rw [hb] at hb'; cases hb'
      unfold C.Block.VolatileAt at hv; rw [hst.2.2.2.2.2.2] at hv; exact hv
    · rw [hm.noOther b (Nat.le_of_not_lt hn)] at hb; cases hb

end VerifiedCC.Proof.Lower
