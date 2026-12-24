/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Asm

/-!
# Opaque accesses only remove conflicts (`C.TouchKind.opaque`)

An access through an lvalue that is not rooted (`C.rootedLv`), on bytes
that two members of a union may share (`C.SharedBytes`), has the kind
`C.TouchKind.opaque k`, where `k` is the kind it would have otherwise
(`C.touchKindAt`, `C.aggKindAt`), and `C.Touch.Same` never matches it.
This file states the monotonicity argument: taking opacity off every
access (`Touch.base`, `C.Footprint.base`) gives the footprints the rules
recorded before opacity, and every conflict, clash or source overlap of
the footprints with opacity is one of the footprints without it. So an
evaluation with opacity is undefined only where it was undefined before,
and it has the same steps otherwise: the rules' other premises and
results do not read the kinds. The lowering proofs, whose IR has no
footprints, need nothing new.

* `Touch.SameBase` is `C.Touch.Same` without its opacity conjuncts, the
  relation before opacity; `Touch.same_iff` relates the two, and
  `Touch.Same.base` takes a match to the accesses without opacity.
* `conflict_base`, `writeClash_base`, `noConflict_of_base`,
  `compoundNoConflict_of_base`: the footprint checks, monotonically.
* `touchKindAt_base`, `aggTouchesAt_base`, `aggBitsAt_base_read`,
  `aggBitsAt_base_write`: the producers, without opacity, are the
  producers before it (`C.touchKind`, `C.aggTouches`, `C.aggBits`,
  `C.aggBitWrites`).
* `aggSrc_base`, `aggSrcOverlap_iff_base`, `memberFp_base`: the source of
  an aggregate value and its overlap check read the footprint without
  opacity.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

theorem TouchKind.isOpaque_plain : TouchKind.plain.isOpaque = false := rfl
theorem TouchKind.isOpaque_whole : TouchKind.whole.isOpaque = false := rfl
theorem TouchKind.isOpaque_part : TouchKind.part.isOpaque = false := rfl
theorem TouchKind.isOpaque_opaque (k : TouchKind) : (TouchKind.opaque k).isOpaque = true := rfl
theorem TouchKind.base_plain : TouchKind.plain.base = .plain := rfl
theorem TouchKind.base_whole : TouchKind.whole.base = .whole := rfl
theorem TouchKind.base_part : TouchKind.part.base = .part := rfl
theorem TouchKind.base_opaque (k : TouchKind) : (TouchKind.opaque k).base = k.base := rfl

theorem TouchKind.base_of_not_opaque {k : TouchKind} (h : k.isOpaque = false) : k.base = k := by
  cases k <;> simp_all

theorem touchKind_isOpaque (c : Chunk) (e : Ast.Expr) : (touchKind c e).isOpaque = false := by
  unfold touchKind; split
  · rfl
  · split <;> rfl

theorem touchKind_base (c : Chunk) (e : Ast.Expr) : (touchKind c e).base = touchKind c e :=
  TouchKind.base_of_not_opaque (touchKind_isOpaque c e)

/-- The kind of a rooted access, or of one on bytes no two members of a
union share, is its syntactic kind. -/
theorem touchKindAt_of_rooted {m b off c e} (h : rootedLv e = true) :
    touchKindAt m b off c e = touchKind c e := by
  simp [touchKindAt, h]

theorem touchKindAt_of_not_shared {m b off c e} (h : SharedBytes m b off c.size = false) :
    touchKindAt m b off c e = touchKind c e := by
  simp [touchKindAt, h]

theorem touchKindAt_base (m : Mem) (b : BlockId) (off : Nat) (c : Chunk) (e : Ast.Expr) :
    (touchKindAt m b off c e).base = touchKind c e := by
  unfold touchKindAt; split <;> simp [touchKind_base]

theorem aggKindAt_base (m : Mem) (b : BlockId) (e : Ast.Expr) (off : Nat) :
    (aggKindAt m b e off).base = .plain := by
  unfold aggKindAt; split <;> rfl

theorem aggKindAt_of_rooted {m b e off} (h : rootedLv e = true) : aggKindAt m b e off = .plain := by
  simp [aggKindAt, h]

/-- An access without opacity. -/
def Touch.base (t : Touch) : Touch := { t with kind := t.kind.base }

@[simp] theorem Touch.base_blk (t : Touch) : t.base.blk = t.blk := rfl
@[simp] theorem Touch.base_off (t : Touch) : t.base.off = t.off := rfl
@[simp] theorem Touch.base_size (t : Touch) : t.base.size = t.size := rfl
@[simp] theorem Touch.base_write (t : Touch) : t.base.write = t.write := rfl
@[simp] theorem Touch.base_settled (t : Touch) : t.base.settled = t.settled := rfl
@[simp] theorem Touch.base_byCall (t : Touch) : t.base.byCall = t.byCall := rfl
@[simp] theorem Touch.base_repr (t : Touch) : t.base.repr = t.repr := rfl
@[simp] theorem Touch.base_kind (t : Touch) : t.base.kind = t.kind.base := rfl

theorem Touch.base_of_not_opaque {t : Touch} (h : t.kind.isOpaque = false) : t.base = t := by
  cases t; simp [Touch.base, TouchKind.base_of_not_opaque h]

theorem Footprint.base_eq_map (f : Footprint) : Footprint.base f = f.map Touch.base := rfl

/-- `Touch.Same` before opacity. -/
def Touch.SameBase (x y : Touch) : Prop :=
  x.blk = y.blk ∧ ((x.off = y.off ∧ x.size = y.size ∧ (x.kind = .whole ↔ y.kind = .whole)) ∨
    (x.size = 1 ∧ x.repr ∧ y.off ≤ x.off ∧ x.off < y.off + y.size) ∨
    (y.size = 1 ∧ y.repr ∧ x.off ≤ y.off ∧ y.off < x.off + x.size) ∨
    (x.kind = .whole ∧ y.kind = .part ∧ x.size = 2 * y.size ∧ (y.off = x.off ∨ y.off = x.off + y.size)) ∨
    (x.kind = .part ∧ y.kind = .whole ∧ y.size = 2 * x.size ∧ (x.off = y.off ∨ x.off = y.off + x.size)))

theorem Touch.same_iff {x y : Touch} :
    x.Same y ↔ x.kind.isOpaque = false ∧ y.kind.isOpaque = false ∧ x.SameBase y := Iff.rfl

/-- A match is between accesses that are not opaque, so it is a match of
them without opacity, before opacity. -/
theorem Touch.Same.base {x y : Touch} (h : x.Same y) : x.base.SameBase y.base := by
  obtain ⟨hx, hy, h⟩ := h
  rwa [Touch.base_of_not_opaque hx, Touch.base_of_not_opaque hy]

/-- Two accesses not opaque match exactly as they did before opacity. -/
theorem Touch.same_of_base {x y : Touch} (hx : x.kind.isOpaque = false) (hy : y.kind.isOpaque = false)
    (h : x.SameBase y) : x.Same y := ⟨hx, hy, h⟩

/-- `Conflict` before opacity. -/
def ConflictBase (f g : Footprint) : Prop := ∃ x ∈ f, ∃ y ∈ g, x.SameBase y ∧ (x.write ∨ y.write)

/-- `WriteClash` before opacity. -/
def WriteClashBase (fp : Footprint) (t : Touch) : Prop :=
  ∃ x ∈ fp, x.write ∧ x.settled = false ∧ x.SameBase t

/-- `NoConflict` before opacity. -/
def NoConflictBase (fs : List Footprint) : Prop :=
  ∀ (i j : Nat) (f g : Footprint), i ≠ j → fs[i]? = some f → fs[j]? = some g → ¬ ConflictBase f g

theorem conflict_base {f g : Footprint} (h : Conflict f g) :
    ConflictBase (Footprint.base f) (Footprint.base g) := by
  obtain ⟨x, hx, y, hy, hs, hw⟩ := h
  exact ⟨x.base, List.mem_map_of_mem hx, y.base, List.mem_map_of_mem hy, hs.base, hw⟩

theorem writeClash_base {fp : Footprint} {t : Touch} (h : WriteClash fp t) :
    WriteClashBase (Footprint.base fp) t.base := by
  obtain ⟨x, hx, hw, hs, h⟩ := h
  exact ⟨x.base, List.mem_map_of_mem hx, hw, hs, h.base⟩

theorem noConflict_of_base {fs : List Footprint} (h : NoConflictBase (fs.map Footprint.base)) :
    NoConflict fs := by
  intro i j f g hij hf hg hc
  exact h i j _ _ hij (by simp [hf]) (by simp [hg]) (conflict_base hc)

theorem compoundNoConflict_of_base {f₁ f₂ : Footprint} {t : Touch}
    (h₁ : NoConflictBase [Footprint.base f₁, Footprint.base f₂])
    (h₂ : ¬ ConflictBase [t.base] ((Footprint.base f₂).filter (·.byCall = false))) :
    CompoundNoConflict f₁ t f₂ := by
  refine ⟨noConflict_of_base (by simpa using h₁), fun hc => h₂ ?_⟩
  have := conflict_base hc
  simpa [Footprint.base, Touch.base, List.filter_map, Function.comp_def] using this

theorem aggTouchesAt_base (m : Mem) (e : Ast.Expr) (w : Bool) (b : BlockId) (off n : Nat) :
    Footprint.base (aggTouchesAt m e w b off n) = aggTouches w b off n := by
  simp [Footprint.base, aggTouchesAt, aggTouches, aggKindAt_base]

theorem aggBitsAt_base_read (m : Mem) (e : Ast.Expr) (b : BlockId) (off n : Nat) :
    Footprint.base (aggBitsAt m e false b off n) = aggBits b off n := by
  simp [Footprint.base, aggBitsAt, aggBits, aggKindAt_base]

theorem aggBitsAt_base_write (m : Mem) (e : Ast.Expr) (b : BlockId) (off n : Nat) :
    Footprint.base (aggBitsAt m e true b off n) = aggBitWrites b off n := by
  simp [Footprint.base, aggBitsAt, aggBitWrites, aggKindAt_base]

theorem aggTouchesAt_of_rooted {m e} (h : rootedLv e = true) (w : Bool) (b : BlockId) (off n : Nat) :
    aggTouchesAt m e w b off n = aggTouches w b off n := by
  simp [aggTouchesAt, aggTouches, aggKindAt_of_rooted h]

theorem aggBitsAt_of_rooted_read {m e} (h : rootedLv e = true) (b : BlockId) (off n : Nat) :
    aggBitsAt m e false b off n = aggBits b off n := by
  simp [aggBitsAt, aggBits, aggKindAt_of_rooted h]

theorem aggBitsAt_of_rooted_write {m e} (h : rootedLv e = true) (b : BlockId) (off n : Nat) :
    aggBitsAt m e true b off n = aggBitWrites b off n := by
  simp [aggBitsAt, aggBitWrites, aggKindAt_of_rooted h]

theorem TouchKind.base_base (k : TouchKind) : k.base.base = k.base := by
  induction k <;> simp [*]

theorem Footprint.base_base (f : Footprint) : Footprint.base (Footprint.base f) = Footprint.base f := by
  simp [Footprint.base, TouchKind.base_base]

theorem Footprint.base_drop (f : Footprint) (k : Nat) :
    Footprint.base (f.drop k) = (Footprint.base f).drop k := by
  simp [Footprint.base, List.map_drop]

theorem Footprint.base_take (f : Footprint) (k : Nat) :
    Footprint.base (f.take k) = (Footprint.base f).take k := by
  simp [Footprint.base, List.map_take]

/-- `aggSrc` before opacity: the shape match without the kinds' opacity. -/
def aggSrcBase (f : Footprint) (N : Nat) : Option (BlockId × Nat) :=
  match f.drop (f.length - N) with
  | t :: _ => if f.drop (f.length - N) = aggTouches false t.blk t.off N then some (t.blk, t.off) else none
  | [] => none

/-- `AggSrcOverlap` before opacity. -/
def AggSrcOverlapBase (f : Footprint) (b : BlockId) (off n : Nat) : Prop :=
  ∃ off', f.drop (f.length - n) = aggTouches false b off' n ∧ off' ≠ off ∧ off' < off + n ∧ off < off' + n

theorem aggSrc_base (f : Footprint) (N : Nat) : aggSrc f N = aggSrcBase (Footprint.base f) N := by
  have hl : (Footprint.base f).length = f.length := List.length_map ..
  unfold aggSrc aggSrcBase
  rw [hl, ← Footprint.base_drop]
  generalize f.drop (f.length - N) = s
  cases s with
  | nil => rfl
  | cons t r =>
    have : Footprint.base (Footprint.base (t :: r)) = Footprint.base (t :: r) := Footprint.base_base _
    simp only [Footprint.base, List.map_cons] at this ⊢

theorem aggSrcOverlap_iff_base (f : Footprint) (b : BlockId) (off n : Nat) :
    AggSrcOverlap f b off n ↔ AggSrcOverlapBase (Footprint.base f) b off n := by
  have hl : (Footprint.base f).length = f.length := List.length_map ..
  simp only [AggSrcOverlap, AggSrcOverlapBase, hl, Footprint.base_drop]

/-- `memberFp` before opacity. -/
def memberFpBase (f : Footprint) (N o n : Nat) : Footprint :=
  match aggSrcBase f N with
  | some (b, off) => f ++ aggTouches false b (off + o) n
  | none => f

theorem aggSrc_some {f : Footprint} {N : Nat} {b : BlockId} {off : Nat} (h : aggSrc f N = some (b, off)) :
    Footprint.base (f.drop (f.length - N)) = aggTouches false b off N := by
  unfold aggSrc at h
  split at h
  · next t r hs =>
    split at h
    · next he =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact he
    · simp at h
  · simp at h

theorem aggTouches_slice (w : Bool) (b : BlockId) {off N o n : Nat} (hN : o + n ≤ N) :
    ((aggTouches w b off N).drop o).take n = aggTouches w b (off + o) n := by
  apply List.ext_getElem
  · simp [aggTouches]; omega
  · intro i h₁ h₂
    simp [aggTouches, Nat.add_assoc]

/-- A member of an aggregate value, without opacity, has the footprint
it had before opacity, for a member within the value (`Red.memberValAgg`'s
premise). -/
theorem memberFp_base (f : Footprint) {N o n : Nat} (hN : o + n ≤ N) :
    Footprint.base (memberFp f N o n) = memberFpBase (Footprint.base f) N o n := by
  unfold memberFp memberFpBase
  rw [← aggSrc_base]
  cases h : aggSrc f N with
  | none => rfl
  | some p =>
    obtain ⟨b, off⟩ := p
    have he := aggSrc_some h
    simp only [Footprint.base, List.map_append, List.map_take, List.map_drop] at he ⊢
    rw [he, aggTouches_slice _ _ hN]

/-! ### `asm` operands (`asmKindAt`)

The touches the block's entry makes for a register output (`AsmArgs.outW`,
`AsmArgs.outRW`) are `plain` once opacity is taken off, as they were
before `AsmItem.rooted`; a rooted operand's are `plain` outright. -/

theorem asmKindAt_base (m : Mem) (b : BlockId) (off n : Nat) (r : Bool) :
    (asmKindAt m b off n r).base = .plain := by
  unfold asmKindAt; split <;> rfl

theorem asmKindAt_of_rooted (m : Mem) (b : BlockId) (off n : Nat) : asmKindAt m b off n true = .plain := by
  simp [asmKindAt]

theorem asmKindAt_of_not_shared {m b off n} (r : Bool) (h : SharedBytes m b off n = false) :
    asmKindAt m b off n r = .plain := by
  simp [asmKindAt, h]

end VerifiedCC.C
