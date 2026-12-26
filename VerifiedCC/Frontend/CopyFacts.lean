/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed
import VerifiedCC.Compile.PadMask

/-!
# What a structure the slice assigns is

The structures the slice assigns (`Slice.copyOk`, the aggregates
unblocker's PR B, with padding since the nauty padding lift) are those
whose value a byte copy that zeroes the padding stores: on a type of
`Slice.copyTyOk` the lowering's `Compile.padB` finds exactly the padding
bytes (`padB_iff`), and keeping every other byte while writing 0 at
those is a store `Red.assignAgg`'s `PadStore` allows (`padStore_of`);
its layout is known (`copyTyOk_laidOut`); and, not volatile itself, it
has no volatile part (`copyTyOk_noVol`). `copyOk_facts` collects what `Red.loadAgg` and
`Red.assignAgg` ask of the structure, and `aggAssignOk_spec` what `Typed`
asks of a structure assignment.
-/

namespace VerifiedCC.Frontend

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### `copyTyOk`'s equations

`Slice.copyTyOk` is structural (on the fuel, then on the type, through
`Slice.copyTyAt`), so that the kernel reduces it. These are its defining
equations, as the earlier well-founded definition had them. -/

namespace Slice

variable {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo}

/-- `copyTyOk` at a fuel is `copyTyAt` at that level. -/
theorem copyTyOk_eq (fuel : Nat) (t : CType) :
    copyTyOk cs es fuel t = copyTyAt cs es (match fuel with | 0 => fun _ => false | f + 1 => copyTyOk cs es f)
      (fuel == 0) t := by
  cases fuel <;> rfl

@[simp] theorem copyTyOk_int (fuel : Nat) (k : IntKind) : copyTyOk cs es fuel (.int k) = true := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_pointer (fuel : Nat) (q : QualType) : copyTyOk cs es fuel (.pointer q) = true := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_float (fuel : Nat) : copyTyOk cs es fuel (.float .float) = true := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_double (fuel : Nat) : copyTyOk cs es fuel (.float .double) = true := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_longDouble (fuel : Nat) : copyTyOk cs es fuel (.float .longDouble) = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_enum (fuel : Nat) (e : Nat) :
    copyTyOk cs es fuel (.enum e) = (enumSliceKind? es e).isSome := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_array_fixed (fuel : Nat) (t : CType) (q : Quals) (w : Option String) (n : Nat) :
    copyTyOk cs es fuel (.array (.mk t q w) (.fixed n)) = (decide (0 < n) && !q.volatile && copyTyOk cs es fuel t) := by
  cases fuel <;> simp only [copyTyOk, copyTyAt, copyTyAtQ, Bool.and_assoc]
@[simp] theorem copyTyOk_array_incomplete (fuel : Nat) (q : QualType) :
    copyTyOk cs es fuel (.array q .incomplete) = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_array_variable (fuel : Nat) (q : QualType) (b : String) :
    copyTyOk cs es fuel (.array q (.variable b)) = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_array_unspecified (fuel : Nat) (q : QualType) :
    copyTyOk cs es fuel (.array q .unspecified) = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_composite_zero (c : Nat) : copyTyOk cs es 0 (.composite c) = false := rfl
@[simp] theorem copyTyOk_composite_succ (fuel : Nat) (c : Nat) :
    copyTyOk cs es (fuel + 1) (.composite c) =
      match cs[c]? with
      | some d =>
        !d.isUnion && d.complete && !d.hasFlexibleArray && decide (d.size ≤ maxCopySize) &&
          d.members.all (fun mb => mb.bitField.isNone && !mb.type.quals.volatile &&
            (VerifiedCC.C.layoutSize Target.x86_64_linux cs es mb.type.ty).isSome && copyTyOk cs es fuel mb.type.ty)
      | none => false := by
  simp only [copyTyOk, copyTyAt, Bool.not_false, Bool.true_and]
  cases cs[c]? <;> rfl
@[simp] theorem copyTyOk_void (fuel : Nat) : copyTyOk cs es fuel .void = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_complex (fuel : Nat) (k : FloatKind) : copyTyOk cs es fuel (.complex k) = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_function (fuel : Nat) (f : FunType) : copyTyOk cs es fuel (.function f) = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_nullptr (fuel : Nat) : copyTyOk cs es fuel .nullptr = false := by
  cases fuel <;> rfl
@[simp] theorem copyTyOk_atomic (fuel : Nat) (t : CType) (size align : Nat) :
    copyTyOk cs es fuel (.atomic t size align) = false := by
  cases fuel <;> rfl

end Slice

/-- The conjuncts of `copyTyOk` at a structure. -/
theorem copyTyOk_comp {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {fuel : Nat} {c : Nat}
    (h : Slice.copyTyOk cs es (fuel + 1) (.composite c) = true) :
    ∃ d, cs[c]? = some d ∧ d.isUnion = false ∧ d.complete = true ∧ d.hasFlexibleArray = false ∧
      ∀ mb ∈ d.members, mb.bitField = none ∧ mb.type.quals.volatile = false ∧
        (layoutSize Target.x86_64_linux cs es mb.type.ty).isSome ∧ Slice.copyTyOk cs es fuel mb.type.ty = true := by
  rw [Slice.copyTyOk_composite_succ] at h
  split at h
  · rename_i d hd
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', List.all_eq_true,
      Option.isNone_iff_eq_none, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hu, hc⟩, hf⟩, -⟩, hm⟩ := h
    refine ⟨d, hd, hu, hc, hf, fun mb hmb => ?_⟩
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hm mb hmb
    exact ⟨h1, h2, h3, h4⟩
  · cases h

/-- The conjuncts of `copyTyOk` at an array. -/
theorem copyTyOk_arr {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {fuel : Nat} {t : CType} {q : Quals} {a : Option String}
    {n : ArrayLen} (h : Slice.copyTyOk cs es fuel (.array (.mk t q a) n) = true) :
    ∃ k, n = .fixed k ∧ q.volatile = false ∧ Slice.copyTyOk cs es fuel t = true := by
  cases n with
  | fixed k =>
    rw [Slice.copyTyOk_array_fixed] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨k, rfl, h.1.2, h.2⟩
  | _ => simp at h

/-- **The layout is known** of a type of `copyTyOk`. -/
theorem copyTyOk_laidOut {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} :
    ∀ (fuel : Nat) (t : CType), Slice.copyTyOk cs es fuel t = true → LaidOut Target.x86_64_linux cs es t
  | fuel, .int _, _ => .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  | fuel, .pointer _, _ => .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  | fuel, .float _, _ => .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  | fuel, .array (.mk t q a) n, h => by
    obtain ⟨k, rfl, -, h⟩ := copyTyOk_arr h
    exact .elem (copyTyOk_laidOut fuel t h)
  | 0, .composite c, h => by simp at h
  | fuel + 1, .composite c, h => by
    obtain ⟨d, hd, -, -, -, hm⟩ := copyTyOk_comp h
    exact .comp hd (fun mb hmb _ _ => (hm mb hmb).2.2.1)
      (fun mb hmb _ => copyTyOk_laidOut fuel mb.type.ty (hm mb hmb).2.2.2)
  | _, .enum _, _ => .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)
  | _, .void, h | _, .complex _, h | _, .function _, h | _, .nullptr, h
  | _, .atomic .., h => by simp at h
termination_by fuel t => (fuel, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.left; omega)

/-- `memberCoversB` decides `memberCovers`. -/
theorem memberCoversB_iff {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {mb : Member} {o : Nat} :
    Compile.memberCoversB T cs es mb o = true ↔ memberCovers T cs es mb o := by
  unfold Compile.memberCoversB memberCovers
  cases mb.bitField with
  | some bf => simp [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  | none =>
    cases hs : layoutSize T cs es mb.type.ty with
    | some s => simp
    | none => simp

/-- **`padB` is `PadAt`** on every type of `copyTyOk` (with the same
fuel): the offsets the lowering zeroes on a structure assignment are
exactly its padding bytes. -/
theorem padB_iff {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} :
    ∀ (fuel : Nat) (t : CType) (o : Nat), Slice.copyTyOk cs es fuel t = true →
      (Compile.padB Target.x86_64_linux cs es fuel t o = true ↔ PadAt Target.x86_64_linux cs es t o)
  | fuel, .int _, o, _ => by
    simp only [Compile.padB, Bool.false_eq_true, false_iff]; intro h; cases h
  | fuel, .pointer _, o, _ => by
    simp only [Compile.padB, Bool.false_eq_true, false_iff]; intro h; cases h
  | fuel, .float k, o, _ => by
    simp only [Compile.padB, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact .flt h1 h2
    · intro h; cases h with | flt h1 h2 => exact ⟨h1, h2⟩
  | fuel, .array (.mk t q a) n, o, h => by
    obtain ⟨k, rfl, -, h⟩ := copyTyOk_arr h
    have ih := fun o => padB_iff fuel t o h
    rw [Compile.padB]
    cases hsz : layoutSize Target.x86_64_linux cs es t with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      intro hp; cases hp with
      | elem hs _ _ _ => change layoutSize _ cs es t = _ at hs; rw [hsz] at hs; cases hs
    | some sz =>
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h0, hlt⟩, hp⟩
        rw [ih] at hp
        have he : o = o / sz * sz + o % sz := by rw [Nat.mul_comm]; exact (Nat.div_add_mod o sz).symm
        rw [he]
        exact .elem (q := .mk t q a) hsz (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
          (Nat.mod_lt _ h0) hp
      · intro hp
        cases hp with
        | @elem _ _ i sz' o' hs hi ho hp =>
          change layoutSize _ cs es t = _ at hs; rw [hsz] at hs; cases hs
          have h0 : 0 < sz := by omega
          refine ⟨⟨h0, ?_⟩, ?_⟩
          · have : (i + 1) * sz ≤ k * sz := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul] at this; omega
          · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]; exact (ih o').2 hp
  | 0, .composite c, o, h => by simp at h
  | fuel + 1, .composite c, o, h => by
    obtain ⟨d, hd, -, -, -, hm⟩ := copyTyOk_comp h
    rw [Compile.padB, hd]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true', Bool.or_eq_true,
      Bool.not_eq_true', Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨ho, hall⟩
      refine .comp hd ho (fun mb hmb hc => ?_) (fun mb hmb hc => ?_)
      · exact (hm mb hmb).1
      · rcases hall mb hmb with hn | ⟨-, hp⟩
        · rw [← memberCoversB_iff] at hc; rw [hc] at hn; cases hn
        · exact (padB_iff fuel mb.type.ty _ (hm mb hmb).2.2.2).1 hp
    · intro hp
      cases hp with
      | @comp _ d' _ hd' ho hbf hpad =>
        rw [hd] at hd'; cases hd'
        refine ⟨ho, fun mb hmb => ?_⟩
        by_cases hc : memberCovers Target.x86_64_linux cs es mb o
        · exact .inr ⟨hbf mb hmb hc, (padB_iff fuel mb.type.ty _ (hm mb hmb).2.2.2).2 (hpad mb hmb hc)⟩
        · left; cases hb : Compile.memberCoversB Target.x86_64_linux cs es mb o
          · rfl
          · exact absurd (memberCoversB_iff.1 hb) hc
  | _, .enum _, _, _ => by
    simp only [Compile.padB, Bool.false_eq_true, false_iff]; intro h; cases h
  | _, .void, _, h | _, .complex _, _, h | _, .function _, _, h | _, .nullptr, _, h
  | _, .atomic .., _, h => by simp at h
termination_by fuel t => (fuel, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.left; omega)

/-- **No volatile part**: a qualified type that is not volatile, of a type
of `copyTyOk`. -/
theorem copyTyOk_noVol {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} (hv : VolIn cs q) :
    ∀ {fuel}, q.quals.volatile = false → Slice.copyTyOk cs es fuel q.ty = true → False := by
  induction hv with
  | here h => intro _ h' _; rw [h] at h'; cases h'
  | @elem q e n hq _ ih =>
    intro fuel _ h
    rw [hq] at h
    obtain ⟨t, qs, a⟩ := e
    obtain ⟨_, -, hvol, h⟩ := copyTyOk_arr h
    exact ih hvol h
  | @member q c i mb hq hmb _ _ ih =>
    intro fuel _ h
    rw [hq] at h
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      obtain ⟨d, hd, -, -, -, hm⟩ := copyTyOk_comp h
      have hmem : mb ∈ d.members := by
        unfold memberOf at hmb; rw [hd] at hmb; exact Array.mem_of_getElem? hmb
      exact ih (hm mb hmem).2.1 (hm mb hmem).2.2.2

/-- **Storing a value with its padding bytes zeroed**: keeping each
other byte, and writing the integer byte 0 at each padding byte, is a
store `PadStore` allows. -/
theorem padStore_of {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {t : CType} {bs bs' : List AByte}
    (hl : LaidOut T cs es t) (hlen : bs'.length = bs.length)
    (h : ∀ i < bs.length, (¬ PadAt T cs es t i ∧ bs'[i]? = bs[i]?) ∨ (PadAt T cs es t i ∧ bs'[i]? = some (.int 0))) :
    PadStore T cs es t bs bs' := by
  refine ⟨hl, hlen, fun i b b' h1 h2 => ?_⟩
  have hi : i < bs.length := (List.getElem?_eq_some_iff.1 h1).1
  rcases h i hi with ⟨hp, he⟩ | ⟨hp, he⟩
  · rw [he, h1] at h2; cases h2; exact .inl ⟨rfl, fun h => absurd h hp⟩
  · rw [he] at h2; cases h2; exact .inr ⟨hp, _, rfl⟩

/-- **What `Red.loadAgg` and `Red.assignAgg` ask of a structure the slice
assigns**, not volatile: its size and alignment, its layout and no
volatile part; and what the byte-copy proof asks besides, that `padB`
finds its padding bytes (`padB_iff`), which the lowered copy zeroes. -/
theorem copyOk_facts {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {c : Nat} {q : QualType} (h : Slice.copyOk cs es c = true)
    (hq : q.ty = .composite c) (hv : q.quals.volatile = false) :
    ∃ n al, objSize Target.x86_64_linux cs es q.ty = some n ∧ 0 < n ∧ n ≤ Slice.maxCopySize ∧
      objAlign Target.x86_64_linux cs es q.ty = some al ∧ LaidOut Target.x86_64_linux cs es q.ty ∧
      (∀ o, Compile.padB Target.x86_64_linux cs es (cs.size + 1) q.ty o = true ↔ PadAt Target.x86_64_linux cs es q.ty o) ∧
      ¬ VolIn cs q := by
  unfold Slice.copyOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hs⟩, ht⟩ := h
  split at hs
  · rename_i n hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨d, hd, -, hc, -⟩ := copyTyOk_comp ht
    refine ⟨n, d.align, by rw [hq]; exact hn, hs.1, hs.2, ?_, ?_, ?_, ?_⟩
    · rw [hq]; simp [objAlign, compAlign, hd, hc]
    · rw [hq]; exact copyTyOk_laidOut _ _ ht
    · rw [hq]; exact fun o => padB_iff _ _ o ht
    · exact fun hvol => copyTyOk_noVol hvol hv (by rw [hq]; exact ht)
  · cases hs

/-- What `Typed` asks of a structure assignment (`Typed.aggAssignOk`). -/
theorem aggAssignOk_spec {Y : Typed.Ctx} {l r : Expr} {ty : QualType} {fl vl vo am bf : Bool}
    (h : Typed.aggAssignOk Y l r ty fl vl vo am bf = true) :
    ∃ k e cf fe rp rty c lc, r = .mk (.conv .lvalue e cf fe rp) rty c lc ∧ l.ty.ty = .composite k ∧ ty.ty = .composite k ∧
      e.ty.ty = .composite k ∧ rty.ty = .composite k ∧ l.ty.quals.volatile = false ∧
      e.ty.quals.volatile = false ∧ Typed.lvalue Y e fl vl vo am bf = true ∧ Slice.copyOk Y.P.composites Y.P.enums k = true := by
  unfold Typed.aggAssignOk at h
  split at h
  · rename_i e cf fe rp rty c lc
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨he, hsh⟩, hok⟩ := h
      unfold Slice.aggAssignShape at hsh
      split at hsh
      · rename_i c₀ c₁ c₂ c₃ h0 h1 h2 h3
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hsh
        obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, v1⟩, v2⟩ := hsh
        rw [hk] at h1; cases h1; subst e1 e2 e3
        exact ⟨_, e, cf, fe, rp, rty, c, lc, rfl, hk, h0, h2, h3, v1, v2, he, hok⟩
      · cases hsh
    · cases h
  · cases h

end VerifiedCC.Frontend
