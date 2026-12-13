/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchExpr

/-!
# The lowered operators compute the C semantics' operators

The step lemmas of `Lower.correct` compare an `Lc` instruction's
evaluation (`Expr.eval`, `IR.InstrStep`) with the C redex it implements:
an integer conversion to a lowered type is `C.convInt` at the C type
(`convTo_convInt`), an arithmetic kind checked by the lowering is the C
semantics' arithmetic (`kindR_arith`), the lowered binary operators and
shifts are the C operators (`binOf_op`, `shiftOf_op`), and an access of a
lowered scalar type uses the C semantics' chunk (`chunk_of_sty`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

theorem bitsOf_n {k : Nat} {w : Bits} (h : bitsOf k = some w) : w.n = k := by
  unfold bitsOf at h
  split at h <;> cases h <;> rfl

/-- The lowered type of an integer type: not `_Bool`, its width and
signedness. -/
theorem styOf_int {T : Target} {k : IntKind} {w : Bits} {s : Bool} (h : styOf? T (.int k) = some (.int w s)) :
    k ≠ .bool ∧ w.n = T.intWidth k ∧ s = T.isSigned k := by
  by_cases hb : k = .bool
  · subst hb; simp [styOf?] at h
  · have : styOf? T (.int k) = (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k) := by
      cases k <;> first | exact absurd rfl hb | rfl
    rw [this] at h
    cases hw : bitsOf (T.intWidth k) with
    | none => rw [hw] at h; cases h
    | some w' =>
      rw [hw] at h
      simp only [Option.map_some, Option.some.injEq, Sty.int.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hb, bitsOf_n hw, rfl⟩

/-- **The range of a lowered integer type** is the C type's: `C.InRange`
at the C type is `Sty.IntFits` at the lowered one. -/
theorem inRange_iff_intFits {T : Target} {k : IntKind} {w : Bits} {s : Bool}
    (h : styOf? T (.int k) = some (.int w s)) (v : Int) : C.InRange T k v ↔ Sty.IntFits w s v := by
  obtain ⟨-, hw, hs⟩ := styOf_int h
  unfold C.InRange Target.intMin Target.intMax Sty.IntFits
  rw [← hs, ← hw]
  cases s <;> cases w <;> simp [Bits.n, C.FitsSigned] <;> omega

/-- The range of `ptrdiff_t`, lowered to `.offset`. -/
theorem inRange_offset {T : Target} {k : IntKind} (h : styOf? T (.int k) = some .offset) (v : Int) :
    C.InRange T k v ↔ C.FitsSigned 64 v := by
  rw [inRange_iff_intFits h]; simp [Sty.IntFits, Bits.n]

/-- The lowered integer conversion is `C.convInt`. -/
theorem convTo_convInt {T : Target} {k : IntKind} {w : Bits} {s : Bool} (h : styOf? T (.int k) = some (.int w s))
    (x : Int) : convTo w s x = C.convInt T k x := by
  obtain ⟨hb, hw, hs⟩ := styOf_int h
  simp only [convTo, C.convInt, hb, ite_false, hw, hs]

/-- A lowered integer type comes from an integer type. -/
theorem styOf_int_inv {T : Target} {t : CType} {w : Bits} {s : Bool} (h : styOf? T t = some (.int w s)) :
    ∃ k, t = .int k := by
  cases t <;> simp [styOf?] at h
  · exact ⟨_, rfl⟩

/-- The width in bytes of a lowered integer type is the C type's size. -/
theorem styOf_bytes {T : Target} {k : IntKind} {w : Bits} {s : Bool} (h : styOf? T (.int k) = some (.int w s)) :
    w.bytes = (T.intLayout k).size := by
  obtain ⟨hb, hw, -⟩ := styOf_int h
  simp only [Bits.bytes, hw, Target.intWidth]
  have : (k == .bool) = false := by cases k <;> first | exact absurd rfl hb | rfl
  rw [this]; simp

/-- The kind the lowering checks is the C semantics' arithmetic. -/
theorem kindR_arith {k : ArithKind} {w : Bits} {s : Bool} (h : KindR k (.int w s)) :
    C.arithIntOf k = some (s, w.n) := by
  cases h <;> rfl

theorem binOf_op {op : ArithOp} {o : IntBin} (h : binOf op = some o) : o.op = op := by
  cases op <;> simp [binOf] at h <;> subst h <;> rfl

theorem shiftOf_op {op : ArithOp} {sh : Shift} (h : shiftOf op = some sh) : sh.op = op := by
  cases op <;> simp [shiftOf] at h <;> subst h <;> rfl

/-- The lowered arithmetic: on integer operands, the C semantics'
`intArith` in the arithmetic of the left operand's lowered type. -/
theorem arithR_eval {G : Cfg.Ctx} {ρ : Cfg.Temps} {op : ArithOp} {va vb r : AExpr} (h : ArithR op va vb r)
    {x y : Int} (ha : va.2.eval G ρ = some (.int x)) (hb : vb.2.eval G ρ = some (.int y)) :
    ∃ w s, va.1 = .int w s ∧ r.1 = .int w s ∧ r.2.eval G ρ = (C.intArith op s w.n x y).map .int := by
  cases h with
  | shift hs =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [Expr.eval, ha, hb, IR.asInt, shiftOf_op hs]
  | bin _ hb' =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    simp only [Expr.eval, ha, hb, IR.asInt, binOf_op hb']

/-- The result of lowered arithmetic on operands in range is in range. -/
theorem arithR_fits {op : ArithOp} {va vb r : AExpr} (h : ArithR op va vb r) {x y z : Int} {w : Bits} {s : Bool}
    (hw : va.1 = .int w s) (hx : TyOK va.1 (.int x)) (hy : TyOK vb.1 (.int y))
    (hz : C.intArith op s w.n x y = some z) : Sty.IntFits w s z := by
  cases h with
  | shift hs =>
    cases hw
    have : op = .shl ∨ op = .shr := by cases op <;> simp_all [shiftOf]
    exact intFits_intArith hx.fits (.inr this) hz
  | bin _ _ =>
    cases hw
    exact intFits_intArith hx.fits (.inl hy.fits) hz

/-- An arithmetic result that does not evaluate: an operand is not an
integer, or the C operator is undefined. -/
theorem arithR_none {G : Cfg.Ctx} {ρ : Cfg.Temps} {op : ArithOp} {va vb r : AExpr} (h : ArithR op va vb r)
    (hr : r.2.eval G ρ = none) :
    (∀ x, va.2.eval G ρ ≠ some (.int x)) ∨ (∀ y, vb.2.eval G ρ ≠ some (.int y)) ∨
      ∃ w s x y, va.1 = .int w s ∧ va.2.eval G ρ = some (.int x) ∧ vb.2.eval G ρ = some (.int y) ∧
        C.intArith op s w.n x y = none := by
  by_cases ha : ∃ x, va.2.eval G ρ = some (.int x)
  · by_cases hb : ∃ y, vb.2.eval G ρ = some (.int y)
    · obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      obtain ⟨w, s, h₁, -, h₃⟩ := arithR_eval h hx hy
      rw [hr] at h₃
      refine .inr (.inr ⟨w, s, x, y, h₁, hx, hy, ?_⟩)
      cases h' : C.intArith op s w.n x y with
      | none => rfl
      | some z => rw [h'] at h₃; cases h₃
    · exact .inr (.inl fun y hy => hb ⟨y, hy⟩)
  · exact .inl fun x hx => ha ⟨x, hx⟩

/-- A function pointer type: accessed with the `fnPtr` chunk in the C
semantics, and outside the first slice's lowered loads and stores. -/
def IsFnPtr : CType → Prop
  | .pointer ⟨.function _, _, _⟩ => True
  | _ => False

/-- An access of a lowered scalar type, other than a function pointer,
uses the chunk of the lowered type. -/
theorem chunk_of_sty {T : Target} {q : QualType} {t : Sty} {c : C.Chunk} {al : Nat}
    (hs : styOf? T q.ty = some t) (hf : ¬ IsFnPtr q.ty) (ha : C.accessOf T q = some (c, al)) :
    c = Cfg.chunkOf t ∧ C.alignOf T q.ty = some al := by
  have hca : C.chunkOf T q.ty = some c ∧ C.alignOf T q.ty = some al := by
    simp only [C.accessOf] at ha
    split at ha
    · rename_i hc hal; cases ha; exact ⟨hc, hal⟩
    · cases ha
  refine ⟨?_, hca.2⟩
  have hc := hca.1
  generalize q.ty = ty at hs hf hc
  cases ty with
  | int k =>
    by_cases hb : k = .bool
    · subst hb; simp [styOf?] at hs
    · obtain ⟨w, s, rfl⟩ : ∃ w s, t = .int w s := by
        cases t with
        | int w s => exact ⟨w, s, rfl⟩
        | ptr =>
          have : styOf? T (.int k) = (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k) := by
            cases k <;> first | exact absurd rfl hb | rfl
          rw [this] at hs
          cases hw : bitsOf (T.intWidth k) <;> simp [hw] at hs
      have hc' : C.chunkOf T (.int k) = some (.int (T.intLayout k).size (T.isSigned k)) := by
        cases k <;> first | exact absurd rfl hb | rfl
      rw [hc'] at hc; cases hc
      obtain ⟨-, -, rfl⟩ := styOf_int hs
      simp [Cfg.chunkOf, styOf_bytes hs]
  | pointer p =>
    simp only [styOf?, Option.some.injEq] at hs; subst hs
    obtain ⟨pt, pq, pw⟩ := p
    cases pt <;> simp_all [C.chunkOf, IsFnPtr, Cfg.chunkOf]
  | _ => simp [styOf?] at hs

end VerifiedCC.Proof.Lower
