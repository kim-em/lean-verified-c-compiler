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

/-- `_Bool` is lowered to the unsigned byte. -/
theorem styOf_bool {es : Array EnumInfo} : styOf? es Target.x86_64_linux (.int .bool) = some (.int .b8 false) := rfl

/-- An enumerated type of the slice is lowered as its compatible integer
type (`Slice.enumSliceKind?`). -/
theorem styOf?_enum_int {es : Array EnumInfo} {T : Target} {e : Nat} {k : IntKind} {fl : Bool}
    (he : Frontend.Slice.enumSliceKind? es e = some k) : styOf? es T (.enum e) fl = styOf? es T (.int k) fl := by
  have hok := Frontend.Slice.enumSliceKind?_ok he
  have hb := Frontend.Slice.enumSliceKind?_ne_bool he
  cases fl <;> simp only [styOf?, he, Option.bind_some] <;>
    cases k <;> first | exact absurd rfl hb | rfl | cases hok

/-- The lowered type of an integer type other than `_Bool`: its width
and signedness. -/
theorem styOf_int {es : Array EnumInfo} {T : Target} {k : IntKind} {w : Bits} {s : Bool} (h : styOf? es T (.int k) = some (.int w s))
    (hb : k ≠ .bool) : k ≠ .bool ∧ w.n = T.intWidth k ∧ s = T.isSigned k := by
  · have : styOf? es T (.int k) = (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k) := by
      cases k <;> first | exact absurd rfl hb | rfl | simp [styOf?] at h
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
theorem inRange_iff_intFits {es : Array EnumInfo} {T : Target} {k : IntKind} {w : Bits} {s : Bool}
    (h : styOf? es T (.int k) = some (.int w s)) (hb : k ≠ .bool) (v : Int) : C.InRange T k v ↔ Sty.IntFits w s v := by
  obtain ⟨-, hw, hs⟩ := styOf_int h hb
  unfold C.InRange Target.intMin Target.intMax Sty.IntFits
  rw [← hs, ← hw]
  cases s <;> cases w <;> simp [Bits.n, C.FitsSigned] <;> omega

/-- The range of `ptrdiff_t`, lowered to `.offset`. -/
theorem inRange_offset {es : Array EnumInfo} {T : Target} {k : IntKind} (h : styOf? es T (.int k) = some .offset) (v : Int) :
    C.InRange T k v ↔ C.FitsSigned 64 v := by
  have hb : k ≠ .bool := by
    rintro rfl
    have he : styOf? es T (.int .bool) = if (T.intLayout .bool).size = 1 then some (.int .b8 false) else none := rfl
    rw [he] at h; split at h <;> simp at h
  rw [inRange_iff_intFits h hb]; simp [Sty.IntFits, Bits.n]

/-- The lowered integer conversion is `C.convInt`. -/
theorem convTo_convInt {es : Array EnumInfo} {T : Target} {k : IntKind} {w : Bits} {s : Bool} (h : styOf? es T (.int k) = some (.int w s))
    (hb : k ≠ .bool) (x : Int) : convTo w s x = C.convInt T k x := by
  obtain ⟨hb, hw, hs⟩ := styOf_int h hb
  simp only [convTo, C.convInt, hb, ite_false, hw, hs]

/-- A lowered integer type comes from an integer type. -/
theorem styOf_int_inv {es : Array EnumInfo} {T : Target} {t : CType} {w : Bits} {s : Bool} (h : styOf? es T t = some (.int w s)) :
    ∃ k, C.intKindIn es t = some k ∧ styOf? es T (.int k) = some (.int w s) ∧ (t ≠ .int .bool → k ≠ .bool) ∧
      (t = .int k ∨ ∃ e, t = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some k) := by
  cases t with
  | int k => exact ⟨k, rfl, h, fun hb hk => hb (by rw [hk]), .inl rfl⟩
  | enum e =>
    cases he : Frontend.Slice.enumSliceKind? es e with
    | none => simp [styOf?, he] at h
    | some k =>
      refine ⟨k, ?_, (styOf?_enum_int he).symm.trans h, fun _ => Frontend.Slice.enumSliceKind?_ne_bool he, .inr ⟨e, rfl, he⟩⟩
      simp [C.intKindIn, Frontend.Slice.enumSliceKind?_enumKind he]
  | _ => simp [styOf?] at h

/-- The width in bytes of a lowered integer type is the C type's size. -/
theorem styOf_bytes {es : Array EnumInfo} {T : Target} {k : IntKind} {w : Bits} {s : Bool} (h : styOf? es T (.int k) = some (.int w s))
    (hb : k ≠ .bool) : w.bytes = (T.intLayout k).size := by
  obtain ⟨hb, hw, -⟩ := styOf_int h hb
  cases k
  case bits => simp [styOf?] at h
  all_goals first | exact absurd rfl hb |
    (simp only [Bits.bytes, hw, Target.intWidth]
     split <;> rename_i hc <;> first | exact absurd hc (by decide) | simp)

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
semantics, and outside the slice's lowered loads and stores. -/
def IsFnPtr : CType → Prop
  | .pointer ⟨.function _, _, _⟩ => True
  | _ => False

/-- An access of a lowered scalar type, other than a function pointer,
uses the chunk of the lowered type. -/
theorem chunk_of_sty {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {t : Sty} {c : C.Chunk} {al : Nat}
    (hs : styOf? es T q.ty = some t) (hf : ¬ IsFnPtr q.ty) (hnb : q.ty ≠ .int .bool) (ha : C.accessOf T es q = some (c, al)) :
    c = Cfg.chunkOf t ∧ C.alignOf T es q.ty = some al := by
  have hca : C.chunkOf T es q.ty = some c ∧ C.alignOf T es q.ty = some al := by
    simp only [C.accessOf] at ha
    split at ha
    · rename_i hc hal; cases ha; exact ⟨hc, hal⟩
    · cases ha
  refine ⟨?_, hca.2⟩
  have hc := hca.1
  generalize q.ty = ty at hs hf hc hnb
  cases ty with
  | int k =>
    by_cases hb : k = .bool
    · subst hb; exact absurd rfl hnb
    · obtain ⟨w, s, rfl⟩ : ∃ w s, t = .int w s := by
        cases t with
        | int w s => exact ⟨w, s, rfl⟩
        | ptr | flt _ =>
          have : styOf? es T (.int k) = (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k) := by
            cases k <;> first | exact absurd rfl hb | rfl | simp [styOf?] at hs
          rw [this] at hs
          cases hw : bitsOf (T.intWidth k) <;> simp [hw] at hs
      have hc' : C.chunkOf T es (.int k) = some (.int (T.intLayout k).size (T.isSigned k)) := by
        cases k <;> first | exact absurd rfl hb | rfl | simp [styOf?] at hs
      rw [hc'] at hc; cases hc
      obtain ⟨-, -, rfl⟩ := styOf_int hs hb
      simp [Cfg.chunkOf, styOf_bytes hs hb]
  | pointer p =>
    simp only [styOf?, Option.some.injEq] at hs; subst hs
    obtain ⟨pt, pq, pw⟩ := p
    cases pt <;> simp_all [C.chunkOf, IsFnPtr, Cfg.chunkOf]
  | enum e =>
    cases he : Frontend.Slice.enumSliceKind? es e with
    | none => simp [styOf?, he] at hs
    | some k =>
      have hb := Frontend.Slice.enumSliceKind?_ne_bool he
      have hok := Frontend.Slice.enumSliceKind?_ok he
      have hs' : styOf? es T (.int k) = some t := (styOf?_enum_int he).symm.trans hs
      obtain ⟨w, s, rfl⟩ : ∃ w s, t = .int w s := by
        cases t with
        | int w s => exact ⟨w, s, rfl⟩
        | ptr | flt _ =>
          have : styOf? es T (.int k) = (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k) := by
            cases k <;> first | exact absurd rfl hb | rfl | cases hok
          rw [this] at hs'
          cases hw : bitsOf (T.intWidth k) <;> simp [hw] at hs'
      simp only [C.chunkOf, Frontend.Slice.enumSliceKind?_enumKind he] at hc
      split at hc
      · cases hc
        obtain ⟨-, -, rfl⟩ := styOf_int hs' hb
        simp [Cfg.chunkOf, styOf_bytes hs' hb]
      · cases hc
  | _ => simp [styOf?] at hs

/-- An access of `_Bool`: the C semantics' `_Bool` chunk, one byte,
which the lowering's unsigned byte reads and writes the same way but
for the non-value representations (`ExprBool.lean`). -/
theorem chunk_of_bool {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {c : C.Chunk} {al : Nat}
    (hq : q.ty = .int .bool) (ha : C.accessOf T es q = some (c, al)) :
    c = .bool ∧ C.alignOf T es q.ty = some al := by
  simp only [C.accessOf] at ha
  split at ha
  · rename_i hc hal; cases ha; rw [hq] at hc; exact ⟨by simpa [C.chunkOf] using hc.symm, hal⟩
  · cases ha

/-! ### `_Bool`'s chunk -/

/-- The C chunk of an access at a lowered scalar type: the type's
chunk, or, for a `_Bool`, the C semantics' `_Bool` chunk, which the
unsigned byte the type is lowered to writes the same way and reads the
same way where C reads it at all; or, for a pointer to a function, the
C semantics' `fnPtr` chunk, which the lowered pointer writes the same
way and reads as a marked `load` (`readKind`, `IR.fnChunk`). -/
def ChunkR (c : C.Chunk) (t : Sty) : Prop :=
  c = Cfg.chunkOf t ∨ (c = .bool ∧ t = .int .b8 false) ∨ (c = .fnPtr ∧ t = .ptr)

theorem ChunkR.refl (t : Sty) : ChunkR (Cfg.chunkOf t) t := .inl rfl

theorem ChunkR.eq {c : C.Chunk} {t : Sty} (h : ChunkR c t) (ht : t ≠ .int .b8 false) (hc : c ≠ .fnPtr) :
    c = Cfg.chunkOf t := by
  rcases h with h | ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h ht
  · exact absurd h hc

theorem ChunkR.size {c : C.Chunk} {t : Sty} (h : ChunkR c t) : c.size = (Cfg.chunkOf t).size := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem encode_bool (v : C.Val) : C.Mem.encode .bool v = C.Mem.encode (.int 1 false) v := by
  cases v <;> rfl

theorem encode_fnPtr (v : C.Val) : C.Mem.encode .fnPtr v = C.Mem.encode .ptr v := by
  cases v <;> rfl

theorem ChunkR.store_iff {c : C.Chunk} {t : Sty} (h : ChunkR c t) {m m' : C.Mem} {al p v b off} :
    m.Store c al p v b off m' ↔ m.Store (Cfg.chunkOf t) al p v b off m' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · constructor
    · rintro ⟨hr, hb, hw, he⟩; exact ⟨hr, hb, hw, (encode_bool v).symm.trans he⟩
    · rintro ⟨hr, hb, hw, he⟩; exact ⟨hr, hb, hw, (encode_bool v).trans he⟩
  · constructor
    · rintro ⟨hr, hb, hw, he⟩; exact ⟨hr, hb, hw, (encode_fnPtr v).symm.trans he⟩
    · rintro ⟨hr, hb, hw, he⟩; exact ⟨hr, hb, hw, (encode_fnPtr v).trans he⟩

theorem ChunkR.init_iff {c : C.Chunk} {t : Sty} (h : ChunkR c t) {m m' : C.Mem} {al p v b off} :
    m.Initialise c al p v b off m' ↔ m.Initialise (Cfg.chunkOf t) al p v b off m' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · constructor
    · rintro ⟨hr, hb, he⟩; exact ⟨hr, hb, (encode_bool v).symm.trans he⟩
    · rintro ⟨hr, hb, he⟩; exact ⟨hr, hb, (encode_bool v).trans he⟩
  · constructor
    · rintro ⟨hr, hb, he⟩; exact ⟨hr, hb, (encode_fnPtr v).symm.trans he⟩
    · rintro ⟨hr, hb, he⟩; exact ⟨hr, hb, (encode_fnPtr v).trans he⟩

theorem intOfBytes_byte (v : BitVec 8) : C.intOfBytes false [v] = v.toNat := by
  simp [C.intOfBytes, C.natOfBytes]

/-- What C reads as a `_Bool`, the unsigned byte reads the same way. -/
theorem decode_bool_int {m m' : C.Mem} {bs : List C.AByte} {v : C.Val} (h : C.Mem.Decode m .bool bs m' v) :
    C.Mem.Decode m (.int 1 false) bs m' v := by
  cases h with
  | bool he hi _ =>
    have := C.Mem.Decode.int (n := 1) (s := false) he hi
    rwa [intOfBytes_byte] at this
  | indet h₁ h₂ he hi => exact .indet (by simp) (by simp) he hi

theorem intBytes_single {m : C.Mem} {x : C.AByte} {ints : List (BitVec 8)} (h : m.intBytes [x] = some ints) :
    ∃ y, ints = [y] := by
  unfold C.Mem.intBytes at h
  cases hx : m.intByte x <;> simp [hx] at h
  exact ⟨_, h.symm⟩

theorem load_bool_val {m m' : C.Mem} {al p b off} {v : C.Val} (h : m.Load .bool al p b off m' v) :
    v = .undef ∨ ∃ y : BitVec 8, v = .int y.toNat ∧ y.toNat ≤ 1 := by
  cases h with
  | mk _ _ hd =>
    cases hd with
    | bool _ _ hle => exact .inr ⟨_, rfl, hle⟩
    | indet => exact .inl rfl

theorem load_bool_int {m m' : C.Mem} {al p b off} {v : C.Val} (h : m.Load .bool al p b off m' v) :
    m.Load (.int 1 false) al p b off m' v := by
  cases h with
  | mk hr hb hd => exact .mk hr hb (decode_bool_int hd)

/-- The C read of an lvalue of type `q` at chunk `c` is the step of its
lowered `load` at `t` (`readKind_loadAt`; a `_Bool`'s read is no
character read, and reads as the unsigned byte's; a pointer to a
function's is the marked `load`'s, at `IR.fnChunk`). -/
theorem ChunkR.loadAt {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {c : C.Chunk} {t : Sty} {al' : Nat} (hacc : C.accessOf T es q = some (c, al'))
    (h : ChunkR c t) {m m' : C.Mem} {al p b off} {v : C.Val}
    (hl : m.LoadV c al p b off m' v) : IR.LoadAt (readKind T es q) m (Cfg.chunkOf t) al p b off m' v := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact readKind_loadAt hacc hl
  · have hf : readKind T es q = .plain := by unfold readKind; rw [hacc]; rfl
    rw [hf]
    exact load_bool_int (hl.load_of_nonPick rfl)
  · have hf : readKind T es q = .fnPtr := by unfold readKind; rw [hacc]
    rw [hf]
    exact hl

end VerifiedCC.Proof.Lower
