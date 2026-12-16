/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsSmallGaps

/-!
# Regression tests of the C semantics: enumerated types at the ABI boundary

docs/C-SEMANTICS.md, *Enumerated types at the boundary*. An enumerated
value crosses the boundary with the environment as a value of the
enumerated type's compatible integer type (C17 6.7.2.2p4,
`EnumInfo.compatible`). These import only the definitions, and
`scripts/mutation_check.py` checks that each rejects its mutation
(docs/design/MUTATIONS.md, *Enumerated types at the boundary*):

* reading (`OfAbi.enum`): `ext_enum_ret_step` (an external `enum u
  get(void)` returning 1 resumes its caller with 1, `Step.extRet`),
  `ofAbi_enum_compatible` (the bits are read with the compatible type's
  signedness: `0xFFFFFFFF` is 4294967295 for `unsigned int`, -1 for
  `int`, and a value no constant names is still a value),
  `ofAbi_enum_packed` (a packed enumeration's compatible type is one
  byte wide), `ofAbi_enum_width` (another width, an SSE value, or an
  entry the table lacks is no value), `ext_enum_ret_bad_width` (so a
  return of 64 bits from `get` is the environment's violation, and
  `extRet` does not take it), `callIn_enum_readable` (a callback's
  `enum u` argument of 32 bits is readable, one of 64 bits is not);
* passing (`ToAbi.enum`): `toAbi_enum_compatible` (an enumerated value
  is passed as its compatible type's bits; an indeterminate one has no
  ABI value), `toAbiRet_missing_enum` (`ToAbiRet.missingEnum`: the
  missing value of an `enum` function is any bits of the compatible
  type's width, and no other width);
* the parameters no rule binds (`EnumParams`): `int_enum_param_not_ub`
  (a ready call from the units into a definition with an `enum`
  parameter is not undefined, `IntEnumParam` in `CallUBGuard`),
  `callIn_enum_param_no_ub` (nor is such a callback, `Step.callInUB`).
-/

namespace VerifiedCC.C.SemTestsEnumAbi

open CFrontend CFrontend.Ast
open VerifiedCC.C.SemTests

variable (log : List Event)

/-- An enumeration entry with compatible type `k` and constants `cs`. -/
def eInfo (k : IntKind) (cs : Array (String × Int)) : EnumInfo :=
  { tag := none, compatible := k, fixedUnderlying := false, enumerators := cs, complete := true }

/-- `enum u { A, B }` (compatible type `unsigned int`, as GCC chooses it),
`enum s { M = -1 }` (`int`) and `enum __attribute__((packed)) c { C = 200 }`
(`unsigned char`): the frontend's entries for them
(`SemTestsEnumAbiFrontend.frontend_enum_compatible`). -/
def enums : Array EnumInfo :=
  #[eInfo .uint #[("A", 0), ("B", 1)], eInfo .int #[("M", -1)], eInfo .uchar #[("C", 200)]]

/-- A unit with these enumerations. -/
def unitE : Program := { unitA with enums }

def LE : Linked := { target := T, units := [unitE] }

/-- The enumerated type of entry `e`. -/
def eTy (e : Nat) : QualType := .mk (.enum e) {} none

/-- A pending call to the external `get`, of result type `eTy e`, from
unit 0. -/
def getFrame (e : Nat) : Frame := .pending "get" [] [] (eTy e) (.hole []) .discard .stop actA

theorem LE_enums : LE.enums actA.unit = enums := rfl

/-! ### Reading an enumerated value (`OfAbi.enum`) -/

/-- **An external `enum u get(void)` returning 1 resumes its caller with
the value 1** (`Step.extRet`): the 32 bits are read as an `unsigned int`. -/
theorem ext_enum_ret_step (m : Mem) :
    Step LE EnvSpec.any log (.wait [getFrame 0] m) (some (.extRet (some (.mk 32 1)) []))
      (.expr (.val (.int 1) (Footprint.settleCall [])) .discard .stop actA [] m) :=
  .extRet trivial .nil (.val (.enum rfl (OfAbi.int (n := 4) (v := 1) (by decide) rfl rfl))) .here

/-- The bits are read with the compatible type's signedness: all ones are
4294967295 for `enum u` (`unsigned int`) and -1 for `enum s` (`int`);
`0x7FFFFFFF` for `enum s` names no constant and is still its value
(C17 6.7.2.2p4: the type holds every value of the compatible type). -/
theorem ofAbi_enum_compatible (m : Mem) :
    OfAbi T #[] enums m (.enum 0) (.mk 32 0xFFFFFFFF) m (.int 4294967295) ∧
      OfAbi T #[] enums m (.enum 1) (.mk 32 0xFFFFFFFF) m (.int (-1)) ∧
      OfAbi T #[] enums m (.enum 1) (.mk 32 0x7FFFFFFF) m (.int 2147483647) :=
  ⟨.enum rfl (OfAbi.int (n := 4) (by decide) rfl rfl), .enum rfl (OfAbi.int (n := 4) (by decide) rfl rfl),
    .enum rfl (OfAbi.int (n := 4) (by decide) rfl rfl)⟩

/-- A packed enumeration (compatible type `unsigned char`) is one byte:
255 reads as 255, which no constant names. -/
theorem ofAbi_enum_packed (m : Mem) :
    OfAbi T #[] enums m (.enum 2) (.mk 8 255) m (.int 255) :=
  .enum rfl (OfAbi.int (n := 1) (by decide) rfl rfl)

/-- Another width than the compatible type's, an SSE value, or an entry
the unit's table does not have, is no value of an enumerated type. -/
theorem ofAbi_enum_width (m m' : Mem) (v : Val) (x : BitVec 64) (y : BitVec 32) (z : BitVec 32) :
    ¬ OfAbi T #[] enums m (.enum 0) (.mk 64 x) m' v ∧ ¬ OfAbi T #[] enums m (.enum 2) (.mk 32 y) m' v ∧
      ¬ OfAbi T #[] enums m (.enum 0) (.sse 32 y) m' v ∧ ¬ OfAbi T #[] enums m (.enum 3) (.mk 32 z) m' v := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases h with
    | enum he h =>
      cases he
      generalize hav : AbiVal.mk 64 x = av at h
      cases h with
      | int _ _ hn => cases hn; cases hav
  · cases h with
    | enum he h =>
      cases he
      generalize hav : AbiVal.mk 32 y = av at h
      cases h with
      | int _ _ hn => cases hn; cases hav
  · cases h with
    | enum he h =>
      cases he
      cases h
  · cases h with
    | enum he _ => cases he

/-- **A 64-bit return from `enum u get(void)` is the environment's
violation**, and `Step.extRet` does not take it: the program is not
blamed, and the call returns no value. -/
theorem ext_enum_ret_bad_width (m : Mem) (x : BitVec 64) :
    EnvViolation LE EnvSpec.any log [getFrame 0] m (.extRet (some (.mk 64 x)) []) ∧
      ∀ s, ¬ Step LE EnvSpec.any log (.wait [getFrame 0] m) (some (.extRet (some (.mk 64 x)) [])) (.expr s .discard .stop actA [] m) := by
  have hno : ∀ m₂ v, ¬ OfAbiRet LE (LE.comps actA.unit) (LE.enums actA.unit) m (eTy 0).ty (some (.mk 64 x)) m₂ v := by
    intro m₂ v h
    cases h with
    | val h => exact (ofAbi_enum_width m m₂ v x 0 0).1 h
  refine ⟨.inr ⟨m, .nil, .inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl, fun ⟨m₂, v, h⟩ => hno m₂ v h⟩)⟩, ?_⟩
  intro s h
  cases h with
  | extRet _ hops hv _ => cases hops; exact hno _ _ hv

/-- A callback's argument for an `enum u` parameter is read as an
`unsigned int` (`ArgsReadable`, as `Step.callIn` reads it): 32 bits are
readable, 64 are not (the environment's violation). -/
theorem callIn_enum_readable (m : Mem) :
    ArgsReadable LE.target (LE.comps 0) (LE.enums 0) m [.enum 0] [.mk 32 5] ∧
      ¬ ArgsReadable LE.target (LE.comps 0) (LE.enums 0) m [.enum 0] [.mk 64 5] := by
  refine ⟨?_, ?_⟩
  · simp only [ArgsReadable, show noAbiTy LE.target (.enum 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      and_true]
    exact ⟨_, _, .enum rfl (OfAbi.int (n := 4) (by decide) rfl rfl)⟩
  · simp only [ArgsReadable, show noAbiTy LE.target (.enum 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      and_true, not_exists]
    intro m₁ v h
    exact (ofAbi_enum_width m m₁ v 5 0 0).1 h

/-! ### Passing an enumerated value (`ToAbi.enum`, `ToAbiRet.missingEnum`) -/

/-- An enumerated value is passed as the bits of its compatible type
(-1 of `enum s` as all ones, 200 of the packed `enum c` as one byte); an
indeterminate one has no ABI value (undefined to pass, as for an
integer). -/
theorem toAbi_enum_compatible (m m' : Mem) (a : AbiVal) :
    ToAbi T #[] enums m (.enum 1) (.int (-1)) m (.mk 32 0xFFFFFFFF) ∧
      ToAbi T #[] enums m (.enum 2) (.int 200) m (.mk 8 200) ∧
      ¬ ToAbi T #[] enums m (.enum 0) .undef m' a := by
  refine ⟨.enum rfl (.int (n := 4) rfl), .enum rfl (.int (n := 1) rfl), fun h => ?_⟩
  cases h with
  | enum he h => cases he; cases h

/-- The missing value of an `enum u` function (C17 6.9.1p12): any 32
bits, and not 64 (`ToAbiRet.missingEnum`). -/
theorem toAbiRet_missing_enum (a : BitVec 32) (b : BitVec 64) (m m' : Mem) :
    ToAbiRet LE #[] enums m (.enum 0) .void m (some (.mk 32 a)) ∧
      ¬ ToAbiRet LE #[] enums m (.enum 0) .void m' (some (.mk 64 b)) := by
  refine ⟨.missingEnum rfl rfl, fun h => ?_⟩
  cases h with
  | val h => cases h with | enum he h => cases he; cases h
  | missing _ hw => cases hw
  | missingEnum he hw => cases he; cases hw

/-! ### Parameters no rule binds (`EnumParams`) -/

/-- A call from the units, ready but for binding, into a definition with
a parameter of enumerated type (`IntEnumParam`) is not undefined: the
guard of `Step.callUB` fails (outside the domain). -/
theorem int_enum_param_not_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids}
    (hx : IntEnumParam L m kids) (hr : CallReady L E log u₀ m args fty kids) :
    ¬ CallUBGuard L E log u₀ m args fty kids := by
  rintro (⟨-, -, -, h⟩ | h)
  · exact h hx
  · exact h hr

/-- A callback into a definition with a parameter of enumerated type has
no step to undefined behaviour (`Step.callInUB` needs `¬ EnumParams`),
though its argument is read: it is outside the domain. -/
theorem callIn_enum_param_no_ub (L : Linked) (E : EnvSpec) {stk m f args ops}
    (hv : ∀ u d body, CallInTarget L m f u d body → EnumParams body) :
    ¬ Step L E log (.wait stk m) (some (.callIn f args ops)) .wrong := by
  intro h
  cases h with
  | callInUB _ ht _ _ _ _ hno _ => exact hno (hv _ _ _ ht)

end VerifiedCC.C.SemTestsEnumAbi
