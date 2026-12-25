/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsCallInMem
import VerifiedCC.C.RevealSharedFacts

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
  return of 64 bits from `get` does not have the result's shape: it is
  impossible, no violation, and `extRet` does not take it),
  `callIn_enum_readable` (an `enum u` argument of 32 bits is readable,
  one of 64 bits is not);
* `enum_toBool`: an enumerated result converts to `_Bool`, and to `int`
  as its compatible type;
* passing (`ToAbi.enum`): `toAbi_enum_compatible` (an enumerated value
  is passed as its compatible type's bits; an indeterminate one has no
  ABI value), `toAbiRet_missing_enum` (`ToAbiRet.missingEnum`: the
  missing value of an `enum` function is any bits of the compatible
  type's width, and no other width);
* the unit's own table at the steps: `extRet_enum_unit_table`,
  `extRet_noreturn_enum`, `retOut_enum_step`, `retOut_enum_own_table`, `extCall_enum_step` (unit 1's enum 0 is 32 bits
  wide, unit 0's 8: `Step.extRet`, `Step.retOut` and
  `CallStep.external` use the table of the activation's unit, and the
  shape rule `RetShape` its table too);
* the parameters no rule binds (`EnumParams`: atomic, or with no chunk,
  such as `enum b : bool`): `enum_compat_ty` and
  `enum_fun_compat` (an enumerated type and its compatible integer type
  are compatible, at any depth, by `Linked.CompatTy`), `int_enum_param_not_ub`
  (a call from the units into a definition with such a parameter
  that could be valid is not undefined, `IntEnumCall` in `CallUBGuard`),
  `cb_cross_unit_not_ub` (from another unit, read in the callee's
  tables), `int_enum_incompat_ub` (one through an incompatible type is, and
  `int_enum_arity_ub` one with too few arguments), `cb_cbk_not_enumCall`
  (`cb`'s and `cbk`'s `enum u`, wider than a byte, are bound: no call
  into them is in this case), `take_ext_call_ok`, `take_enum_step`,
  `get_take_roundtrip`, `get_ext_call_ok`, `get_call_step` and
  `take_get_trace` (an external `take(get())`: the call of `get`, its
  return, then the call of `take`),
  `int_enum_param_missing_ub` (as is one passing the missing value of a
  call), `int_enum_param_unpassable_ub` and `unpassable_args` (or an
  indeterminate value or a dangling pointer),
  `callIn_enum_param_no_ub` (nor is such a callback, `Step.callInUB`),
  and `callIn_enum_param_uncovered` (such a definition is outside the ABI
  relation's domain, `DefCovered`: its call in is `callInUncovered`, and
  a `callIn` there is impossible).
-/

namespace VerifiedCC.C.SemTestsEnumAbi

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

variable (log : List Event)

/-- An enumeration entry with compatible type `k` and constants `cs`. -/
def eInfo (k : IntKind) (cs : Array (String × Int)) : EnumInfo :=
  { tag := none, compatible := k, fixedUnderlying := false, enumerators := cs, complete := true }

/-- `enum u { A, B }` (compatible type `unsigned int`, as GCC chooses it),
`enum s { M = -1 }` (`int`), `enum __attribute__((packed)) c { C = 200 }`
(`unsigned char`), `enum x { X = 5 }` (`unsigned int` again) and the GNU
forward declaration `enum p;` (incomplete, its compatible type the
frontend's placeholder `unsigned int`): the frontend's entries for them
(`SemTestsEnumAbiFrontend.frontend_enum_compatible`); and C23's `enum b :
bool { F, T }` (hand-built), one byte with no chunk. -/
def enums : Array EnumInfo :=
  #[eInfo .uint #[("A", 0), ("B", 1)], eInfo .int #[("M", -1)], eInfo .uchar #[("C", 200)],
    eInfo .uint #[("X", 5)], { eInfo .uint #[] with complete := false },
    { eInfo .bool #[("F", 0), ("T", 1)] with fixedUnderlying := true }]

/-- A unit with these enumerations. -/
def unitE : Program := { unitA with enums }

def LE : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitE] }

/-- The enumerated type of entry `e`. -/
def eTy (e : Nat) : QualType := .mk (.enum e) {} none

/-- A pending call to the external `get`, of result type `eTy e`, from
unit 0. -/
def getFrame (e : Nat) : Frame := .pending "get" [] [] (eTy e) (.hole []) .discard .stop actA

theorem LE_enums : LE.enums actA.unit = enums := rfl

/-! ### Reading an enumerated value (`OfAbi.enum`) -/

/-- **An external `enum u get(void)` returning 1 resumes its caller with
the value 1** (`Step.extRet`): the 32 bits are read as an `unsigned int`. -/
theorem ext_enum_ret_step (m : Mem) (hbr : ¬ RetBreach log m) :
    Step LE EnvSpec.any log (.wait [getFrame 0] m) (some (.extRet (some (.mk 32 1)) []))
      (.expr (.val (.int 1) (Footprint.settleCall [])) .discard .stop actA [] m.popView) :=
  .extRet trivial .nil (.val (.enum rfl rfl (OfAbi.int (n := 4) (v := 1) (by decide) rfl rfl))) .here hbr

/-- The bits are read with the compatible type's signedness: all ones are
4294967295 for `enum u` (`unsigned int`) and -1 for `enum s` (`int`);
`0x7FFFFFFF` for `enum s` names no constant and is still its value
(GCC's representation, which `OfAbi.enum` models: an enumerated value is
any value of the compatible type; C17 6.7.2.2p4 asks only that the
compatible type represent every enumerator). -/
theorem ofAbi_enum_compatible (m : Mem) :
    OfAbi T #[] enums m (.enum 0) (.mk 32 0xFFFFFFFF) m (.int 4294967295) ∧
      OfAbi T #[] enums m (.enum 1) (.mk 32 0xFFFFFFFF) m (.int (-1)) ∧
      OfAbi T #[] enums m (.enum 1) (.mk 32 0x7FFFFFFF) m (.int 2147483647) :=
  ⟨.enum rfl rfl (OfAbi.int (n := 4) (by decide) rfl rfl), .enum rfl rfl (OfAbi.int (n := 4) (by decide) rfl rfl),
    .enum rfl rfl (OfAbi.int (n := 4) (by decide) rfl rfl)⟩

/-- A packed enumeration (compatible type `unsigned char`) is one byte:
255 reads as 255, which no constant names. -/
theorem ofAbi_enum_packed (m : Mem) :
    OfAbi T #[] enums m (.enum 2) (.mk 8 255) m (.int 255) :=
  .enum rfl rfl (OfAbi.int (n := 1) (by decide) rfl rfl)

/-- Another width than the compatible type's, an SSE value, an entry
the unit's table does not have, or an incomplete entry (`enum p;`, its
compatible type a placeholder, even at that placeholder's width), is no
value of an enumerated type. -/
theorem ofAbi_enum_width (m m' : Mem) (v : Val) (x : BitVec 64) (y : BitVec 32) (z : BitVec 32) :
    ¬ OfAbi T #[] enums m (.enum 0) (.mk 64 x) m' v ∧ ¬ OfAbi T #[] enums m (.enum 2) (.mk 32 y) m' v ∧
      ¬ OfAbi T #[] enums m (.enum 0) (.sse 32 y) m' v ∧ ¬ OfAbi T #[] enums m (.enum 6) (.mk 32 z) m' v ∧
      ¬ OfAbi T #[] enums m (.enum 4) (.mk 32 z) m' v := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases h with
    | enum he _ h =>
      cases he
      generalize hav : AbiVal.mk 64 x = av at h
      cases h with
      | int _ _ hn => cases hn; cases hav
  · cases h with
    | enum he _ h =>
      cases he
      generalize hav : AbiVal.mk 32 y = av at h
      cases h with
      | int _ _ hn => cases hn; cases hav
  · cases h with
    | enum he _ h =>
      cases he
      cases h
  · cases h with
    | enum he _ _ => cases he
  · cases h with
    | enum he hc _ => cases he; cases hc

/-- **A 64-bit return from `enum u get(void)` is impossible**: it does not
have the shape of the enum's compatible type, 32 bits (`RetShape`), so it
is no violation of the environment's either, and `Step.extRet` does not
take it: the program is not blamed, and the call returns no value. -/
theorem ext_enum_ret_bad_width (m : Mem) (x : BitVec 64) :
    ¬ EnvViolation LE EnvSpec.any log [getFrame 0] m (.extRet (some (.mk 64 x)) []) ∧
      ∀ s m', ¬ Step LE EnvSpec.any log (.wait [getFrame 0] m) (some (.extRet (some (.mk 64 x)) [])) (.expr s .discard .stop actA [] m') := by
  have hno : ∀ m₂ v, ¬ OfAbiRet LE (LE.comps actA.unit) (LE.enums actA.unit) m (eTy 0).ty (some (.mk 64 x)) m₂ v := by
    intro m₂ v h
    cases h with
    | val h => exact (ofAbi_enum_width m m₂ v x 0 0).1 h
  refine ⟨fun h => absurd (show tyShape LE.target (LE.comps 0) (LE.enums 0) (.enum 0) = some (.int 64) from h.1)
    (by decide), ?_⟩
  intro s m' h
  cases h with
  | extRet _ hops hv _ => cases hops; exact hno _ _ hv

/-- An argument for an `enum u` parameter is read as an `unsigned int`
(`OfAbiList`, as `Step.callIn` reads it): 32 bits are readable, 64 are
not. -/
theorem callIn_enum_readable (m : Mem) :
    (∃ m₁ vs, OfAbiList LE.target (LE.comps 0) (LE.enums 0) m [.enum 0] [.mk 32 5] m₁ vs) ∧
      ¬ ∃ m₁ vs, OfAbiList LE.target (LE.comps 0) (LE.enums 0) m [.enum 0] [.mk 64 5] m₁ vs := by
  refine ⟨⟨_, _, .cons (.enum rfl rfl (OfAbi.int (n := 4) (by decide) rfl rfl)) .nil⟩, ?_⟩
  rintro ⟨m₁, vs, h⟩
  cases h with
  | cons h _ => exact (ofAbi_enum_width m _ _ 5 0 0).1 h

/-- An enumerated result converts to `_Bool` (`Conv.toBool`, C17
6.3.1.2: `_Bool f(void) { return get(); }`), and to an integer type as
its compatible type does (`Conv.int` through `intKindIn`: `int f(void) {
return get(); }`). -/
theorem enum_toBool (m : Mem) (hP : enumKind P.enums 0 = some .uint) :
    Conv T P m .toBool (.enum 0) (.int .bool) (.int 7) m (.int 1) ∧
      Conv T P m .assign (.enum 0) (.int .int) (.int 7) m (.int (convInt T .int 7)) :=
  ⟨.toBool (t := true) rfl, .int (k₁ := .uint) (.inr (.inr (.inr (.inl rfl)))) (by simp [intKindIn, hP]) rfl⟩

/-! ### Passing an enumerated value (`ToAbi.enum`, `ToAbiRet.missingEnum`) -/

/-- An enumerated value is passed as the bits of its compatible type
(-1 of `enum s` as all ones, 200 of the packed `enum c` as one byte); an
indeterminate one has no ABI value (undefined to pass, as for an
integer); a value of an incomplete one (`enum p;`) has none either. -/
theorem toAbi_enum_compatible (m m' : Mem) (a : AbiVal) :
    ToAbi T #[] enums m (.enum 1) (.int (-1)) m (.mk 32 0xFFFFFFFF) ∧
      ToAbi T #[] enums m (.enum 2) (.int 200) m (.mk 8 200) ∧
      ¬ ToAbi T #[] enums m (.enum 0) .undef m' a ∧ ¬ ToAbi T #[] enums m (.enum 4) (.int 0) m' a := by
  refine ⟨.enum rfl rfl (.int (n := 4) rfl), .enum rfl rfl (.int (n := 1) rfl), fun h => ?_, fun h => ?_⟩
  · cases h with
    | enum he _ h => cases he; cases h
  · cases h with
    | enum he hc _ => cases he; cases hc

/-- The missing value of an `enum u` function (C17 6.9.1p12): any 32
bits, and not 64 (`ToAbiRet.missingEnum`); of a packed `enum c`
(`unsigned char`), any 8 bits, and not 32; of an incomplete `enum p`,
none. -/
theorem toAbiRet_missing_enum (a : BitVec 32) (b : BitVec 64) (c : BitVec 8) (m m' : Mem) :
    ToAbiRet LE #[] enums m (.enum 0) .void m (some (.mk 32 a)) ∧
      ¬ ToAbiRet LE #[] enums m (.enum 0) .void m' (some (.mk 64 b)) ∧
      ToAbiRet LE #[] enums m (.enum 2) .void m (some (.mk 8 c)) ∧
      ¬ ToAbiRet LE #[] enums m (.enum 2) .void m' (some (.mk 32 a)) ∧
      ¬ ToAbiRet LE #[] enums m (.enum 4) .void m' (some (.mk 32 a)) := by
  refine ⟨.missingEnum rfl rfl rfl, fun h => ?_, .missingEnum rfl rfl rfl, fun h => ?_, fun h => ?_⟩
  · cases h with
    | val h => cases h with | enum he _ h => cases he; cases h
    | missing _ hw => cases hw
    | missingEnum he _ hw => cases he; cases hw
  · cases h with
    | val h => cases h with | enum he _ h => cases he; cases h
    | missing _ hw => cases hw
    | missingEnum he _ hw => cases he; cases hw
  · cases h with
    | val h => cases h with | enum he hc _ => cases he; cases hc
    | missing _ hw => cases hw
    | missingEnum he hc _ => cases he; cases hc

/-! ### The unit's own table, at the steps

Unit 0's enum 0 is a packed `unsigned char` enumeration, unit 1's is
`enum u` (`unsigned int`): the steps of unit 1 read and pass its enum 0
at 32 bits, not 8. -/

/-- `void cb(enum u x) { return; }`, of unit 1. -/
def cbTy : FunType := .mk (.mk .void {} none) [eTy 0] false true

def cbBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := eTy 0, align := 4, loc := default }, eTy 0, false, none⟩], locals := #[],
    body := .ret none }

def cbDecl : FunctionDecl := { fd "cb" .external .external (some cbBody) with type := cbTy }

/-- `void take(enum u);`, declared by unit 1, defined by the environment. -/
def takeDecl : FunctionDecl := { fd "take" .external .none none with type := cbTy }

/-- `enum u get(void);`, declared by unit 1, defined by the environment. -/
def getTy : FunType := .mk (eTy 0) [] false true

def getDecl : FunctionDecl := { fd "get" .external .none none with type := getTy }

/-- `_Noreturn enum u stop(void);`, declared by unit 1, defined by the
environment. -/
def stopDecl : FunctionDecl := { fd "stop" .external .none none with type := getTy, noreturn := true }

/-- The old-style `void cbk(x) enum u x; { return; }` (C17 6.9.1p13): no
prototype, its parameter declared `enum u` and passed as its promoted
type, `unsigned int` (6.5.2.2p6). -/
def cbkBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := eTy 0, align := 4, loc := default }, .mk (.int .uint) {} none, false, none⟩],
    locals := #[], knr := true, body := .ret none }

def cbkDecl : FunctionDecl :=
  { fd "cbk" .external .external (some cbkBody) with type := .mk (.mk .void {} none) [] false false }

/-- Two units whose enum 0 differ in width; unit 1 defines `cb` and
declares `take`, `get` and the `_Noreturn` `stop`, and defines the
old-style `cbk`. -/
def L2e : Linked :=
  { target := T,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ unitA with enums := #[eInfo .uchar #[("C", 200)]] }, { unitE with functions := #[cbDecl, takeDecl, getDecl, cbkDecl, stopDecl] }] }

/-- `void cbc(enum b x) { return; }`, of unit 1: `enum b` is entry 5 of
`enums`, C23's `enum b : bool`, of compatible type `_Bool`, which has no
chunk, so a parameter no rule binds (`EnumParams`, `chunkOf`). (The
packed `enum c`, entry 2, has had one since docs/design/ENUMS.md E5a.)
Unit 0's table has no entry 5. -/
def cbcTy : FunType := .mk (.mk .void {} none) [eTy 5] false true

def cbcBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := eTy 5, align := 1, loc := default }, eTy 5, false, none⟩], locals := #[],
    body := .ret none }

def cbcDecl : FunctionDecl := { fd "cbc" .external .external (some cbcBody) with type := cbcTy }

/-- The old-style `void cbkx(x, y) enum b x; unsigned y; { return; }`:
`x` passed as `int` (the promoted type of `_Bool`), `y` as
`unsigned int`. -/
def cbkxBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := eTy 5, align := 1, loc := default }, .mk (.int .int) {} none, false, none⟩,
      ⟨{ name := "y", type := .mk (.int .uint) {} none, align := 4, loc := default }, .mk (.int .uint) {} none, false, none⟩],
    locals := #[], knr := true, body := .ret none }

def cbkxDecl : FunctionDecl :=
  { fd "cbkx" .external .external (some cbkxBody) with type := .mk (.mk .void {} none) [] false false }

/-- As `L2e`, unit 1 defining `cbc` and `cbkx`. -/
def L2c : Linked :=
  { target := T,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ unitA with enums := #[eInfo .uchar #[("C", 200)]] }, { unitE with functions := #[cbcDecl, cbkxDecl] }] }

/-- An activation of unit 1, of a function returning its enum 0. -/
def act1 : Act :=
  { actA with unit := 1, fn := { actA.fn with type := .mk (eTy 0) [] false true } }

def getFrame1 : Frame := .pending "get" [] [] (eTy 0) (.hole []) .discard .stop act1

/-- **A return to unit 1 from `enum u get(void)` is read with unit 1's
table** (`Step.extRet`): 32 bits are its value, and no violation of the
environment's; 8 bits, the width of unit 0's enum 0, are not the shape of
unit 1's (`RetShape`), so that return is impossible, not even a
violation. -/
theorem extRet_enum_unit_table (m : Mem) (hbr : ¬ RetBreach log m) :
    Step L2e EnvSpec.any log (.wait [getFrame1] m) (some (.extRet (some (.mk 32 7)) []))
        (.expr (.val (.int 7) (Footprint.settleCall [])) .discard .stop act1 [] m.popView) ∧
      ¬ EnvViolation L2e EnvSpec.any log [getFrame1] m (.extRet (some (.mk 32 7)) []) ∧
      ¬ EnvViolation L2e EnvSpec.any log [getFrame1] m (.extRet (some (.mk 8 7)) []) := by
  have hv : OfAbiRet L2e (L2e.comps 1) (L2e.enums 1) m (eTy 0).ty.nonAtomic (some (.mk 32 7)) m (.int 7) :=
    .val (.enum rfl rfl (OfAbi.int (n := 4) (v := 7) (by decide) rfl rfl))
  refine ⟨.extRet trivial .nil hv .here hbr, ?_, fun h => absurd
    (show tyShape L2e.target (L2e.comps 1) (L2e.enums 1) (.enum 0) = some (.int 8) from h.1) (by decide)⟩
  rintro ⟨-, hbad | ⟨m₁, hops, hnp | hnc | ⟨_, _, _, _, _, _, _, _, _, hst, hnr⟩ | hr⟩⟩
  · cases hbad
  · exact hnp _ _ _ _ _ _ _ _ _ rfl
  · exact hnc trivial
  · cases hops
    cases hst
    exact hnr ⟨_, _, hv⟩
  · cases hops
    exact hbr hr

/-- A pending call to the `_Noreturn` external `stop`, from unit 1. -/
def stopFrame1 : Frame := .pending "stop" [] [] (eTy 0) (.hole []) .discard .stop act1

/-- **A return from unit 1's `_Noreturn enum u stop(void)` is read with
unit 1's table too** (`Step.extRetNoreturnUB`, C17 6.7.4p8): 32 bits
are a value, so the return is undefined after its event; 8 bits, the
width of unit 0's enum 0, are not the shape of unit 1's, so that return
is impossible (`RetShape`), neither the environment's violation nor the
program's undefined behaviour. -/
theorem extRet_noreturn_enum (m : Mem) (hbr : ¬ RetBreach log m) :
    Step L2e EnvSpec.any log (.wait [stopFrame1] m) (some (.extRet (some (.mk 32 7)) [])) .wrong ∧
      ¬ EnvViolation L2e EnvSpec.any log [stopFrame1] m (.extRet (some (.mk 8 7)) []) ∧
      ¬ Step L2e EnvSpec.any log (.wait [stopFrame1] m) (some (.extRet (some (.mk 8 7)) [])) .wrong := by
  have hno : ∀ m₂ v, ¬ OfAbiRet L2e (L2e.comps act1.unit) (L2e.enums act1.unit) m (eTy 0).ty (some (.mk 8 7)) m₂ v := by
    intro m₂ v h
    cases h with
    | val h =>
      cases h with
      | enum he _ h =>
        cases he
        generalize hav : AbiVal.mk 8 7 = av at h
        cases h with
        | int _ _ hn => cases hn; cases hav
  refine ⟨.extRetNoreturnUB trivial .nil (OfAbiRet.val (.enum rfl rfl (OfAbi.int (n := 4) (v := 7) (by decide) rfl rfl)))
      ⟨(1, stopDecl), by rw [show L2e.funDecls ⟨none, "stop"⟩ = [(1, stopDecl)] from rfl]; simp, rfl⟩ hbr,
    fun h => absurd (show tyShape L2e.target (L2e.comps 1) (L2e.enums 1) (.enum 0) = some (.int 8) from h.1)
      (by decide), fun h => ?_⟩
  cases h with
  | extRetNoreturnUB _ hops hv _ =>
    cases hops; exact hno _ _ hv
  | envPlaceUB he _ _ _ hn => simp only [envRespOps, Option.some.injEq] at he; subst he; exact hn ⟨_, .nil⟩

/-- **A function of unit 1 returning its enum 0 to the environment returns
32 bits** (`Step.retOut`, with unit 1's table); with unit 0's table the
value would be 8 bits wide. -/
theorem retOut_enum_step (E : EnvSpec) {k : Cont} {m m₃ m₄ : Mem} {sn : Snapshot}
    (hcl : (m.freeAll k.scopes).ExposeClosure [.int 7] m₃) (hrs : m₃.RevealShared m₄) (hsn : m₄.SnapOK sn) :
    Step L2e E log (.ret (.int 7) k act1 [] m) (some (.retOut (some (.mk 32 7)) sn))
        (.wait (recordEv [] (.retOut (some (.mk 32 7)) (Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet) ∧
      ToAbi L2e.target (L2e.comps 0) (L2e.enums 0) m (.enum 0) (.int 7) m (.mk 8 7) :=
  ⟨.retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.enum rfl rfl (.int (n := 4) rfl))) hcl hrs hsn,
    .enum rfl rfl (.int (n := 1) rfl)⟩

/-- An activation of unit 1, of a function returning its enum 1 (`enum s`,
compatible type `int`), an entry unit 0's table does not have. -/
def act1s : Act :=
  { actA with unit := 1, fn := { actA.fn with type := .mk (eTy 1) [] false true } }

/-- **A return of unit 1's own enum 1 to the environment is a return, and
not undefined** (`Step.retOut` with unit 1's table, and no
`Step.retOutUB`, which would hold had the step looked in unit 0's table,
where entry 1 is missing). -/
theorem retOut_enum_own_table (E : EnvSpec) {k : Cont} {m m₃ m₄ : Mem} {sn : Snapshot}
    (hcl : (m.freeAll k.scopes).ExposeClosure [.int 7] m₃) (hrs : m₃.RevealShared m₄) (hsn : m₄.SnapOK sn) :
    Step L2e E log (.ret (.int 7) k act1s [] m) (some (.retOut (some (.mk 32 7)) sn))
        (.wait (recordEv [] (.retOut (some (.mk 32 7)) (Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet) ∧
      (L2e.enums 0)[1]? = none ∧ ¬ Step L2e E log (.ret (.int 7) k act1s [] m) none .wrong := by
  have hr : ToAbiRet L2e (L2e.comps act1s.unit) (L2e.enums act1s.unit) m act1s.fn.type.ret.ty (.int 7) m
      (some (.mk 32 7)) := .val (.enum rfl rfl (.int (n := 4) rfl))
  refine ⟨.retOut (fun _ _ _ _ _ h => by cases h) rfl hr hcl hrs hsn, rfl, fun h => ?_⟩
  have hnr : ¬ L2e.NoreturnFn act1s.fn := by unfold Linked.NoreturnFn; decide
  cases h with
  | retOutUB _ _ _ _ hno => exact hno ⟨_, _, _, ToAbiRet.withAddrs_none hr⟩
  | retNoreturnUB hn => exact hnr hn
  | retOutShareUB _ _ _ _ hno => exact hno ⟨_, _, _, _, ToAbiRet.withAddrs_none hr, hcl⟩
  | retOutMemShareUB _ hd => cases hd

/-- **An external call from unit 1 passes its enum 0 argument as 32 bits**
(`CallStep.external`, `take(get())` with unit 1's table): the event is
`extCall sym [.mk 32 7]`. -/
theorem extCall_enum_step (E : EnvSpec) {e e' : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {m m₂ m₃ : Mem}
    {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {kids : List RExpr} {p : Ptr}
    {fps : List Footprint} {b : BlockId} {blk : Block} {sym : String} {h : Nat} {t : FunType} {knr : Bool}
    (hargs : args.toList.map (·.ty.ty) = [.enum 0])
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: [.int 7], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK L2e E m act1.unit sym fty (args.toList.map (·.ty.ty)) [.int 7] h t knr)
    (hr : noAbiTy L2e.target fty.ret.ty = false)
    (hpre : (E.contract sym).pre (L2e.profile act1.unit).std (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt L2e.target (L2e.comps act1.unit) (L2e.enums act1.unit) [.enum 0] [.int 7]) m₃.sharedView)
    (hcl : m.ExposeClosure [.int 7] m₂) (hrs : m₂.RevealShared m₃)
    (hrm : retInMem L2e.target (L2e.comps act1.unit) (L2e.enums act1.unit) fty.ret.ty = false) :
    CallStep L2e E log e c k act1 stk m (some (.extCall sym [.mk 32 7] 0))
      (.wait (.pending sym [.mk 32 7] [] fty.ret e' c k act1 :: stk) (m₃.recordExt sym h ⟨act1.unit, fty, args.toList.map (·.ty.ty), [.int 7]⟩).pushView) :=
  .external hp hv hnc hn hb hal hk hx hr (by rw [hargs]; rintro ⟨_, h, c, rfl⟩; have := List.mem_of_mem_drop h; simp at this) (by rw [hargs]; exact hpre)
    (by rw [hargs]; exact .cons (.enum rfl rfl (.int (n := 4) rfl)) .nil) rfl hcl hrs hrm

/-- **The environment's `void take(enum u)` matches unit 1's declaration**
(`ExtCallOK`: its definition read in unit 1's table, the call
`take(get())` for an `enum u` operand compatible with it and its
argument agreeing),
before any call has fixed the definition. -/
theorem take_ext_call_ok (m : Mem) (hm : m.extCalls "take" = none) :
    ExtCallOK L2e EnvSpec.any m 1 "take" cbTy [.enum 0] [.int 7] 1 cbTy false := by
  refine ⟨⟨by decide, rfl, by decide, fun h' t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => ?_, ⟨Linked.compatTy_none (by decide +kernel),
    fun _ => ArgsOK.cons (Or.inl (Linked.compatTy_none (by decide +kernel))) ArgsOK.nil⟩⟩
  · have : L2e.funDecls ⟨none, "take"⟩ = [(1, takeDecl)] := rfl
    rw [this] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact Linked.compatTy_none (by decide +kernel)
  · rw [hm] at hd; cases hd

/-- **So `take(get())` from unit 1, once `get()` has returned 7 (an
operand value, not an enumerated object: `get_take_roundtrip`), makes the event
`extCall "take" [.mk 32 7]`** (`CallStep.external`, with the concrete
`ExtCallOK` above), and records the call. -/
theorem take_enum_step {e e' : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {m m₂ m₃ : Mem}
    {fn : Ast.Expr} {args : Array Ast.Expr} {ty : QualType} {kids : List RExpr} {p : Ptr}
    {fps : List Footprint} {b : BlockId} {blk : Block}
    (hargs : args.toList.map (·.ty.ty) = [.enum 0])
    (hp : Plug e (.op (.call fn args cbTy false) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: [.int 7], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none "take")
    (hm : m.extCalls "take" = none) (hcl : m.ExposeClosure [.int 7] m₂) (hrs : m₂.RevealShared m₃) :
    CallStep L2e EnvSpec.any log e c k act1 stk m (some (.extCall "take" [.mk 32 7] 0))
      (.wait (.pending "take" [.mk 32 7] [] cbTy.ret e' c k act1 :: stk) (m₃.recordExt "take" 1 ⟨act1.unit, cbTy, args.toList.map (·.ty.ty), [.int 7]⟩).pushView) :=
  extCall_enum_step log EnvSpec.any hargs hp hv hnc hn hb hal hk (by rw [hargs]; exact take_ext_call_ok m hm) rfl
    trivial hcl hrs rfl

/-- **`take(get())` passes on the bits `get` returned** (`void take(enum
u)`, `enum u get(void)`, unit 1's `enum u` of compatible type `unsigned
int`): any 32 bits returned are read as their value (`OfAbi.enum`, as
`Step.extRet` reads them, `extRet_enum_unit_table`) and that value is
passed as the same 32 bits (`ToAbi.enum`, as `CallStep.external` passes
it, `take_enum_step`), with no enumerated object in between. -/
theorem get_take_roundtrip (m : Mem) (x : BitVec 32) :
    OfAbi L2e.target (L2e.comps 1) (L2e.enums 1) m (.enum 0) (.mk 32 x) m (.int x.toNat) ∧
      ToAbi L2e.target (L2e.comps 1) (L2e.enums 1) m (.enum 0) (.int x.toNat) m (.mk 32 x) := by
  refine ⟨.enum rfl rfl (OfAbi.int (n := 4) (v := x) (by decide) rfl rfl), ?_⟩
  have h := ToAbi.int (T := L2e.target) (cs := L2e.comps 1) (es := L2e.enums 1) (m := m) (k := .uint)
    (v := (x.toNat : Int)) (n := 4) rfl
  have hx : BitVec.ofInt (8 * 4) (x.toNat : Int) = x := by simp
  rw [hx] at h
  exact .enum rfl rfl h

/-- **The environment's `enum u get(void)` matches unit 1's declaration**
(`ExtCallOK`), before any call has fixed its definition. -/
theorem get_ext_call_ok (m : Mem) (hm : m.extCalls "get" = none) :
    ExtCallOK L2e EnvSpec.any m 1 "get" getTy [] [] 1 getTy false := by
  refine ⟨⟨by decide, rfl, by decide, fun h' t' ht => by simp [EnvSpec.any, Contract.any] at ht, fun d hd => ?_⟩,
    fun d hd => ?_, ⟨Linked.compatTy_none (by decide +kernel), fun _ => ArgsOK.nil⟩⟩
  · have : L2e.funDecls ⟨none, "get"⟩ = [(1, getDecl)] := rfl
    rw [this] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    exact Linked.compatTy_none (by decide +kernel)
  · rw [hm] at hd; cases hd

/-- **The call of `get` inside `take(get())`**: from unit 1, with `take`'s
callee evaluated and `get`'s too, `CallStep.external` calls `get` with
no arguments (`extCall "get" []`) and leaves it pending in the hole of
`take`'s second operand, the state `take_get_trace` starts from. -/
theorem get_call_step {m m₂ m₃ : Mem} {fn fnG : Ast.Expr} {args : Array Ast.Expr} {ty tyG : QualType} {p pG : Ptr}
    {b : BlockId} {blk : Block}
    (hn : m.norm pG = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none "get")
    (hm : m.extCalls "get" = none) (hcl : m.ExposeClosure [] m₂) (hrs : m₂.RevealShared m₃) :
    CallStep L2e EnvSpec.any log
      (.op (.call fn args cbTy false) ty [.val (.ptr p) [], .op (.call fnG #[] getTy false) tyG [.val (.ptr pG) []]]) .discard .stop
      act1 [] m (some (.extCall "get" [] 0))
      (.wait [.pending "get" [] [] getTy.ret (.op (.call fn args cbTy false) ty [.val (.ptr p) [], .hole []]) .discard .stop act1]
        (m₃.recordExt "get" 1 ⟨act1.unit, getTy, (#[] : Array Ast.Expr).toList.map (·.ty.ty), []⟩).pushView) := by
  have hnc : NoConflict [[]] := by
    intro i j f g hij hf hg _
    rcases i with _ | i <;> rcases j with _ | j <;> simp at hf hg hij
  exact .external (fps := [[]]) (Plug.kid (i := 1) rfl .here) rfl hnc hn hb hal hk (get_ext_call_ok m hm) rfl
    (by rintro ⟨_, h, _⟩; simp at h) trivial .nil rfl hcl hrs rfl

/-- **The trace of `take(get())` from unit 1**: with `get()` pending
inside the call of `take` (its hole the second operand), `get`'s return
of the 32 bits 7 resumes unit 1 with the value 7 in that hole
(`Step.extRet`, `OfAbi.enum`), and from there the call of `take`, every
operand evaluated, makes the event `extCall "take" [.mk 32 7]`
(`CallStep.external`, `ToAbi.enum`): no enumerated object is read. -/
theorem take_get_trace {m m₂ m₃ : Mem} {fn : Ast.Expr} {args : Array Ast.Expr} {ty : QualType} {p : Ptr}
    {b : BlockId} {blk : Block}
    (hargs : args.toList.map (·.ty.ty) = [.enum 0])
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none "take")
    (hm : m.extCalls "take" = none) (hcl : m.popView.ExposeClosure [.int 7] m₂) (hrs : m₂.RevealShared m₃)
    (hbr : ¬ RetBreach log m) :
    Step L2e EnvSpec.any log
        (.wait [.pending "get" [] [] (eTy 0) (.op (.call fn args cbTy false) ty [.val (.ptr p) [], .hole []]) .discard .stop act1] m)
        (some (.extRet (some (.mk 32 7)) []))
        (.expr (.op (.call fn args cbTy false) ty [.val (.ptr p) [], .val (.int 7) []]) .discard .stop act1 [] m.popView) ∧
      CallStep L2e EnvSpec.any log (.op (.call fn args cbTy false) ty [.val (.ptr p) [], .val (.int 7) []]) .discard .stop
        act1 [] m.popView (some (.extCall "take" [.mk 32 7] 0))
        (.wait [.pending "take" [.mk 32 7] [] cbTy.ret (.hole []) .discard .stop act1] (m₃.recordExt "take" 1 ⟨act1.unit, cbTy, args.toList.map (·.ty.ty), [.int 7]⟩).pushView) := by
  refine ⟨.extRet trivial .nil (.val (.enum rfl rfl (OfAbi.int (n := 4) (v := 7) (by decide) rfl rfl)))
    (PlugRet.kid (i := 1) rfl .here) hbr, ?_⟩
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hf _ ⟨x, hx, _⟩
    rcases i with _ | _ | i <;> simp at hf <;> subst hf <;> simp at hx
  exact take_enum_step log (fps := [[], []]) hargs .here rfl hnc hn hb hal hk hm hcl hrs

/-- **A callback into unit 1's `cbc`, whose parameter has an enumerated
type no rule binds (`enum b : bool`, which has no chunk), is outside the ABI
relation's domain** (`DefCovered`; `cb`'s `enum u`, wider, is covered,
`SemTestsEnumParams.defCovered_enum`): its event is
`callInUncovered`, the environment's violation (with operations the
environment keeps), and a `callIn` event at `cbc` is impossible, of any
arguments (`CallInShape`): neither a violation nor a step. The target is
asked for in each memory it is judged in (`CallInMem`, issue #487). -/
theorem callIn_enum_param_uncovered (E : EnvSpec) (stk : List Frame) {m m₁ : Mem} {f : Nat} {ops}
    (hops : m.EnvOps (E.area log) ops m₁)
    (ht : ∀ m', CallInMem (E.area log) m ops m' → CallInTarget L2c m' f 1 cbcDecl cbcBody)
    (huniq : ∀ m', CallInMem (E.area log) m ops m' →
      ∀ u d body, CallInTarget L2c m' f u d body → u = 1 ∧ body = cbcBody) (args : List AbiVal) (lo top : Nat) :
    EnvViolation L2c E log stk m (.callInUncovered f ops) ∧
      ¬ EnvViolation L2c E log stk m (.callIn f args ops lo top) ∧
      ∀ s, ¬ Step L2c E log (.wait stk m) (some (.callIn f args ops lo top)) s := by
  have hnc : ∀ m', CallInMem (E.area log) m ops m' → ∀ u d body, CallInTarget L2c m' f u d body →
      DefCovered L2c.target (L2c.comps u) (L2c.enums u) d.type body = false := by
    intro m' hm' u d body h
    obtain ⟨rfl, rfl⟩ := huniq m' hm' u d body h
    simp only [DefCovered, Bool.and_eq_false_iff, List.all_eq_false]
    exact .inr ⟨_, List.mem_singleton_self _, by decide⟩
  have hns : ∀ m', CallInMem (E.area log) m ops m' → ¬ CallInShape L2c m' f args := by
    rintro m' hm' (hn | ⟨u, d, body, h, hc, -⟩)
    · exact hn ⟨_, _, _, ht m' hm'⟩
    · rw [hnc m' hm' u d body h] at hc; cases hc
  have hnv : ¬ EnvViolation L2c E log stk m (.callIn f args ops lo top) := by
    rintro (⟨h, -⟩ | ⟨m', h', h, -⟩)
    · exact hns m (.inl rfl) h
    · exact hns m' (.inr h') h
  refine ⟨.inr ⟨m₁, hops, 1, cbcDecl, cbcBody, ht m₁ (.inr hops), rfl⟩, hnv, fun s h => ?_⟩
  cases h with
  | callIn _ h hc hops' => rw [hnc _ (.inr hops') _ _ _ h] at hc; cases hc
  | callInVol _ h hc hops' => rw [hnc _ (.inr hops') _ _ _ h] at hc; cases hc
  | callInUB _ h hc hops' => rw [hnc _ (.inr hops') _ _ _ h] at hc; cases hc
  | envBad h => exact hnv h
  | asmBad h => cases h
  | envPlaceUB _ _ hr => obtain ⟨_, _, _, h, hc, -⟩ := hr; rw [hnc _ (.inl rfl) _ _ _ h] at hc; cases hc

/-! ### Parameters no rule binds (`EnumParams`) -/

/-- An enumerated type and its compatible integer type are compatible
(C17 6.7.2.2p4, `Linked.CompatTy` through `Linked.enumRel`'s
`enumInt`), either way round and under a pointer (`enum u *` and
`unsigned *`, 6.7.6.1p2); another integer type or `double` is not, nor
is another enumerated type with the same compatible type (`enum u *` and
`enum x *`), nor is an incomplete enumerated type compatible with its
placeholder compatible type (`enum p *` and `unsigned *`: `enumInt` asks
a complete entry). -/
theorem enum_compat_ty :
    L2e.CompatTy 1 1 (.enum 0) (.int .uint) ∧ L2e.CompatTy 1 1 (.int .uint) (.enum 0) ∧
      L2e.CompatTy 1 1 (.pointer (eTy 0)) (.pointer (.mk (.int .uint) {} none)) ∧
      ¬ L2e.CompatTy 1 1 (.enum 0) (.int .uchar) ∧ ¬ L2e.CompatTy 1 1 (.enum 0) (.float .double) ∧
      ¬ L2e.CompatTy 1 1 (.pointer (eTy 0)) (.pointer (eTy 3)) ∧
      ¬ L2e.CompatTy 1 1 (.pointer (eTy 4)) (.pointer (.mk (.int .uint) {} none)) := by
  refine ⟨Linked.compatTy_none (by decide), Linked.compatTy_none (by decide),
    Linked.compatTy_none (by decide), ?_, ?_, ?_, ?_⟩
  · rintro ⟨R, -, -, h⟩
    simp [tyCompatIn, Linked.enumRel, Linked.enumInt, enumKind] at h; exact absurd h (by decide)
  · rintro ⟨R, -, -, h⟩; simp [tyCompatIn] at h
  · rintro ⟨R, -, -, h⟩; simp [eTy, tyCompatIn, qtCompatIn, Linked.enumRel] at h
  · rintro ⟨R, -, -, h⟩
    simp [eTy, tyCompatIn, qtCompatIn, Linked.enumRel, Linked.enumInt, enumKind] at h; exact absurd h (by decide)

/-- Function types against `cb`'s `void (enum u)`: `void (unsigned)` is
compatible with it (`Linked.CompatTy`, so pointers to them are too,
6.7.6.1p2); `void (double)` is not. `void (enum u, enum u *)` and
`void (unsigned, unsigned *)` are compatible, and so are `void (enum u,
enum x *)` and `void (unsigned, enum x *)` (an enumerated type against
its compatible type in one position, the same enumerated type in
another). And `void (*)()`, without a prototype, is compatible with
`void (enum u)` (its compatible type `unsigned int` is unchanged by the
promotions, 6.7.6.3p15), but not with unit 0's `void (enum c)` (`unsigned
char`, which they change). -/
def uTy : FunType := .mk (.mk .void {} none) [.mk (.int .uint) {} none] false true
def dTy : FunType := .mk (.mk .void {} none) [.mk (.float .double) {} none] false true
def cb2Ty : FunType := .mk (.mk .void {} none) [eTy 0, .mk (.pointer (eTy 0)) {} none] false true
def u2Ty : FunType :=
  .mk (.mk .void {} none) [.mk (.int .uint) {} none, .mk (.pointer (.mk (.int .uint) {} none)) {} none] false true
def cb3Ty : FunType := .mk (.mk .void {} none) [eTy 0, .mk (.pointer (eTy 3)) {} none] false true
def u3Ty : FunType := .mk (.mk .void {} none) [.mk (.int .uint) {} none, .mk (.pointer (eTy 3)) {} none] false true
def npTy : FunType := .mk (.mk .void {} none) [] false false

theorem enum_fun_compat :
    L2e.CompatTy 1 1 (.function cbTy) (.function uTy) ∧
      ¬ L2e.CompatTy 1 1 (.function cbTy) (.function dTy) ∧
      L2e.CompatTy 1 1 (.function cb2Ty) (.function u2Ty) ∧
      L2e.CompatTy 1 1 (.function cbTy) (.function npTy) ∧
      ¬ L2e.CompatTy 0 0 (.function cbTy) (.function npTy) ∧
      L2e.CompatTy 1 1 (.function cb3Ty) (.function u3Ty) := by
  refine ⟨Linked.compatTy_none (by decide), ?_, Linked.compatTy_none (by decide),
    Linked.compatTy_none (by decide), ?_, Linked.compatTy_none (by decide)⟩
  · rintro ⟨R, -, -, h⟩
    simp [cbTy, dTy, eTy, tyCompatIn, funCompatIn, qtCompatIn, paramsCompatIn] at h
  · rintro ⟨R, -, -, h⟩
    simp [cbTy, npTy, eTy, tyCompatIn, funCompatIn, qtCompatIn] at h
    exact absurd h (by decide)

/-- A call from the units into a definition with a parameter of
enumerated type that could be valid (`IntEnumCall`: through a function
type with the compatible integer type as its parameter, C17 6.7.2.2p4)
is not undefined, whether
or not it is otherwise ready (`CallReady`): the guard of `Step.callUB`
fails (outside the domain). -/
theorem int_enum_param_not_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids}
    (hx : IntEnumCall L u₀ m args fty kids) :
    ¬ CallUBGuard L E log u₀ m args fty kids :=
  fun ⟨_, h⟩ => h hx

/-- `void (_Bool)`, the type of a call into `cbc` through its
parameter's compatible type. -/
def ucTy : FunType := .mk (.mk .void {} none) [.mk (.int .bool) {} none] false true

/-- **Across units: `((void (*)(_Bool))cbc)(1)` from unit 0 is not
undefined**: `cbc`'s `enum b`, entry 5, is read in its own unit's table
(unit 1, `_Bool`), not the caller's, which has no entry 5; so the
call's type and argument are compatible with `cbc`'s (C17 6.2.7p1,
6.7.2.2p4), `IntEnumCall` holds (`cbc`'s parameter, with no chunk, is one
no rule binds) and the guard of `Step.callUB` fails. -/
theorem cb_cross_unit_not_ub (E : EnvSpec) {m args kids p fps b blk}
    (hargs : args.toList.map (·.ty.ty) = [.int .bool])
    (hv : valsOf kids = some (.ptr p :: [.int 1], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hk : blk.kind = .function (some 1) "cbc") :
    IntEnumCall L2c 0 m args ucTy kids ∧ ¬ CallUBGuard L2c E log 0 m args ucTy kids := by
  have hx : IntEnumCall L2c 0 m args ucTy kids := by
    refine ⟨p, [.int 1], fps, b, .whole, blk, 1, "cbc", cbcDecl, cbcBody, hv, hnc, hn, hb, hal, ?_, hk, rfl,
      ⟨cbcBody.params[0], by simp [cbcBody], 5, rfl, rfl⟩, Linked.compatTy_none (by decide), ?_⟩
    · intro v hv'
      simp only [List.mem_singleton] at hv'
      subst hv'
      exact ⟨by simp, by simp [Passable, Val.Indet]⟩
    · rw [hargs]
      exact .cons (.inl (.inl (Linked.compatTy_none (by decide)))) .nil
  exact ⟨hx, int_enum_param_not_ub log L2c E hx⟩

/-- **`cb`'s `enum u` and `cbk`'s, wider than a byte, have a chunk**
(`BindParams` binds them at their compatible type's): neither `cb` nor
`cbk` has a parameter no rule binds (`EnumParams` fails), so no call
into either is in `IntEnumCall`, and `Step.callUB`'s guard does not
exempt them. -/
theorem cb_cbk_not_enumCall {u₀ m args fty kids} :
    ¬ EnumParams T enums cbBody ∧ ¬ EnumParams T enums cbkBody ∧
      ∀ p vs fps b s blk sym d body, valsOf kids = some (.ptr p :: vs, fps) → m.norm p = .blk b s .whole →
        m.blocks b = some blk → blk.kind = .function (some 1) sym → L2e.funDefIn 1 sym = some (d, body) →
        (body = cbBody ∨ body = cbkBody) → ¬ IntEnumCall L2e u₀ m args fty kids := by
  have hcb : ¬ EnumParams T enums cbBody := by
    rintro ⟨q, hq, e, he, hc⟩
    simp [cbBody] at hq; subst hq; exact absurd hc (by decide)
  have hcbk : ¬ EnumParams T enums cbkBody := by
    rintro ⟨q, hq, e, he, hc⟩
    simp [cbkBody] at hq; subst hq; exact absurd hc (by decide)
  refine ⟨hcb, hcbk, fun p vs fps b s blk sym d body hv hn hb hk hd hbody => ?_⟩
  rintro ⟨p', vs', fps', b', s', blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', he, -⟩
  rw [hv] at hv'; cases hv'
  rw [hn] at hn'; cases hn'
  rw [hb] at hb'; cases hb'
  rw [hk] at hk'; cases hk'
  rw [hd] at hd'; cases hd'
  rcases hbody with rfl | rfl
  · exact hcb he
  · exact hcbk he

/-- `void cba(_Atomic enum u x, _Atomic int y) { return; }`, the only
function of unit 1 of `L2a` (unit 0 as in `L2e`). -/
def cbaTy : FunType :=
  .mk (.mk .void {} none) [.mk (.atomic (.enum 0) 4 4) {} none, .mk (.atomic (.int .int) 4 4) {} none] false true

def cbaBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := .mk (.atomic (.enum 0) 4 4) {} none, align := 4, loc := default },
      .mk (.atomic (.enum 0) 4 4) {} none, false, none⟩,
      ⟨{ name := "y", type := .mk (.atomic (.int .int) 4 4) {} none, align := 4, loc := default },
        .mk (.atomic (.int .int) 4 4) {} none, false, none⟩],
    locals := #[], body := .ret none }

def cbaDecl : FunctionDecl := { fd "cba" .external .external (some cbaBody) with type := cbaTy }

def L2a : Linked :=
  { target := T,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ unitA with enums := #[eInfo .uchar #[("C", 200)]] }, { unitE with functions := #[cbaDecl] }] }

/-- **`cba(get(), 1)` from unit 1 is not undefined**: `cba`'s `_Atomic
enum u` parameter is one no rule binds (`EnumParams` asks the declared
type's non-atomic type, `CType.nonAtomic`), and the arguments, of types
`enum u` and `int`, agree with the parameters' non-atomic types (as
`CallReady` compares them), so `IntEnumCall` holds and the guard of
`Step.callUB` fails (outside the domain). A callback into `cba` has no
step to undefined behaviour either (`callIn_enum_param_no_ub`). -/
theorem cba_atomic_not_ub (E : EnvSpec) {m args kids p fps b blk}
    (hargs : args.toList.map (·.ty.ty) = [.enum 0, .int .int])
    (hv : valsOf kids = some (.ptr p :: [.int 1, .int 1], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hk : blk.kind = .function (some 1) "cba") :
    EnumParams L2a.target (L2a.enums 1) cbaBody ∧ IntEnumCall L2a 1 m args cbaTy kids ∧ ¬ CallUBGuard L2a E log 1 m args cbaTy kids := by
  have he : EnumParams L2a.target (L2a.enums 1) cbaBody := ⟨cbaBody.params[0], by simp [cbaBody], 0, rfl, rfl⟩
  have hx : IntEnumCall L2a 1 m args cbaTy kids := by
    refine ⟨p, [.int 1, .int 1], fps, b, .whole, blk, 1, "cba", cbaDecl, cbaBody, hv, hnc, hn, hb, hal, ?_, hk, rfl,
      he, Linked.compatTy_none (by decide), ?_⟩
    · intro v hv'
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hv'
      subst hv'
      exact ⟨by simp, by simp [Passable, Val.Indet]⟩
    · rw [hargs]
      exact .cons (.inl (.inl (Linked.compatTy_none (by decide))))
        (.cons (.inl (.inl (Linked.compatTy_none (by decide)))) .nil)
  exact ⟨he, hx, int_enum_param_not_ub log L2a E hx⟩

/-- `void cbka(x) _Atomic enum c x; {}`, old-style, of unit 1 of `L2b`:
`enum c` is entry 2 of `enums`, a packed enumeration of compatible type
`unsigned char`. Hand-built: its incoming type is the unpromoted
`_Atomic enum c` that the frontend gave before lean-c-frontend 1c6036c
(#143); the pinned frontend gives `_Atomic int` for this packed
enumeration (its compatible type promotes), so these fixtures test the
rule (`IntEnumCall`) on a shape the pinned frontend no longer emits. -/
def cbkaBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := .mk (.atomic (.enum 2) 1 1) {} none, align := 1, loc := default },
      .mk (.atomic (.enum 2) 1 1) {} none, false, none⟩],
    locals := #[], knr := true, body := .ret none }

def cbkaDecl : FunctionDecl :=
  { fd "cbka" .external .external (some cbkaBody) with type := .mk (.mk .void {} none) [] false false }

/-- `void cbkm(x, y) _Atomic enum c x; int y; {}`, old-style, of unit 1
of `L2b` too. -/
def cbkmBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := .mk (.atomic (.enum 2) 1 1) {} none, align := 1, loc := default },
      .mk (.atomic (.enum 2) 1 1) {} none, false, none⟩,
      ⟨{ name := "y", type := .mk (.int .int) {} none, align := 4, loc := default }, .mk (.int .int) {} none, false, none⟩],
    locals := #[], knr := true, body := .ret none }

def cbkmDecl : FunctionDecl :=
  { fd "cbkm" .external .external (some cbkmBody) with type := .mk (.mk .void {} none) [] false false }

def L2b : Linked :=
  { target := T,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ unitA with enums := #[eInfo .uchar #[("C", 200)]] }, { unitE with functions := #[cbkaDecl, cbkmDecl] }] }

/-- **`((void (*)())cbka)(1)` is not undefined** (C17 6.5.2.2p6: the
promoted `int` argument against the promoted type of `x`'s `unsigned
char`, which the frontend does not record): in an unprototyped call into
an old-style definition, the argument for an atomic parameter is not
compared with it (`IntEnumCall`), so the guard of `Step.callUB` fails
(outside the domain). The number of arguments is still checked
(`cbka_knr_atomic_arity_ub`). -/
theorem cbka_knr_atomic_not_ub (E : EnvSpec) {m args kids p fps b blk}
    (hargs : args.toList.map (·.ty.ty) = [.int .int]) (hv : valsOf kids = some (.ptr p :: [.int 1], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hk : blk.kind = .function (some 1) "cbka") :
    IntEnumCall L2b 1 m args npTy kids ∧ ¬ CallUBGuard L2b E log 1 m args npTy kids := by
  have hx : IntEnumCall L2b 1 m args npTy kids :=
    ⟨p, [.int 1], fps, b, .whole, blk, 1, "cbka", cbkaDecl, cbkaBody, hv, hnc, hn, hb, hal,
      fun v hv' => by
        simp only [List.mem_singleton] at hv'
        subst hv'
        exact ⟨by simp, by simp [Passable, Val.Indet]⟩,
      hk, rfl, ⟨cbkaBody.params[0], by simp [cbkaBody], 2, rfl, rfl⟩, Linked.compatTy_none (by decide),
      by rw [hargs]; exact ArgsOK.cons (Or.inl (Or.inr ⟨rfl, rfl⟩)) ArgsOK.nil⟩
  exact ⟨hx, int_enum_param_not_ub log L2b E hx⟩

/-- Through arrays and atomic types too: `enum u (*)[2]` and `unsigned
(*)[2]`, and `_Atomic enum u` and `_Atomic unsigned`, are compatible
(`Linked.CompatTy`). -/
theorem enum_compat_array_atomic :
    L2e.CompatTy 1 1 (.pointer (.mk (.array (eTy 0) (.fixed 2)) {} none))
        (.pointer (.mk (.array (.mk (.int .uint) {} none) (.fixed 2)) {} none)) ∧
      L2e.CompatTy 1 1 (.atomic (.enum 0) 4 4) (.atomic (.int .uint) 4 4) :=
  ⟨Linked.compatTy_none (by decide), Linked.compatTy_none (by decide)⟩

/-- But one through an incompatible function type
(`((void (*)(double))cb)(1.0)`, C17 6.5.2.2p9: `Linked.CompatTy` fails,
`enum_fun_compat`) is undefined: the guard holds. -/
theorem int_enum_incompat_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids p vs fps b blk u sym d body}
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk)
    (hkind : blk.kind = .function (some u) sym) (hd : L.funDefIn u sym = some (d, body))
    (hi : ¬ L.CompatTy u u₀ (.function d.type) (.function fty)) :
    CallUBGuard L E log u₀ m args fty kids := by
  refine ⟨.inr ?_, ?_⟩
  · rintro ⟨p', vs', fps', b', _, blk', hv', -, hn', hb', -, -, h⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rcases h with ⟨_, _, _, _, hk', -⟩ | ⟨u', sym', d', body', hk', hd', hc', -⟩
    · rw [hkind] at hk'; cases hk'
    · rw [hkind] at hk'; cases hk'
      rw [hd] at hd'; cases hd'
      exact hi hc'
  · rintro ⟨p', vs', fps', b', _, blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', -, h, -⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkind] at hk'; cases hk'
    rw [hd] at hd'; cases hd'
    exact hi h

/-- Arguments for no parameters only. -/
theorem argsOK_nil {T compat exc variadic as ps} (h : ArgsOK T compat exc variadic as ps []) : ps = [] := by
  cases h <;> rfl

/-- And so is one with too few arguments, even through a type without a
prototype (`((void (*)())cb)()`, C17 6.5.2.2p6: `ArgsOK` counts them):
the guard holds. -/
theorem int_enum_arity_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids p fps b blk u sym d body}
    (hv : valsOf kids = some (.ptr p :: [], fps)) (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk)
    (hkind : blk.kind = .function (some u) sym) (hd : L.funDefIn u sym = some (d, body))
    (hps : body.params.toList ≠ []) :
    CallUBGuard L E log u₀ m args fty kids := by
  refine ⟨.inr ?_, ?_⟩
  · rintro ⟨p', vs', fps', b', _, blk', hv', -, hn', hb', -, -, h⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rcases h with ⟨_, _, _, _, hk', -⟩ | ⟨u', sym', d', body', hk', hd', -, ha⟩
    · rw [hkind] at hk'; cases hk'
    · rw [hkind] at hk'; cases hk'
      rw [hd] at hd'; cases hd'
      exact hps (List.map_eq_nil_iff.mp (argsOK_nil ha))
  · rintro ⟨p', vs', fps', b', _, blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', -, -, ha⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hkind] at hk'; cases hk'
    rw [hd] at hd'; cases hd'
    exact hps (List.map_eq_nil_iff.mp (argsOK_nil ha))

/-- **`((void (*)())cbka)()` is undefined**: the atomic parameter's
argument is not compared, but the number of arguments is (C17
6.5.2.2p6). -/
theorem cbka_knr_atomic_arity_ub (E : EnvSpec) {m args kids p fps b blk}
    (hv : valsOf kids = some (.ptr p :: [], fps)) (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk)
    (hk : blk.kind = .function (some 1) "cbka") :
    CallUBGuard L2b E log 1 m args npTy kids :=
  int_enum_arity_ub log L2b E hv hn hb hk rfl (by simp [cbkaBody])

/-- **`((void (*)())cbkm)(1, 1.0)` is undefined** (C17 6.5.2.2p6): the
argument for the atomic parameter `x` is not compared, but the one for
`int y`, a promoted `double`, is, and is incompatible with it: the guard
holds. -/
theorem cbkm_knr_mixed_ub (E : EnvSpec) {m args kids p fps b blk z}
    (hargs : args.toList.map (·.ty.ty) = [.int .int, .float .double])
    (hv : valsOf kids = some (.ptr p :: [.int 1, .f64 z], fps)) (hn : m.norm p = .blk b 0 .whole)
    (hb : m.blocks b = some blk) (hk : blk.kind = .function (some 1) "cbkm") :
    CallUBGuard L2b E log 1 m args npTy kids := by
  have hc : ¬ L2b.CompatTy 1 1 (.float .double) (.int .int) := by
    rintro ⟨R, -, -, h⟩; simp [tyCompatIn] at h
  have hx : ∀ v, ¬ ArgExc T (.float .double) (.int .int) v := by
    rintro v (⟨_, _, _, (⟨h, -⟩ | ⟨h, -⟩), -⟩ | ⟨h, -⟩) <;> cases h
  refine ⟨.inr ?_, ?_⟩
  · rintro ⟨p', vs', fps', b', _, blk', hv', -, hn', hb', -, -, h⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rcases h with ⟨_, _, _, _, hk', -⟩ | ⟨u', sym', d', body', hk', hd', -, ha⟩
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'; cases hk'
      cases hd'
      rw [hargs, show cbkmBody.params.toList.map (·.incoming.ty.nonAtomic) = [.enum 2, .int .int] from rfl] at ha
      cases ha with
      | cons _ ha => cases ha with
        | cons h _ => rcases h with h | ⟨-, h⟩
                      · exact hc h
                      · exact hx _ h
  · rintro ⟨p', vs', fps', b', _, blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', -, -, ha⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hk] at hk'; cases hk'
    cases hd'
    rw [hargs, show cbkmBody.params.toList.map (·.incoming.ty) =
      [.atomic (.enum 2) 1 1, .int .int] from rfl] at ha
    cases ha with
    | cons _ ha => cases ha with
      | cons h _ => rcases h with (h | ⟨-, h⟩) | ⟨-, h⟩
                    · exact hc h
                    · cases h
                    · exact hx _ h

/-- **`((void (*)())cbkx)(1, 1)` is not undefined, `((void (*)())cbkx)(1, -1)` is**
(C17 6.5.2.2p6: `cbkx`'s `x`, declared `enum b`, a parameter no rule
binds, has the promoted type `int`; `y` has `unsigned int`, and an `int`
argument for it is allowed when its value is representable in both
types): with `1` the call could be valid (`IntEnumCall`, by `ArgExc`),
so the guard fails; with `-1` it holds. -/
theorem cbk_noproto_signed (E : EnvSpec) {m args kids p fps b blk}
    (hargs : args.toList.map (·.ty.ty) = [.int .int, .int .int]) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hk : blk.kind = .function (some 1) "cbkx") :
    (valsOf kids = some (.ptr p :: [.int 1, .int 1], fps) → ¬ CallUBGuard L2c E log 1 m args npTy kids) ∧
      (valsOf kids = some (.ptr p :: [.int 1, .int (-1)], fps) → CallUBGuard L2c E log 1 m args npTy kids) := by
  have hp : cbkxBody.params.toList.map (·.incoming.ty) = [.int .int, .int .uint] := rfl
  have hc : ¬ L2c.CompatTy 1 1 (.int .int) (.int .uint) := by
    rintro ⟨R, -, -, h⟩; simp [tyCompatIn] at h; exact absurd h (by decide)
  have hx : ¬ ArgExc T (.int .int) (.int .uint) (.int (-1)) := by
    rintro (⟨k, k', x, (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩), hcu, hv, hr, hr'⟩ | ⟨h, -⟩)
    · cases h₁; cases h₂; cases hv; exact absurd hr' (by decide)
    · cases h₁; cases h₂; cases hcu
    · cases h
  refine ⟨fun hv => ?_, fun hv => ⟨.inr ?_, ?_⟩⟩
  · refine int_enum_param_not_ub log L2c E ⟨p, [.int 1, .int 1], fps, b, .whole, blk, 1, "cbkx", cbkxDecl, cbkxBody, hv,
      hnc, hn, hb, hal, ?_, hk, rfl, ⟨cbkxBody.params[0], by simp [cbkxBody], 5, rfl, rfl⟩,
      Linked.compatTy_none (by decide), ?_⟩
    · intro v hv'
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hv'
      subst hv'
      exact ⟨by simp, by simp [Passable, Val.Indet]⟩
    · rw [hargs, hp]
      exact .cons (.inl (.inl (Linked.compatTy_none (by decide))))
        (.cons (.inr ⟨rfl, .inl ⟨.int, .uint, 1, .inl ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide⟩⟩) .nil)
  · rintro ⟨p', vs', fps', b', _, blk', hv', -, hn', hb', -, -, h⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rcases h with ⟨_, _, _, _, hk', -⟩ | ⟨u', sym', d', body', hk', hd', -, ha⟩
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'; cases hk'
      cases hd'
      rw [hargs, show cbkxBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .int, .int .uint] from rfl] at ha
      cases ha with
      | cons _ ha => cases ha with
        | cons h _ => rcases h with h | ⟨-, h⟩
                      · exact hc h
                      · exact hx h
  · rintro ⟨p', vs', fps', b', _, blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', -, -, ha⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hk] at hk'; cases hk'
    cases hd'
    rw [hargs, hp] at ha
    cases ha with
    | cons _ ha => cases ha with
      | cons h _ => rcases h with (h | ⟨-, h⟩) | ⟨-, h⟩
                    · exact hc h
                    · cases h
                    · exact hx h

/-- **`((void (*)())cbkx)(1.0, 1u)` is undefined** (C17 6.5.2.2p6):
the function type is compatible with the old-style `cbkx`'s and the
number of arguments agrees, but the promoted `double` argument is
compatible neither with `x`'s promoted type `int` nor with `enum b`, and
no exception admits it. `x`, of `enum b : bool`, is a parameter no
rule binds, so `EnumParams` holds and only the argument check keeps the
call out of `IntEnumCall`: the guard holds. -/
theorem cbkx_noproto_double_ub (E : EnvSpec) {m args kids p fps b blk x}
    (hargs : args.toList.map (·.ty.ty) = [.float .double, .int .uint])
    (hv : valsOf kids = some (.ptr p :: [.f64 x, .int 1], fps)) (hn : m.norm p = .blk b 0 .whole)
    (hb : m.blocks b = some blk) (hk : blk.kind = .function (some 1) "cbkx") :
    CallUBGuard L2c E log 1 m args npTy kids := by
  have hp : cbkxBody.params.toList.map (·.incoming.ty) = [.int .int, .int .uint] := rfl
  have hc : ¬ L2c.CompatTy 1 1 (.float .double) (.int .int) := by
    rintro ⟨R, -, -, h⟩; simp [tyCompatIn] at h
  have hx : ∀ v, ¬ ArgExc T (.float .double) (.int .int) v := by
    rintro v (⟨k, k', x, (⟨h₁, -⟩ | ⟨h₁, -⟩), -⟩ | ⟨h, -⟩)
    · cases h₁
    · cases h₁
    · cases h
  refine ⟨.inr ?_, ?_⟩
  · rintro ⟨p', vs', fps', b', _, blk', hv', -, hn', hb', -, -, h⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rcases h with ⟨_, _, _, _, hk', -⟩ | ⟨u', sym', d', body', hk', hd', -, ha⟩
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'; cases hk'
      cases hd'
      rw [hargs, show cbkxBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .int, .int .uint] from rfl] at ha
      cases ha with
      | cons h _ => rcases h with h | ⟨-, h⟩
                    · exact hc h
                    · exact hx _ h
  · rintro ⟨p', vs', fps', b', _, blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', -, -, ha⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hk] at hk'; cases hk'
    cases hd'
    rw [hargs, hp] at ha
    cases ha with
    | cons h _ => rcases h with (h | ⟨-, h⟩) | ⟨-, h⟩
                  · exact hc h
                  · cases h
                  · exact hx _ h

/-- **`((void (*)())cb)(1.0)` is undefined** (C17 6.5.2.2p6): the
function type is compatible with `cb`'s and the number of arguments
agrees, but the promoted `double` argument is compatible neither with
`cb`'s `enum u` nor with its compatible type `unsigned int`: the guard
holds. -/
theorem cb_noproto_double_ub (E : EnvSpec) {m args kids p fps b blk x}
    (hargs : args.toList.map (·.ty.ty) = [.float .double])
    (hv : valsOf kids = some (.ptr p :: [.f64 x], fps)) (hn : m.norm p = .blk b 0 .whole) (hb : m.blocks b = some blk)
    (hk : blk.kind = .function (some 1) "cb") :
    CallUBGuard L2e E log 1 m args npTy kids := by
  have hc : ¬ L2e.CompatTy 1 1 (.float .double) (.enum 0) := by
    rintro ⟨R, -, -, h⟩; simp [tyCompatIn] at h
  have hp : cbBody.params.toList.map (·.incoming.ty) = [.enum 0] := rfl
  refine ⟨.inr ?_, ?_⟩
  · rintro ⟨p', vs', fps', b', _, blk', hv', -, hn', hb', -, -, h⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rcases h with ⟨_, _, _, _, hk', -⟩ | ⟨u', sym', d', body', hk', hd', -, ha⟩
    · rw [hk] at hk'; cases hk'
    · rw [hk] at hk'; cases hk'
      cases hd'
      rw [hargs, show cbBody.params.toList.map (·.incoming.ty.nonAtomic) = [.enum 0] from rfl] at ha
      cases ha with
      | cons h _ => rcases h with h | ⟨h, -⟩
                    · exact hc h
                    · cases h
  · rintro ⟨p', vs', fps', b', _, blk', u', sym', d', body', hv', -, hn', hb', -, -, hk', hd', -, -, ha⟩
    rw [hv] at hv'; cases hv'
    rw [hn] at hn'; cases hn'
    rw [hb] at hb'; cases hb'
    rw [hk] at hk'; cases hk'
    cases hd'
    rw [hargs, hp] at ha
    cases ha with
    | cons h _ => rcases h with (h | ⟨h, -⟩) | ⟨h, -⟩
                  · exact hc h
                  · cases h
                  · cases h

/-- And a call passing the missing value of a call (`cb(missing())`,
C17 6.9.1p12), an indeterminate value or a dangling pointer, is undefined
before any binding: the guard holds, into a definition with an
enumerated parameter too. -/
theorem int_enum_param_missing_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids p vs fps}
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hvoid : .void ∈ vs) :
    CallUBGuard L E log u₀ m args fty kids := by
  refine ⟨.inr ?_, ?_⟩
  · rintro ⟨p', vs', fps', -, _, -, hv', -, -, -, -, hpass, -⟩
    rw [hv] at hv'; cases hv'
    exact (hpass _ hvoid).1 rfl
  · rintro ⟨p', vs', fps', -, _, -, -, -, -, -, hv', -, -, -, -, hpass, -⟩
    rw [hv] at hv'; cases hv'
    exact (hpass _ hvoid).1 rfl

/-- So is one passing an argument that is not passable (C17 6.9.1p12 does
not cover these; the explicit restriction of *Restrictions*): an
indeterminate value or a pointer to a dead object, checked by
`Passable` alone. -/
theorem int_enum_param_unpassable_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids p vs fps v}
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hin : v ∈ vs) (hnp : ¬ Passable m v) :
    CallUBGuard L E log u₀ m args fty kids := by
  refine ⟨.inr ?_, ?_⟩
  · rintro ⟨p', vs', fps', -, _, -, hv', -, -, -, -, hpass, -⟩
    rw [hv] at hv'; cases hv'
    exact hnp (hpass _ hin).2
  · rintro ⟨p', vs', fps', -, _, -, -, -, -, -, hv', -, -, -, -, hpass, -⟩
    rw [hv] at hv'; cases hv'
    exact hnp (hpass _ hin).2

/-- The two such arguments: an indeterminate value, and a pointer that
is not live. -/
theorem unpassable_args (m : Mem) (q : Ptr) (hq : ¬ m.LivePtr (m.norm q)) :
    ¬ Passable m .undef ∧ ¬ Passable m (.ptr q) :=
  ⟨fun h => h trivial, hq⟩

/-- A callback into a definition with a parameter of enumerated type that
no rule binds has no step to undefined behaviour: the definition is not
covered (`DefCovered`, which `Step.callInUB` needs), so it is outside the
domain, and its call in is `callInUncovered`. -/
theorem callIn_enum_param_no_ub (L : Linked) (E : EnvSpec) {stk m f args ops lo top}
    (hv : ∀ m', CallInMem (E.area log) m ops m' → ∀ u d body, CallInTarget L m' f u d body →
      EnumParams L.target (L.enums u) body) :
    ¬ Step L E log (.wait stk m) (some (.callIn f args ops lo top)) .wrong := by
  intro h
  have key : ∀ m', CallInMem (E.area log) m ops m' → ∀ u d body, CallInTarget L m' f u d body →
      DefCovered L.target (L.comps u) (L.enums u) d.type body = true → False := by
    intro m' hm' u d body ht hc
    obtain ⟨q, hq, e, he, hch⟩ := hv m' hm' _ _ _ ht
    simp only [DefCovered, Bool.and_eq_true, List.all_eq_true] at hc
    have := hc.2 q hq
    simp [isEnum, he, hch] at this
  cases h with
  | callInUB _ ht hc hops _ _ => exact key _ (.inr hops) _ _ _ ht hc
  | envPlaceUB _ _ hr => obtain ⟨_, _, _, ht, hc, -⟩ := hr; exact key _ (.inl rfl) _ _ _ ht hc

end VerifiedCC.C.SemTestsEnumAbi
