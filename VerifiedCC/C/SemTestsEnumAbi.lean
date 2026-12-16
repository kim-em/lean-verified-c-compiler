/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests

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
* `enum_toBool`: the conversions of an enumerated result (to `_Bool`
  only);
* passing (`ToAbi.enum`): `toAbi_enum_compatible` (an enumerated value
  is passed as its compatible type's bits; an indeterminate one has no
  ABI value), `toAbiRet_missing_enum` (`ToAbiRet.missingEnum`: the
  missing value of an `enum` function is any bits of the compatible
  type's width, and no other width);
* the unit's own table at the steps: `extRet_enum_unit_table`,
  `retOut_enum_step`, `extCall_enum_step`, `callIn_enum_unit_table` (unit 1's enum 0 is 32 bits
  wide, unit 0's 8: `Step.extRet`, `Step.retOut` and
  `CallStep.external` use the table of the activation's unit, and a
  callback's violation the callee's);
* the parameters no rule binds (`EnumParams`): `int_enum_param_not_ub`
  (a call from the units into a definition with an `enum` parameter is
  not undefined, `IntEnumParam` in `CallUBGuard`),
  `int_enum_param_missing_ub` (unless it passes the missing value of a
  call, `BadArg`),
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

/-- An enumerated result converts to `_Bool` (`Conv.toBool`, C17
6.3.1.2: `_Bool f(void) { return get(); }`); its conversion to an integer
type has no rule (`Conv.int` asks an integer source type). -/
theorem enum_toBool (m m' : Mem) (v : Val) :
    Conv T m .toBool (.enum 0) (.int .bool) (.int 7) m (.int 1) ∧
      ¬ Conv T m .assign (.enum 0) (.int .int) (.int 7) m' v :=
  ⟨.toBool (t := true) rfl, fun h => by cases h <;> simp_all⟩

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

/-! ### The unit's own table, at the steps

Unit 0's enum 0 is a packed `unsigned char` enumeration, unit 1's is
`enum u` (`unsigned int`): the steps of unit 1 read and pass its enum 0
at 32 bits, not 8. -/

/-- Two units whose enum 0 differ in width. -/
def L2e : Linked :=
  { target := T, units := [{ unitA with enums := #[eInfo .uchar #[("C", 200)]] }, unitE] }

/-- An activation of unit 1, of a function returning its enum 0. -/
def act1 : Act :=
  { actA with unit := 1, fn := { actA.fn with type := .mk (eTy 0) [] false true } }

def getFrame1 : Frame := .pending "get" [] [] (eTy 0) (.hole []) .discard .stop act1

/-- **A return to unit 1 from `enum u get(void)` is read with unit 1's
table** (`Step.extRet`): 32 bits are its value; 8 bits, the width of
unit 0's enum 0, are the environment's violation. -/
theorem extRet_enum_unit_table (m : Mem) :
    Step L2e EnvSpec.any log (.wait [getFrame1] m) (some (.extRet (some (.mk 32 7)) []))
        (.expr (.val (.int 7) (Footprint.settleCall [])) .discard .stop act1 [] m) ∧
      EnvViolation L2e EnvSpec.any log [getFrame1] m (.extRet (some (.mk 8 7)) []) := by
  refine ⟨.extRet trivial .nil (.val (.enum rfl (OfAbi.int (n := 4) (v := 7) (by decide) rfl rfl))) .here,
    .inr ⟨m, .nil, .inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl, ?_⟩)⟩⟩
  rintro ⟨m₂, v, h⟩
  cases h with
  | val h =>
    cases h with
    | enum he h =>
      cases he
      generalize hav : AbiVal.mk 8 7 = av at h
      cases h with
      | int _ _ hn => cases hn; cases hav

/-- **A function of unit 1 returning its enum 0 to the environment returns
32 bits** (`Step.retOut`, with unit 1's table); with unit 0's table the
value would be 8 bits wide. -/
theorem retOut_enum_step (E : EnvSpec) {k : Cont} {m m₃ : Mem}
    (hcl : (m.freeAll k.scopes).ExposeClosure [.int 7] m₃) :
    Step L2e E log (.ret (.int 7) k act1 [] m) (some (.retOut (some (.mk 32 7))))
        (.wait (recordEv [] (.retOut (some (.mk 32 7)))) m₃) ∧
      ToAbi L2e.target (L2e.comps 0) (L2e.enums 0) m (.enum 0) (.int 7) m (.mk 8 7) :=
  ⟨.retOut (fun _ _ _ _ _ h => by cases h) (.val (.enum rfl (.int (n := 4) rfl))) hcl,
    .enum rfl (.int (n := 1) rfl)⟩

/-- **An external call from unit 1 passes its enum 0 argument as 32 bits**
(`CallStep.external`, `take(get())` with unit 1's table): the event is
`extCall sym [.mk 32 7]`. -/
theorem extCall_enum_step (E : EnvSpec) {e e' : RExpr} {c : ExprCont} {k : Cont} {stk : List Frame} {m m₂ : Mem}
    {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {ty : QualType} {kids : List RExpr} {p : Ptr}
    {fps : List Footprint} {b : BlockId} {blk : Block} {sym : String} {t : FunType} {knr : Bool}
    (hargs : args.toList.map (·.ty.ty) = [.enum 0])
    (hp : Plug e (.op (.call fn args fty) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some (.ptr p :: [.int 7], fps)) (hnc : NoConflict fps)
    (hn : m.norm p = .blk b 0) (hb : m.blocks b = some blk) (hal : blk.alive) (hk : blk.kind = .function none sym)
    (hx : ExtCallOK L2e E m act1.unit sym fty (args.toList.map (·.ty.ty)) [.int 7] t knr)
    (hr : noAbiTy L2e.target fty.ret.ty = false)
    (hpre : (E.contract sym).pre log [.int 7] m.envView) (hcl : m.ExposeClosure [.int 7] m₂) :
    CallStep L2e E log e c k act1 stk m (some (.extCall sym [.mk 32 7]))
      (.wait (.pending sym [.mk 32 7] [] fty.ret e' c k act1 :: stk) (m₂.bindExt sym t knr)) :=
  .external hp hv hnc hn hb hal hk hx hr (by rw [hargs]; rintro ⟨_, h, c, rfl⟩; have := List.mem_of_mem_drop h; simp at this) hpre
    (by rw [hargs]; exact .cons (.enum rfl (.int (n := 4) rfl)) .nil) rfl hcl

/-- **A callback into unit 1 reads its `enum u` argument with unit 1's
table** (`EnvViolation`, `ArgsReadable`): 8 bits, the width of unit 0's
enum 0, are the environment's violation, and 32 bits are readable. -/
theorem callIn_enum_unit_table (E : EnvSpec) (stk : List Frame) {m m₁ : Mem} {f : Nat} {ops}
    {d : FunctionDecl} {body : FunctionBody} (hops : m.EnvOps E.imageArea ops m₁)
    (ht : CallInTarget L2e m f 1 d body) (hp : body.params.toList.map (·.incoming.ty) = [.enum 0]) :
    EnvViolation L2e E log stk m (.callIn f [.mk 8 5] ops) ∧
      ArgsReadable L2e.target (L2e.comps 1) (L2e.enums 1) m₁ [.enum 0] [.mk 32 5] := by
  refine ⟨.inr ⟨m₁, hops, .inr (.inr ⟨1, d, body, ht, ?_⟩)⟩, ?_⟩
  · rw [hp]
    simp only [ArgsReadable, show noAbiTy L2e.target (.enum 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      and_true, not_exists]
    intro m₂ v h
    cases h with
    | enum he h =>
      cases he
      generalize hav : AbiVal.mk 8 5 = av at h
      cases h with
      | int _ _ hn => cases hn; cases hav
  · simp only [ArgsReadable, show noAbiTy L2e.target (.enum 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      and_true]
    exact ⟨_, _, .enum rfl (OfAbi.int (n := 4) (by decide) rfl rfl)⟩

/-! ### Parameters no rule binds (`EnumParams`) -/

/-- A call from the units into a definition with a parameter of
enumerated type (`IntEnumParam`), passing no argument undefined to pass
(`BadArg`), is not undefined, whether or not it is
otherwise ready (`CallReady`: through a function type with the
compatible integer type as its parameter, `Linked.CompatTy` sees no
compatibility, C17 6.7.2.2p4): the guard of `Step.callUB` fails (outside
the domain). -/
theorem int_enum_param_not_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids}
    (hx : IntEnumParam L m kids) (hb : ¬ BadArg m kids) :
    ¬ CallUBGuard L E log u₀ m args fty kids :=
  fun ⟨_, h⟩ => h.elim (· hx) hb

/-- But a call passing the missing value of a call (`cb(missing())`,
C17 6.9.1p12), an indeterminate value or a dangling pointer, is undefined
before any binding (`BadArg`): the guard holds, into a definition with an
enumerated parameter too. -/
theorem int_enum_param_missing_ub (L : Linked) (E : EnvSpec) {u₀ m args fty kids p vs fps}
    (hv : valsOf kids = some (.ptr p :: vs, fps)) (hvoid : .void ∈ vs) :
    CallUBGuard L E log u₀ m args fty kids := by
  refine ⟨.inr ?_, .inr ⟨p, vs, fps, hv, .void, hvoid, .inl rfl⟩⟩
  rintro ⟨p', vs', fps', -, -, hv', -, -, -, -, hpass, -⟩
  rw [hv] at hv'; cases hv'
  exact (hpass _ hvoid).1 rfl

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
