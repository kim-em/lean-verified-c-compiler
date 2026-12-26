/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Activation
import VerifiedCC.Proof.Lower.MemExt
import VerifiedCC.Proof.Lower.MemCtx

/-!
# The match relation, call stacks

The C semantics' call stack holds, for each suspended caller, its
activation, its full expression with a `hole` for the callee's value,
what is done with that expression's value (`ExprCont`), and its
statement continuation; `Lc`'s holds the caller's activation, the
destination of the call's result, and its continuation. `FrameR`
relates them:

* the activations are related (`ActR`);
* the `Lc` continuation runs the code still to run for the suspended
  expression, its use and the C statement continuation, with the
  result going to `dst`: this is the expression match's (`EMatch.susp`,
  which describes the continuation too), a parameter
  here, so that the frames, the overall relation (`Rel.lean`) and the
  environment's step lemmas do not depend on how expressions in
  mid-evaluation are matched (`MatchExpr.lean`, `MatchFull.lean`);
* a pending external call has the same function, arguments and history
  in both; on the ordinary path (`FrameRAt.pending`), C's result type
  lowers to `Lc`'s (`RetTyRAt fl`), with the ABI values read the same
  way (`ofAbi_lc`, `ofAbi_c`); for a call returned in memory
  (`FrameRAt.pendingMem`), C reads the result from the object the call
  passed, while `Lc` reads INTEGER64 bits and discards them.

The stack relation `StkR` is pointwise. On related stacks a response C's
contracts allow `Lc`'s allow too (`StkRAt.contractOK`; `Lc` checks only
the top-level caller's contract, where no call is pending). Related
stacks record events alike
(`StkRAt.recordEv`), and have a pending call, or an internal caller, on
top together (`StkRAt.pending`, `StkRAt.notPending`, `StkRAt.notInternal`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### Types at the ABI boundary -/

/-- The C type `c` of a value crossing the ABI boundary lowers to the IR
type `t` at the flag `fl` of the floats slice (`styOf?`: at `true`, a
floating type with a format lowers to its floating IR type), and is not
excluded from the ABI boundary (`C.noAbiTy`: `long double`, which
`styOf?` lowers by its storage format on a target where it has the
format of a `double`, has no ABI format, `C.abiFmt`). `Lc` reads it from
the ABI at `abiOf c t`, marked when it is a pointer to a function, as C
reads one differently (`C.OfAbi.funPtr`). -/
def AbiTyRAt (es : Array EnumInfo) (fl : Bool) (T : Target) (c : CType) (t : Sty) : Prop :=
  styOf? es T c fl = some t ∧ C.noAbiTy T c = false

/-- The ABI type `Lc` reads a value of C type `c`, lowered to `t`, at:
marked when `c` is a pointer to a function (`isFnPtr`, `Sig.fnParams`,
`Sig.fnRet`). -/
def abiOf (c : CType) (t : Sty) : AbiTy := ⟨t, isFnPtr c⟩

@[simp] theorem abiOf_ty (c : CType) (t : Sty) : (abiOf c t).ty = t := rfl

@[simp] theorem map_abiOf_ty (o : Option Sty) (c : CType) : (o.map (abiOf c)).map (·.ty) = o := by
  cases o <;> rfl

/-- The marks of a function type (`Sig.fnParams`) are its parameters'. -/
theorem sigOf?_fnParams {es : Array EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s : Sig} (h : sigOf? es T f fl = some s) :
    s.fnParams = fnMarks f.params := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h; rfl

/-- The result of a function type is read from the ABI as C reads it
(`Sig.abiRet`, `abiOf`). -/
theorem sigOf?_abiRet {es : Array EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s : Sig} (h : sigOf? es T f fl = some s) :
    s.abiRet = s.ret.map (abiOf f.ret.ty) := by
  unfold sigOf? at h
  cases hm : f.params.mapM (fun q => sigStyOf? es T q.ty fl) with
  | none => rw [hm] at h; cases h
  | some ps =>
    rw [hm] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h; rfl
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, -, rfl⟩ := h; rfl

/-- `abiOf`, pairwise. -/
def abiOfs (cs : List CType) (ts : List Sty) : List AbiTy := List.zipWith abiOf cs ts

/-- `AbiTyRAt` without the floats slice. -/
abbrev AbiTyR (es : Array EnumInfo) := AbiTyRAt es false

/-- A type the lowering gives a scalar type without the floats slice is
not excluded from the ABI boundary. -/
theorem noAbiTy_of_styOf {es : Array EnumInfo} {T : Target} {c : CType} {t : Sty} (h : styOf? es T c = some t) : C.noAbiTy T c = false := by
  cases c <;> first | rfl | simp [styOf?] at h

/-- A slice type, at either flag `vol`, crosses the ABI boundary at its
lowered type. -/
theorem abiTyR_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Frontend.Slice.Ty}
    (h : Frontend.Slice.QualType.sliceAt? es vo q = some τ) : AbiTyR es Target.x86_64_linux q.ty (sty τ) :=
  ⟨styOf?_sliceAt h, noAbiTy_of_styOf (styOf?_sliceAt h)⟩

/-- On x86-64, at either flag, nor is one the lowering gives a scalar
type: its `long double` has no format (`C.fltFmt`), so no IR type. -/
theorem noAbiTy_of_styOfAt {es : Array EnumInfo} {c : CType} {t : Sty} {fl : Bool} (h : styOf? es Target.x86_64_linux c fl = some t) :
    C.noAbiTy Target.x86_64_linux c = false := by
  cases fl with
  | false => exact noAbiTy_of_styOf h
  | true =>
    cases c with
    | float k =>
      cases k
      · rfl
      · rfl
      · obtain ⟨a, ha, -⟩ := by simpa [styOf?] using h
        rw [show C.fltFmt Target.x86_64_linux .longDouble = none from rfl] at ha; cases ha
    | _ => first | rfl | simp [styOf?] at h

/-- A call's result type in C lowers to its result type in `Lc`, at the
flag `fl`. -/
def RetTyRAt (es : Array EnumInfo) (fl : Bool) (T : Target) (rt : QualType) (rt' : Option Sty) : Prop :=
  (rt.ty = .void ∧ rt' = none) ∨ ∃ t, rt' = some t ∧ AbiTyRAt es fl T rt.ty t

/-- `RetTyRAt` without the floats slice. -/
abbrev RetTyR (es : Array EnumInfo) := RetTyRAt es false

theorem bitsOf_n {x : Nat} {w : Bits} (h : bitsOf x = some w) : w.n = x := by
  unfold bitsOf at h
  split at h <;> cases h <;> rfl

theorem intWidth_of_ne {T : Target} {k : IntKind} (hk : k ≠ .bool) (hb : k.isBits = false) :
    T.intWidth k = 8 * (T.intLayout k).size := by
  cases k <;> first | exact absurd rfl hk | rfl | simp [IntKind.isBits] at hb

/-- The lowering has no type for a bit-field width type. -/
theorem styOf_notBits {es : Array EnumInfo} {T : Target} {k : IntKind} {t : Sty} (h : styOf? es T (.int k) = some t) : k.isBits = false := by
  cases k <;> first | rfl | simp [styOf?] at h

theorem styOf_int_size {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {k : IntKind} {w : Bits} {s : Bool} (h : styOf? es T (.int k) = some (.int w s)) :
    C.scalarSize T es (.int k) = some (T.intLayout k).size ∧ w.n = 8 * (T.intLayout k).size ∧
      s = T.isSigned k := by
  have hnb := styOf_notBits h
  by_cases hk : k = .bool
  · subst hk; unfold styOf? at h; dsimp only at h
    split at h
    · rename_i h1; cases h; exact ⟨rfl, by rw [h1]; rfl, rfl⟩
    · cases h
  have he : styOf? es T (.int k) = (bitsOf (T.intWidth k)).map fun w => .int w (T.isSigned k) := by
    cases k <;> first | exact absurd rfl hk | rfl | simp [IntKind.isBits] at hnb
  rw [he, Option.map_eq_some_iff] at h
  obtain ⟨w', hw, he'⟩ := h
  cases he'
  exact ⟨rfl, by rw [bitsOf_n hw, intWidth_of_ne hk hnb], rfl⟩

/-- A pointer to a type that is no function type is no pointer to a
function (`isFnPtr`). -/
theorem isFnPtr_of_notFn {q : QualType} (h : ∀ f, q.ty ≠ .function f) : isFnPtr (.pointer q) = false := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> first | rfl | exact absurd rfl (h _)

theorem isFnPtr_of_fn {q : QualType} {f : FunType} (h : q.ty = .function f) : isFnPtr (.pointer q) = true := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at h; subst h; rfl

theorem notFn_of_isFnPtr {q : QualType} (h : isFnPtr (.pointer q) = false) : ∀ f, q.ty ≠ .function f := by
  intro f hf; rw [isFnPtr_of_fn hf] at h; cases h

theorem fn_of_isFnPtr {c : CType} (h : isFnPtr c = true) : ∃ q f, c = .pointer q ∧ q.ty = .function f := by
  unfold isFnPtr at h
  split at h
  · exact ⟨_, _, rfl, rfl⟩
  · cases h

/-- The lowering's scalar types are not floating. -/
theorem styOf?_isFlt {es : Array EnumInfo} {T : Target} {c : CType} {t : Sty} (h : styOf? es T c = some t) : t.isFlt = false := by
  unfold styOf? at h; dsimp only at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; cases h; rfl
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h; cases h; rfl
  · cases h; rfl
  · cases h

theorem styOf_flt {es : Array EnumInfo} {T : Target} {c : CType} {f : C.FFmt} (h : styOf? es T c = some (.flt f)) : False := by
  have := styOf?_isFlt h; simp [Sty.isFlt] at this

theorem styOf_ptr {es : Array EnumInfo} {T : Target} {c : CType} (h : styOf? es T c = some .ptr) : ∃ q, c = .pointer q := by
  unfold styOf? at h; dsimp only at h
  split at h
  · split at h <;> cases h
  · cases h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h; cases h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h; cases h
  · exact ⟨_, rfl⟩
  · cases h

/-- The lowered type of an enumerated type: its entry's, complete, whose
compatible integer type is the slice's (`Slice.enumSliceKind?`), lowered
as that type. -/
theorem styOf?_enum_inv {es : Array EnumInfo} {T : Target} {e : Nat} {fl : Bool} {t : Sty}
    (h : styOf? es T (.enum e) fl = some t) :
    ∃ info, es[e]? = some info ∧ info.complete = true ∧
      Frontend.Slice.enumSliceKind? es e = some info.compatible ∧ styOf? es T (.int info.compatible) fl = some t := by
  obtain ⟨k, hk⟩ : ∃ k, Frontend.Slice.enumSliceKind? es e = some k := by
    cases he : Frontend.Slice.enumSliceKind? es e with
    | none => cases fl <;> simp [styOf?, he] at h
    | some k => exact ⟨k, rfl⟩
  have hek := Frontend.Slice.enumSliceKind?_enumKind hk
  unfold C.enumKind at hek
  split at hek
  · rename_i info hi
    split at hek
    · rename_i hc; cases hek
      refine ⟨info, hi, hc, hk, ?_⟩
      have hok := Frontend.Slice.enumSliceKind?_ok hk
      have hb := Frontend.Slice.enumSliceKind?_ne_bool hk
      have he : styOf? es T (.enum e) fl = styOf? es T (.int info.compatible) fl := by
        cases fl <;> simp only [styOf?, hk, Option.bind_some] <;>
          cases hkc : info.compatible <;> rw [hkc] at hb hok <;> first | exact absurd rfl hb | rfl | cases hok
      exact he.symm.trans h
    · cases hek
  · cases hek

variable {tb : Array LeanCFrontend.Ast.Composite} {te : Array LeanCFrontend.Ast.EnumInfo}

theorem c_ofAbi_int {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {m : C.Mem} {k : IntKind} {n N : Nat} (v : BitVec N) (hk : k ≠ .bool)
    (hb : k.isBits = false) (hs : C.scalarSize T es (.int k) = some n) (hN : N = 8 * n) :
    C.OfAbi T tb es m (.int k) (.mk N v) m (.int (if T.isSigned k then v.toInt else v.toNat)) := by
  subst hN; exact .int hk hb hs

theorem lc_ofAbi_int {m : C.Mem} {w : Bits} {s fn : Bool} {N : Nat} (v : BitVec N) (hN : N = w.n) :
    Cfg.OfAbi m ⟨.int w s, fn⟩ (.mk N v) m (.int (if s then v.toInt else v.toNat)) := by
  subst hN; exact .int

theorem ofAbi_bool_le {T : Target} {m m' : C.Mem} {a : C.AbiVal} {v : C.Val} (h : C.OfAbi T tb te m (.int .bool) a m' v) :
    ∃ bv : BitVec 8, a = .mk 8 bv ∧ bv.toNat ≤ 1 := by
  cases h with
  | bool hle => exact ⟨_, rfl, hle⟩
  | int hk => exact absurd rfl hk

/-- An ABI value that C reads at no target and in no memory: a `_Bool`
whose byte is neither 0 nor 1. -/
def NoRead (c : CType) (a : C.AbiVal) : Prop := ∀ T tb te m m' v, ¬ C.OfAbi T tb te m c a m' v

/-- An ABI value `Lc` reads at the lowered type, C reads at the C type,
with the same result, but for a `_Bool` whose byte is neither 0 nor 1,
which C does not read at all (`C.OfAbi.bool`: the psABI's `_Bool` has
bits 1 to 7 zero, so the environment broke its contract). -/
theorem ofAbi_lc {T : Target} {c : CType} {t : Sty} (ht : AbiTyR te T c t) {m m' : C.Mem} {a v}
    (h : Cfg.OfAbi m (abiOf c t) a m' v) : C.OfAbi T tb te m c a m' v ∨ NoRead c a := by
  obtain ⟨hs, -⟩ := ht
  generalize hab : abiOf c t = ab at h
  cases h with
  | @int w s _ bv =>
    obtain ⟨rfl, -⟩ := AbiTy.mk.inj hab
    cases c with
    | int k =>
      obtain ⟨hsz, hw, rfl⟩ := styOf_int_size (es := te) hs
      by_cases hk : k = .bool
      · subst hk
        have h1 : (T.intLayout .bool).size = 1 := by
          unfold styOf? at hs; dsimp only at hs; split at hs
          · assumption
          · cases hs
        unfold styOf? at hs; dsimp only at hs; rw [if_pos h1] at hs; cases hs
        by_cases hle : bv.toNat ≤ 1
        · exact .inl (C.OfAbi.bool hle)
        · refine .inr fun T' tb' te' m₀ m'' v' h' => ?_
          obtain ⟨bv', ha, hle'⟩ := ofAbi_bool_le h'
          cases ha; exact hle hle'
      · exact .inl (c_ofAbi_int bv hk (styOf_notBits hs) hsz hw)
    | enum e =>
      obtain ⟨info, hi, hc, hk, hs'⟩ := styOf?_enum_inv hs
      obtain ⟨hsz, hw, rfl⟩ := styOf_int_size (es := te) hs'
      exact .inl (.enum hi hc (c_ofAbi_int bv (Frontend.Slice.enumSliceKind?_ne_bool hk) (styOf_notBits hs') hsz hw))
    | pointer q => cases hs
    | _ => simp [styOf?] at hs
  | ptr h1 =>
    obtain ⟨rfl, hf⟩ := AbiTy.mk.inj hab
    obtain ⟨q, rfl⟩ := styOf_ptr hs
    exact .inl (.ptr (notFn_of_isFnPtr hf) h1)
  | fnPtr h1 =>
    obtain ⟨rfl, hf⟩ := AbiTy.mk.inj hab
    obtain ⟨q, g, rfl, hq⟩ := fn_of_isFnPtr hf
    exact .inl (.funPtr hq h1)
  | f32 | f64 =>
    obtain ⟨rfl, -⟩ := AbiTy.mk.inj hab
    exact (styOf_flt hs).elim

theorem ofAbi_c_int {T : Target} {k : IntKind} {t : Sty} (hs : styOf? te T (.int k) = some t) {m m' : C.Mem} {a v}
    (h : C.OfAbi T tb te m (.int k) a m' v) : Cfg.OfAbi m (abiOf (.int k) t) a m' v := by
  cases h with
  | @int k n bv hk _ hsz =>
    cases t with
    | int w s =>
      obtain ⟨hsz', hw, rfl⟩ := styOf_int_size hs
      rw [hsz] at hsz'; cases hsz'
      exact lc_ofAbi_int bv hw.symm
    | ptr => obtain ⟨_, h⟩ := styOf_ptr hs; cases h
    | flt => exact (styOf_flt hs).elim
  | @bool bv _ =>
    unfold styOf? at hs; dsimp only at hs; split at hs
    · cases hs; exact lc_ofAbi_int bv rfl
    · cases hs

/-- Conversely. -/
theorem ofAbi_c {T : Target} {c : CType} {t : Sty} (ht : AbiTyR te T c t) {m m' : C.Mem} {a v}
    (h : C.OfAbi T tb te m c a m' v) : Cfg.OfAbi m (abiOf c t) a m' v := by
  obtain ⟨hs, -⟩ := ht
  cases h with
  | int hk hb hsz => exact ofAbi_c_int (tb := tb) hs (.int hk hb hsz)
  | bool hle => exact ofAbi_c_int (tb := tb) hs (.bool hle)
  | @ptr q _ _ hq h1 =>
    cases t with
    | ptr =>
      rw [show abiOf (.pointer q) .ptr = ⟨.ptr, false⟩ from by simp [abiOf, isFnPtr_of_notFn hq]]
      exact .ptr h1
    | int => simp [styOf?] at hs
    | flt => exact (styOf_flt hs).elim
  | @funPtr q g _ _ hq h1 =>
    cases t with
    | ptr =>
      rw [show abiOf (.pointer q) .ptr = ⟨.ptr, true⟩ from by simp [abiOf, isFnPtr_of_fn hq]]
      exact .fnPtr h1
    | int => simp [styOf?] at hs
    | flt => exact (styOf_flt hs).elim
  | f32 | f64 => simp [styOf?] at hs
  | agg => simp [styOf?] at hs
  | enum hi hc h' =>
    obtain ⟨info', hi', -, -, hs'⟩ := styOf?_enum_inv hs
    rw [hi] at hi'; cases hi'
    exact ofAbi_c_int hs' h'

/-- Some argument C reads at no target and in no memory. -/
def NoReadList : List CType → List C.AbiVal → Prop
  | c :: cs, a :: as => NoRead c a ∨ NoReadList cs as
  | _, _ => False

theorem noReadList_none {T : Target} :
    ∀ {cs : List CType} {as : List C.AbiVal}, NoReadList cs as → ∀ {m m' vs}, ¬ C.OfAbiList T tb te m cs as m' vs
  | [], _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim
  | _ :: _, _ :: _, h, _, _, _, hl => by
    cases hl with
    | cons h1 h2 =>
      rcases h with h | h
      · exact h _ _ _ _ _ _ h1
      · exact noReadList_none h h2

theorem ofAbiList_lc {T : Target} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyR te T) cs ts → ∀ {m m' : C.Mem} {as vs},
      Cfg.OfAbiList m (abiOfs cs ts) as m' vs → C.OfAbiList T tb te m cs as m' vs ∨ NoReadList cs as
  | [], [], .nil, _, _, _, _, h => by cases h; exact .inl .nil
  | _ :: _, _ :: _, .cons ht hts, _, _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      rcases ofAbi_lc ht h1 with h1' | h1'
      · rcases ofAbiList_lc hts h2 with h2' | h2'
        · exact .inl (.cons h1' h2')
        · exact .inr (.inr h2')
      · exact .inr (.inl h1')

theorem ofAbiList_c {T : Target} :
    ∀ {cs : List CType} {ts : List Sty}, Pw (AbiTyR te T) cs ts → ∀ {m m' : C.Mem} {as vs},
      C.OfAbiList T tb te m cs as m' vs → Cfg.OfAbiList m (abiOfs cs ts) as m' vs
  | [], [], .nil, _, _, _, _, h => by cases h; exact .nil
  | _ :: _, _ :: _, .cons ht hts, _, _, _, _, h => by
    cases h with
    | cons h1 h2 => exact .cons (ofAbi_c ht h1) (ofAbiList_c hts h2)

theorem ofAbiRet_lc {T : Target} {ps} {pf : Nat → C.Profile} {R : Nat → List String} {rt : QualType} {rt' : Option Sty} (ht : RetTyR te T rt rt') {m m' : C.Mem} {r v}
    (h : Cfg.OfAbiRet m (rt'.map (abiOf rt.ty)) r m' v) :
    C.OfAbiRet { target := T, units := ps, profile := pf, retained := R } tb te m rt.ty r m' v ∨ ∀ m₀ m'' v', ¬ C.OfAbiRet { target := T, units := ps, profile := pf, retained := R } tb te m₀ rt.ty r m'' v' := by
  obtain ⟨t₀, q, wr⟩ := rt
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · cases h; simp only [QualType.ty] at h1 ⊢; subst h1; exact .inl .void
  · cases h with
    | val h =>
      rcases ofAbi_lc ht h with h' | h'
      · exact .inl (.val h')
      · refine .inr fun m₀ m'' v' h'' => ?_
        cases h'' with
        | val h₂ => exact h' _ _ _ _ _ _ h₂

theorem ofAbiRet_c {T : Target} {ps} {pf : Nat → C.Profile} {R : Nat → List String} {rt : QualType} {rt' : Option Sty} (ht : RetTyR te T rt rt') {m m' : C.Mem} {r v}
    (h : C.OfAbiRet { target := T, units := ps, profile := pf, retained := R } tb te m rt.ty r m' v) : Cfg.OfAbiRet m (rt'.map (abiOf rt.ty)) r m' v := by
  obtain ⟨t₀, q, wr⟩ := rt
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · simp only [QualType.ty] at h1 h; subst h1
    cases h with
    | void => exact .void
    | val h => cases h
  · cases h with
    | void => simp [AbiTyRAt, styOf?, QualType.ty] at ht
    | val h => exact .val (ofAbi_c ht h)

/-- An integer value read from the ABI needs no conversion at entry. -/
theorem entryVal_ofAbi_int {T : Target} {m m' : C.Mem} {k : IntKind} {a v} (h : C.OfAbi T tb te m (.int k) a m' v) :
    C.entryVal T te (.int k) (.int k) v = v := by
  cases h with
  | @int k n bv hk hnb hsz =>
    have hw : T.intWidth k = 8 * n := by
      simp only [C.scalarSize, Option.some.injEq] at hsz
      rw [intWidth_of_ne hk hnb, hsz]
    simp only [C.entryVal, C.convInt, hk, ↓reduceIte]
    split
    · simp only [C.wrapS]; rw [hw, BitVec.ofInt_toInt]
    · rename_i hs
      simp only [Bool.not_eq_true] at hs
      simp only [C.wrapU, hw]
      congr 1
      exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast bv.isLt)
  | bool hv =>
    simp only [C.entryVal, C.convInt, ↓reduceIte]
    congr 1
    split
    · rename_i h0; rw [h0]
    · rename_i h0; omega

/-- A value read from the ABI needs no conversion at entry: a parameter
whose declared type is the one the caller passes holds the argument. -/
theorem entryVal_ofAbi {T : Target} {m m' : C.Mem} {c : CType} {a v} (h : C.OfAbi T tb te m c a m' v) :
    C.entryVal T te c c v = v := by
  cases h with
  | int hk hnb hsz => exact entryVal_ofAbi_int (tb := tb) (m := m) (m' := m) (.int hk hnb hsz)
  | bool hv => exact entryVal_ofAbi_int (tb := tb) (m := m) (m' := m) (.bool hv)
  | ptr => rfl
  | funPtr => rfl
  | f32 | f64 => rfl
  | agg => rfl
  | @enum e info _ _ v he hc h =>
    -- As its compatible integer type (`OfAbi.enum`), whose value needs
    -- no conversion either.
    have hk : C.enumKind te e = some info.compatible := by simp [C.enumKind, he, hc]
    have hw : C.entryVal T te (.enum e) (.enum e) v = C.entryVal T te (.int info.compatible) (.int info.compatible) v := by
      cases v <;> simp [C.entryVal, hk]
    rw [hw]; exact entryVal_ofAbi_int h

theorem c_toAbi_int {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {tb : Array Composite} {m : C.Mem} {k : IntKind} {n N : Nat} {v : Int} (hs : C.scalarSize T es (.int k) = some n)
    (hN : N = 8 * n) : C.ToAbi T tb es m (.int k) (.int v) m (.mk N (BitVec.ofInt N v)) := by
  subst hN; exact .int hs

theorem lc_toAbi_int {m : C.Mem} {w : Bits} {s : Bool} {N : Nat} {v : Int} (hN : N = w.n) :
    Cfg.ToAbi m (.int w s) (.int v) m (.mk N (BitVec.ofInt N v)) := by
  subst hN; exact .int

/-- A value `Lc` passes to the ABI at the lowered type, C passes at the C
type, the same way. -/
theorem toAbi_lc {T : Target} {tb : Array Composite} {c : CType} {t : Sty} (ht : AbiTyR te T c t) {m m' : C.Mem} {v a}
    (h : Cfg.ToAbi m t v m' a) : C.ToAbi T tb te m c v m' a := by
  obtain ⟨hs, -⟩ := ht
  cases h with
  | @int w s x =>
    cases c with
    | int k =>
      obtain ⟨hsz, hw, -⟩ := styOf_int_size (es := te) hs
      exact c_toAbi_int hsz hw
    | enum e =>
      obtain ⟨info, hi, hc, -, hs'⟩ := styOf?_enum_inv hs
      obtain ⟨hsz, hw, -⟩ := styOf_int_size (es := te) hs'
      exact .enum hi hc (c_toAbi_int hsz hw)
    | pointer q => cases hs
    | _ => simp [styOf?] at hs
  | ptr h1 h2 =>
    obtain ⟨q, rfl⟩ := styOf_ptr hs
    exact .ptr h1 h2
  | f32 | f64 => exact (styOf_flt hs).elim

theorem toAbi_c_int {T : Target} {tb : Array Composite} {k : IntKind} {t : Sty} (hs : styOf? te T (.int k) = some t)
    {m m' : C.Mem} {v a} (h : C.ToAbi T tb te m (.int k) v m' a) : Cfg.ToAbi m t v m' a := by
  cases h with
  | @int k x n hsz =>
    cases t with
    | int w s =>
      obtain ⟨hsz', hw, -⟩ := styOf_int_size hs
      rw [hsz] at hsz'; cases hsz'
      exact lc_toAbi_int hw.symm
    | ptr => obtain ⟨_, h⟩ := styOf_ptr hs; cases h
    | flt => exact (styOf_flt hs).elim

theorem toAbi_c {T : Target} {tb : Array Composite} {c : CType} {t : Sty} (ht : AbiTyR te T c t) {m m' : C.Mem} {v a}
    (h : C.ToAbi T tb te m c v m' a) : Cfg.ToAbi m t v m' a := by
  obtain ⟨hs, -⟩ := ht
  cases h with
  | int hsz => exact toAbi_c_int (tb := tb) hs (.int hsz)
  | ptr h1 h2 =>
    cases t with
    | ptr => exact .ptr h1 h2
    | int => simp [styOf?] at hs
    | flt => exact (styOf_flt hs).elim
  | f32 | f64 => simp [styOf?] at hs
  | agg => simp [styOf?] at hs
  | enum hi hc h' =>
    obtain ⟨info', hi', -, -, hs'⟩ := styOf?_enum_inv hs
    rw [hi] at hi'; cases hi'
    exact toAbi_c_int hs' h'

/-- The ABI width of a type the lowering gives a scalar type, but for an
enumerated type, which `C.abiWidth` has none for (`C.ToAbiRet.missingEnum`
takes its compatible integer type's). -/
theorem abiWidth_of {es : Array EnumInfo} {c : CType} {t : Sty} (ht : AbiTyR es Target.x86_64_linux c t)
    (hne : ∀ e, c ≠ .enum e) : C.abiWidth Target.x86_64_linux c = some (Cfg.abiBits t) := by
  obtain ⟨hs, -⟩ := ht
  cases t with
  | int w s =>
    cases c with
    | int k =>
      obtain ⟨-, hw, -⟩ := styOf_int_size hs
      simp [C.abiWidth, C.scalarSize, Cfg.abiBits, hw]
    | enum e => exact absurd rfl (hne e)
    | pointer => cases hs
    | _ => simp [styOf?] at hs
  | ptr =>
    obtain ⟨q, rfl⟩ := styOf_ptr hs
    rfl
  | flt => exact (styOf_flt hs).elim

theorem c_toAbiRet_missing {L : C.Linked} {m : C.Mem} {t : CType} {w N : Nat} (a : BitVec N) (hv : C.isVoid t = false)
    (hw : C.abiWidth L.target t = some w) (hN : N = w) : C.ToAbiRet L tb te m t .void m (some (.mk N a)) := by
  subst hN; exact .missing hv hw

theorem lc_toAbiRet_missing {m : C.Mem} {t : Sty} {N : Nat} (ht : t.isFlt = false) (a : BitVec N)
    (hN : N = Cfg.abiBits t) : Cfg.ToAbiRet m (some t) .void m (some (.mk N a)) := by
  subst hN; exact .missing ht

theorem toAbiRet_lc {ps} [Profiles ps] {rt : QualType} {rt' : Option Sty} (ht : RetTyR te Target.x86_64_linux rt rt') {m m' : C.Mem}
    {v r} (h : Cfg.ToAbiRet m rt' v m' r) : C.ToAbiRet (srcL ps) tb te m rt.ty v m' r := by
  obtain ⟨t₀, q, wr⟩ := rt
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · simp only [QualType.ty] at h1 ⊢; subst h1; cases h; exact .void
  · cases h with
    | val h => exact .val (toAbi_lc ht h)
    | missingFlt => exact (styOf_flt ht.1).elim
    | @missing _ a _ =>
      by_cases he : ∃ e, t₀ = .enum e
      · obtain ⟨e, rfl⟩ := he
        obtain ⟨info, hi, hc, -, hs'⟩ := styOf?_enum_inv ht.1
        exact .missingEnum hi hc (abiWidth_of ⟨hs', noAbiTy_of_styOf hs'⟩ (fun _ h => by cases h))
      have hv : C.isVoid t₀ = false := by
        cases t₀ <;> first | rfl | (simp [AbiTyRAt, styOf?, QualType.ty] at ht)
      exact c_toAbiRet_missing a hv (abiWidth_of ht fun e h => he ⟨e, h⟩) rfl

theorem toAbiRet_c {ps} [Profiles ps] {rt : QualType} {rt' : Option Sty} (ht : RetTyR te Target.x86_64_linux rt rt') {m m' : C.Mem}
    {v r} (h : C.ToAbiRet (srcL ps) tb te m rt.ty v m' r) : Cfg.ToAbiRet m rt' v m' r := by
  obtain ⟨t₀, q, wr⟩ := rt
  rcases ht with ⟨h1, rfl⟩ | ⟨t, rfl, ht⟩
  · simp only [QualType.ty] at h1 h; subst h1
    cases h with
    | void => exact .void
    | val h => cases h
    | missing hv => cases hv
  · cases h with
    | void => simp [AbiTyRAt, styOf?, QualType.ty] at ht
    | val h => exact .val (toAbi_c ht h)
    | missing hv hw =>
      rename_i a
      rw [abiWidth_of ht (fun e h => by simp only [QualType.ty] at h; subst h; simp [QualType.ty, C.abiWidth] at hw)] at hw; cases hw
      exact lc_toAbiRet_missing (styOf?_isFlt ht.1) a rfl
    | missingFlt => simp [AbiTyRAt, styOf?, QualType.ty] at ht
    | missingAgg => simp [AbiTyRAt, styOf?, QualType.ty] at ht
    | missingEnum hi hc hw =>
      rename_i a
      obtain ⟨info', hi', -, -, hs'⟩ := styOf?_enum_inv ht.1
      rw [hi] at hi'; cases hi'
      rw [abiWidth_of ⟨hs', noAbiTy_of_styOf hs'⟩ (fun _ h => by cases h)] at hw; cases hw
      exact lc_toAbiRet_missing (styOf?_isFlt ht.1) a rfl

/-! ### Frames -/

/-- What the overall relation needs of the expression match: a full
expression of the activation `a`, lowered in the context `X`, evaluated
in the C context `c` with statement continuation `k`, against the lowered
statements `code` still to run for it, for the use of its value and for
the continuation, then the boundary `B` (`cur`, with the memory, which
the truth values of conditions ready for the lowered `ite` are in:
`MatchExpr.Ready`); and one suspended at a call whose result goes to
`dst` (`susp`). The continuation is the match's, not a separate `LowK`:
a loop's condition runs inside the loop's `loop`, not before the code of
the continuation after the loop. Given by `MatchFull.lean`. -/
structure EMatch where
  cur : SCtx → C.RExpr → C.ExprCont → C.Cont → C.Act → C.Mem → C.Mem → List St → Lc.Cont → Lc.Act → Prop
  susp : SCtx → C.RExpr → C.ExprCont → C.Cont → C.Act → Option ATemp → List St → Lc.Cont → Lc.Act → Prop

/-- A value of a lowered result type: none (`.void`) for a `void`
result, a value of the type otherwise (a call's result, a function's
returned value). -/
def RetVal : Option Sty → C.Val → Prop
  | none, v => v = .void
  | some t, v => TyOK t v

/-- The destination `dst` of a call's result has the type `rt` of the
result, and there is none exactly when there is no result (as the
lowering makes it: `call none` for a `void` call). -/
def DstTy (dst : Option ATemp) (rt : Option Sty) : Prop := dst.map (·.1) = rt

/-- The value `v` fits the destination `dst`: a value of its type, or
`.void` when there is none (a `void` call's value). -/
def DstOK (dst : Option ATemp) (v : C.Val) : Prop := RetVal (dst.map (·.1)) v

theorem dstOK_of {dst : Option ATemp} {rt : Option Sty} {v : C.Val} (hd : DstTy dst rt) (hv : RetVal rt v) :
    DstOK dst v := by
  unfold DstOK; rw [hd]; exact hv

/-- A value fitting a destination `some ⟨t, x⟩` is of type `t`. -/
theorem DstOK.some {t : Sty} {x : Nat} {v : C.Val} (h : DstOK (some ⟨t, ⟨x⟩⟩) v) : TyOK t v := h

/-- A value fitting no destination is `.void`. -/
theorem DstOK.none {v : C.Val} (h : DstOK none v) : v = .void := h

/-- The destinations of the `Lc` call stack fit the results they wait
for: an internal caller's that of the activation above it (running
`f`), or, for a caller of a call returned in memory
(`Lc.CallMemStep.internal`'s `.internal none K (a.withRes dst bt)`, which
keeps the result object among its temporaries), no destination for the
callee's pointer result, the callee a lowering that records a result in
memory (`Lc.Func.resBytes`); a pending external call's that of the call's
result type, or, for an external call returned in memory
(`Lc.CallMemStep.external`'s pending frame, read at `Lc.memRetTy`, its
activation keeping the result object among its temporaries), none. -/
def DstChain : Lc.Func → List Lc.Frame → Prop
  | f, .internal dst _ a :: stk =>
    (DstTy dst f.sig.ret ∨ (dst = none ∧ f.sig.ret = some .ptr ∧ f.resBytes.isSome ∧ a.tmps ≠ [])) ∧ DstChain a.fn stk
  | _, .pending _ _ _ rt' dst _ a :: stk =>
    (DstTy dst (rt'.map (·.ty)) ∨ (dst = none ∧ rt' = some Lc.memRetTy ∧ a.tmps ≠ [])) ∧ DstChain a.fn stk
  | _, [] => True

@[simp] theorem setDst_fn (a : Lc.Act) (dst : Option ATemp) (v : C.Val) : (a.setDst dst v).fn = a.fn := by
  cases dst <;> rfl

theorem DstChain.setDst {stk : List Lc.Frame} {a : Lc.Act} (h : DstChain a.fn stk) (dst : Option ATemp)
    (v : C.Val) : DstChain (a.setDst dst v).fn stk := by rw [setDst_fn]; exact h

/-- With no internal caller on top, the chain holds whatever the
result type above. -/
theorem DstChain.any {f : Lc.Func} {stk : List Lc.Frame} (h : DstChain f stk)
    (hn : ∀ dst k a stk₀, stk ≠ .internal dst k a :: stk₀) (f' : Lc.Func) : DstChain f' stk := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, _ => exact absurd rfl (hn _ _ _ _)
  | .pending .. :: _, h => exact h

theorem DstChain.recordEv {f : Lc.Func} {stk : List Lc.Frame} (h : DstChain f stk) (ev : C.Event) :
    DstChain f (Lc.recordEv stk ev) := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h => exact ⟨h.1, DstChain.recordEv h.2 ev⟩
  | .pending .. :: _, h => exact h

/-- The enum table of unit `u` of the sources `ps` (`C.Linked.enums`):
the table C reads a pending external call's result in
(`C.ExtRetVal`). -/
def unitEnums (ps : List Program) (u : Nat) : Array EnumInfo :=
  match ps[u]? with
  | some P => P.enums
  | none => #[]

theorem unitEnums_of {ps : List Program} {u : Nat} {P : Program} (h : ps[u]? = some P) : unitEnums ps u = P.enums := by
  simp [unitEnums, h]

section
variable (EM : EMatch) (ps : List Program) [Profiles ps] (us : List Lc.Unit)

/-- A suspended caller, in C and in `Lc`: related activations; the `Lc`
continuation runs the code still to run for the suspended expression,
its use and the statement continuation (`EM.susp`). At the flag `fl`,
the function lowered at `fl` (`ActRAt`). -/
def SuspRAt (fl : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) (dst : Option ATemp) (K : Lc.Cont)
    (a' : Lc.Act) : Prop :=
  ∃ P X, ActRAt fl ps us P a a' ∧ X.E = (funcCtx Target.x86_64_linux P a.body).E ∧ X.vars = funcVars a.body ∧
    EM.susp X e c k a dst (kflat K).1 (kflat K).2 a'

/-- A caller suspended in a call returned in memory at statement
position, in C and in `Lc` (`FrameRAt.internalMem`): no destination; C's
continuation is the lowered one's with the call's temporaries `bs` in
its base; the activations are related without them; the full expression
is the call's hole in its context (`MemHoleAt`). -/
def MemSuspRAt (fl : Bool) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) (dst : Option ATemp) (K : Lc.Cont)
    (a' : Lc.Act) : Prop :=
  dst = none ∧ ∃ k₀ bs P X L B post, k = k₀.addBases bs ∧ ActRAt fl ps us P a { a' with tmps := [] } ∧ a'.tmps = bs ∧ bs ≠ [] ∧
    X.E = (funcCtx Target.x86_64_linux P a.body).E ∧ X.vars = funcVars a.body ∧ MemHoleAt X.E (a'.ctx us) a'.temps bs e post ∧
    c = .tmps bs .discard ∧ LowKAt fl X k₀ L B ∧ kflat K = (post ++ .endFull :: L, B)

/-- A caller waiting on an external call returned in memory, in C and in
`Lc` (`FrameRAt.pendingMem`'s fields). -/
def MemPendRAt (fl : Bool) (rt : QualType) (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act)
    (rt' : Option AbiTy) (dst : Option ATemp) (K : Lc.Cont) (a' : Lc.Act) : Prop :=
  rt' = some Lc.memRetTy ∧ dst = none ∧ ∃ k₀ bs P X L B post, k = k₀.addBases bs ∧ ActRAt fl ps us P a { a' with tmps := [] } ∧
    a'.tmps = bs ∧ bs ≠ [] ∧ X.E = (funcCtx Target.x86_64_linux P a.body).E ∧ X.vars = funcVars a.body ∧
    MemHoleAt X.E (a'.ctx us) a'.temps bs e post ∧ c = .tmps bs .discard ∧ LowKAt fl X k₀ L B ∧
    kflat K = (post ++ .endFull :: L, B) ∧
    C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) rt.ty = true ∧ (∃ b, a.outDest = some (.blk b 0 .whole))

/-- Call-stack frames, at the flag `fl`. On the ordinary path
(`pending`), a pending call's result type is related by `RetTyRAt fl` (at
`true`, a floating result type with a format lowers to its floating IR
type), and `Lc` reads the result at it, marked as C's type asks
(`abiOf`); for a call returned in memory (`pendingMem`), C reads the
result object's bytes, while `Lc` reads INTEGER64 bits and discards
them. -/
inductive FrameRAt (fl : Bool) : C.Frame → Lc.Frame → Prop
  | internal {e c k a dst K a'} : SuspRAt EM ps us fl e c k a dst K a' → FrameRAt fl (.internal e c k a) (.internal dst K a')
  | pending {f args hist rt e c k a rt' dst K a'} : SuspRAt EM ps us fl e c k a dst K a' →
      RetTyRAt (unitEnums ps a.unit) fl Target.x86_64_linux rt rt' →
      FrameRAt fl (.pending f args hist rt e c k a) (.pending f args hist (rt'.map (abiOf rt.ty)) dst K a')
  /-- **A caller suspended in a call returned in memory at statement
  position** (`CallStep.internalMem`, `Lc.CallMemStep.internal`; Quake
  Q5 PR C2-low-1b-iii): C's full expression is the call's hole in its
  context (`MemHoleAt`: the call itself, or the right operand of a
  structure assignment whose destination is evaluated, Quake Q5 PR
  C2-low-1b-iii-B-2), under its temporaries `bs` (`.tmps`, also in the
  base, `Cont.addBases`), which `Lc` lists in the activation
  (`Lc.Act.tmps`). `Lc` discards the returned address (no destination),
  then runs the code after the call (`post`: none, or the assignment's
  `copy`), `endFull` and the lowered continuation. The activations are
  related without the temporaries (`ActRAt` asks none). -/
  | internalMem {e c k bs a K a' P X L B post} : ActRAt fl ps us P a { a' with tmps := [] } → a'.tmps = bs → bs ≠ [] →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body → MemHoleAt X.E (a'.ctx us) a'.temps bs e post →
      c = .tmps bs .discard → LowKAt fl X k L B → kflat K = (post ++ .endFull :: L, B) →
      FrameRAt fl (.internal e c (k.addBases bs) a) (.internal none K a')
  /-- **A caller waiting on an external call returned in memory at
  statement position** (`CallStep.externalMem`,
  `Lc.CallMemStep.external`; Quake Q5 PR C2-low-1b-iii-B): as
  `internalMem`, with the result object among the temporaries `bs` (the
  call step that makes the frame installs it there, and
  `Progress.PendOutAt` gives its membership; this relation alone does
  not), C's
  call result in memory (`C.retInMem`, so read from `C.Act.outDest`,
  `C.ExtRetVal`) and `Lc`'s read as INTEGER bits (`Lc.memRetTy`) with no
  destination. -/
  | pendingMem {f args hist rt e c k bs a K a' P X L B post} : ActRAt fl ps us P a { a' with tmps := [] } → a'.tmps = bs →
      bs ≠ [] → X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body →
      MemHoleAt X.E (a'.ctx us) a'.temps bs e post →
      c = .tmps bs .discard → LowKAt fl X k L B → kflat K = (post ++ .endFull :: L, B) →
      C.retInMem (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) rt.ty = true → (∃ b, a.outDest = some (.blk b 0 .whole)) →
      FrameRAt fl (.pending f args hist rt e c (k.addBases bs) a) (.pending f args hist (some Lc.memRetTy) none K a')

/-- Call stacks, frame by frame. -/
def StkRAt (fl : Bool) : List C.Frame → List Lc.Frame → Prop := Pw (FrameRAt EM ps us fl)

/-- `SuspRAt` without the floats slice. -/
abbrev SuspR := SuspRAt EM ps us false
/-- `FrameRAt` without the floats slice. -/
abbrev FrameR := FrameRAt EM ps us false
/-- `StkRAt` without the floats slice. -/
abbrev StkR := StkRAt EM ps us false

end

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl : Bool}

theorem StkRAt.contractOK {E : C.EnvSpec} {log : List C.Event} {V : C.Mem} {stk stk'}
    (h : StkRAt EM ps us fl stk stk') (ev : C.Event) :
    C.ContractOK (srcL ps) E log V stk ev → Lc.ContractOK E log V stk' ev := by
  cases h with
  | nil => exact id
  | cons hf _ =>
    cases hf with
    | internal | internalMem => exact fun _ => trivial
    | pending | pendingMem => exact fun _ => trivial

theorem StkRAt.recordEv {stk stk'} (h : StkRAt EM ps us fl stk stk') (ev : C.Event) :
    StkRAt EM ps us fl (C.recordEv stk ev) (Lc.recordEv stk' ev) := by
  induction h with
  | nil => exact .nil
  | cons hf hs ih =>
    cases hf with
    | internal hs' => exact .cons (.internal hs') ih
    | internalMem h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .cons (.internalMem h1 h2 h3 h4 h5 h6 h7 h8 h9) ih
    | pending hs' hr => exact .cons (.pending hs' hr) hs
    | pendingMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .cons (.pendingMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hs

/-- A pending call on top of the `Lc` stack is one on top of the C
stack: an ordinary one (`FrameRAt.pending`) or one returned in memory
(`FrameRAt.pendingMem`). -/
theorem StkRAt.pending {stk f args hist rt' dst K a' stk'}
    (h : StkRAt EM ps us fl stk (.pending f args hist rt' dst K a' :: stk')) :
    ∃ rt e c k a stk₀, stk = .pending f args hist rt e c k a :: stk₀ ∧
      ((SuspRAt EM ps us fl e c k a dst K a' ∧
        ∃ rt₀, rt' = rt₀.map (abiOf rt.ty) ∧ RetTyRAt (unitEnums ps a.unit) fl Target.x86_64_linux rt rt₀) ∨
        MemPendRAt ps us fl rt e c k a rt' dst K a') ∧
      StkRAt EM ps us fl stk₀ stk' := by
  cases h with
  | cons hf hs =>
    cases hf with
    | pending h1 h2 => exact ⟨_, _, _, _, _, _, rfl, .inl ⟨h1, _, rfl, h2⟩, hs⟩
    | pendingMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact ⟨_, _, _, _, _, _, rfl, .inr ⟨rfl, rfl, _, _, _, _, _, _, _, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hs⟩

/-- The head frame of a pending call, its history replaced. -/
theorem FrameRAt.pendHist {f args hist hist' rt e c k a rt' dst K a'}
    (h : FrameRAt EM ps us fl (.pending f args hist rt e c k a) (.pending f args hist rt' dst K a')) :
    FrameRAt EM ps us fl (.pending f args hist' rt e c k a) (.pending f args hist' rt' dst K a') := by
  cases h with
  | pending h1 h2 => exact .pending h1 h2
  | pendingMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => exact .pendingMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

/-- The head frames of related stacks with a pending call on top. -/
theorem StkRAt.pending_head {stk f args hist rt' dst K a' stk'}
    (h : StkRAt EM ps us fl stk (.pending f args hist rt' dst K a' :: stk')) :
    ∃ rt e c k a stk₀, stk = .pending f args hist rt e c k a :: stk₀ ∧
      FrameRAt EM ps us fl (.pending f args hist rt e c k a) (.pending f args hist rt' dst K a') ∧
      StkRAt EM ps us fl stk₀ stk' := by
  cases h with
  | cons hf hs =>
    cases hf with
    | pending h1 h2 => exact ⟨_, _, _, _, _, _, rfl, .pending h1 h2, hs⟩
    | pendingMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact ⟨_, _, _, _, _, _, rfl, .pendingMem h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11, hs⟩

theorem StkRAt.pending_c {stk' f args hist rt e c k a stk}
    (h : StkRAt EM ps us fl (.pending f args hist rt e c k a :: stk) stk') :
    ∃ rt' dst K a' stk₀, stk' = .pending f args hist rt' dst K a' :: stk₀ := by
  cases h with
  | cons hf _ =>
    cases hf with
    | pending | pendingMem => exact ⟨_, _, _, _, _, rfl⟩

/-- No pending call on top of the `Lc` stack: none on top of the C one. -/
theorem StkRAt.notPending {stk stk'} (h : StkRAt EM ps us fl stk stk')
    (hn : ∀ f args hist rt dst k a stk₀, stk' ≠ .pending f args hist rt dst k a :: stk₀) :
    ∀ f args hist rt e c k a stk₀, stk ≠ .pending f args hist rt e c k a :: stk₀ := by
  rintro f args hist rt e c k a stk₀ rfl
  obtain ⟨_, _, _, _, _, rfl⟩ := h.pending_c
  exact hn _ _ _ _ _ _ _ _ rfl

/-- No internal caller on top of the `Lc` stack: none on top of the C
one. -/
theorem StkRAt.notInternal {stk stk'} (h : StkRAt EM ps us fl stk stk')
    (hn : ∀ dst k a stk₀, stk' ≠ .internal dst k a :: stk₀) :
    ∀ e c k a stk₀, stk ≠ .internal e c k a :: stk₀ := by
  rintro e c k a stk₀ rfl
  cases h with
  | cons hf _ =>
    cases hf with
    | internal | internalMem => exact hn _ _ _ _ rfl

/-- An internal caller on top of the `Lc` stack is one on top of the C
stack. -/
theorem StkRAt.internal {stk dst K a' stk'} (h : StkRAt EM ps us fl stk (.internal dst K a' :: stk')) :
    ∃ e c k a stk₀, stk = .internal e c k a :: stk₀ ∧
      (SuspRAt EM ps us fl e c k a dst K a' ∨ MemSuspRAt ps us fl e c k a dst K a') ∧ StkRAt EM ps us fl stk₀ stk' := by
  cases h with
  | cons hf hs =>
    cases hf with
    | internal h1 => exact ⟨_, _, _, _, _, rfl, .inl h1, hs⟩
    | internalMem h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact ⟨_, _, _, _, _, rfl, .inr ⟨rfl, _, _, _, _, _, _, _, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hs⟩



end VerifiedCC.Proof.Lower
