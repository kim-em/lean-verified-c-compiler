/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Combined
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Bridge.Expr

/-!
# The floating combined redexes, between the lowered load and store

`Red.fcompound` (a compound assignment computed in a floating type) and
`Red.fincDec` (`++`/`--` of a floating object) load, compute and store
in one C step, as `Red.compound` and `Red.incDec` do (`Combined.lean`).
The lowering of `l op= r` is the `load` of `l`, its conversion to the
computation type (`FltConvR`: `itof` from an integer, `fconv` from a
floating type), `farith`, the conversion back (`ftoi`, `fconv`) and the
`store`; that of `++`/`--` the `load`, `farith` with `1.0` (`fltOneE`)
and the `store`. Between the lowered load and the lowered store C has
not stepped, and the lowered temporaries hold what the code has computed
so far (`FCompStage`, `FIncStage`). The lemmas:

* the lowered load starts the stages (`fcompound_load`): the C load of
  the same address with the same result is the lowered one, unless the
  operands' accesses conflict, which is undefined;
* each instruction but the `store` continues them (`fcompStage_step`,
  `fincStage_step`);
* the lowered `store` is the C step (`fcompStage_store`,
  `fincStage_store`), unless the store clashes with an unsettled write
  of an operand, which is undefined;
* an instruction with no step gives an undefined execution of the C
  redex, the one with the values the stages chose (`fcompStage_stuck`,
  `fincStage_stuck`): no conversion back of the
  lowered result is `RedUB.fcompoundBack` (`int i = 0; i += 3e9;`, C17
  6.3.1.4p1); otherwise this result of the load has no completion, and
  `CombinedLoadUB` applies.

Each lowered instruction's result is one C permits, and the simulation
keeps it: C takes the same (`LCv`, `conv_lcv`, `lcv_conv`). The integer
conversions are functions (`LCv.itof` is `intToFltS`; `LCv.ftoi` is
`fltToIntS`, with at most one result); there can be several results only
where `C.FltConv` or `C.FltArith` permits several, as for a NaN operand.
`Typed` gives the conversions to the computation type and back the kinds
`usualArith` and `assign` (`FCompTy`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep


/-! ### Floating values of a format -/

theorem tyOK_fltVal (f : C.FFmt) (b : BitVec f.bits) : TyOK (.flt f) (fltVal f b) := by
  cases f <;> simp [TyOK, fltVal]

theorem tyOK_fltNeg {f : C.FFmt} {v r : C.Val} (h : C.fltNeg f v = some r) : TyOK (.flt f) r := by
  cases f <;> cases v <;> simp [C.fltNeg] at h <;> subst h <;> simp [TyOK]

theorem tyOK_fltArith {f : C.FFmt} {o : ArithOp} {x y r : C.Val} (h : C.FltArith f o x y r) : TyOK (.flt f) r := by
  cases h <;> simp [TyOK]

theorem tyOK_fltConv {f f' : C.FFmt} {v r : C.Val} (h : C.FltConv f f' v r) : TyOK (.flt f') r := by
  cases h <;> simp [TyOK]

theorem tyOK_intToFltS (s : Bool) (f : C.FFmt) (z : Int) : TyOK (.flt f) (intToFltS s f z) := by
  cases f <;> simp [TyOK, intToFltS]

/-- A value of a floating type is no complex value. -/
theorem tyOK_flt_cplxRe {f : C.FFmt} {v re : C.Val} (h : TyOK (.flt f) v) (hre : C.cplxRe v = some re) : False := by
  cases v <;> simp [C.cplxRe] at hre <;> simp [TyOK] at h

/-- A value of a floating type is of one format. -/
theorem fmt_eq {f f' : C.FFmt} {v : C.Val} (h : TyOK (.flt f) v) (h' : isFltOf f' v = true) : f = f' := by
  cases f' <;> cases v <;> simp [isFltOf] at h' <;> simp [TyOK] at h <;> exact h

theorem fltConv_src {f f' : C.FFmt} {v r : C.Val} (h : C.FltConv f f' v r) : isFltOf f v = true := by
  cases h <;> rfl

theorem fltToInt_src {T : Target} {k : IntKind} {f : C.FFmt} {v : C.Val} {r : Int} (h : C.fltToInt T k f v = some r) :
    isFltOf f v = true := by
  cases f <;> cases v <;> first | rfl | simp [C.fltToInt] at h

theorem fltArith_src {f : C.FFmt} {o : ArithOp} {x y r : C.Val} (h : C.FltArith f o x y r) :
    isFltOf f x = true ∧ isFltOf f y = true := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem fbinOf_op {op : ArithOp} {o : FBin} (h : fbinOf op = some o) : o.op = op := by
  cases op <;> simp [fbinOf] at h <;> subst h <;> rfl

/-- The C conversion of an integer of kind `k` to a format is the
lowering's of its signedness. -/
theorem intToFlt_S {T : Target} {k : IntKind} {s : Bool} (hs : s = T.isSigned k) (f : C.FFmt) (z : Int) :
    C.intToFlt T k f z = intToFltS s f z := by
  subst hs; cases f <;> rfl

/-- The C conversion of a floating value to an integer kind is the
lowering's of its width and signedness. -/
theorem fltToInt_S {T : Target} {k : IntKind} {w : Bits} {s : Bool} (hw : w.n = T.intWidth k) (hs : s = T.isSigned k)
    (f : C.FFmt) (v : C.Val) : C.fltToInt T k f v = fltToIntS w s f v := by
  subst hs
  have h1 : T.intMin k = w.min (T.isSigned k) := by simp [Target.intMin, Bits.min, hw]
  have h2 : T.intMax k = w.max (T.isSigned k) := by simp [Target.intMax, Bits.max, hw]
  cases f <;> cases v <;> simp [C.fltToInt, fltToIntS, h1, h2]

theorem bits_n_le (w : Bits) : w.n ≤ 64 := by cases w <;> decide

/-- The floating arithmetic has a result for any operands of the format
(the x86 result is permitted, `X86Float.C.BinOp.eval_permitted`). -/
theorem fltArith_total {f : C.FFmt} {o : ArithOp} {a b : C.Val} (ho : (C.fltBinOp o).isSome)
    (ha : isFltOf f a = true) (hb : isFltOf f b = true) : ∃ r, C.FltArith f o a b r := by
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.1 ho
  cases f <;> cases a <;> cases b <;> simp [isFltOf] at ha hb
  · exact ⟨_, .f32 hop (X86Float.C.BinOp.eval_permitted IEEEFloat.Format.binary32_wf op _ _)⟩
  · exact ⟨_, .f64 hop (X86Float.C.BinOp.eval_permitted IEEEFloat.Format.binary64_wf op _ _)⟩

theorem fltBinOp_of_fbin {op : ArithOp} {o : FBin} (h : fbinOf op = some o) : (C.fltBinOp op).isSome := by
  cases op <;> simp [fbinOf] at h <;> rfl

/-- The value of `1.0` (`fltOneE`) is C's `fltOne`. -/
theorem fltOneE_eval {G : Cfg.Ctx} {ρ : Cfg.Temps} (f : C.FFmt) : (fltOneE f).eval G ρ = some (C.fltOne f) := by
  cases f <;> rfl

theorem fbin_incOp (inc : Bool) : (if inc then FBin.add else FBin.sub).op = if inc then .add else .sub := by
  cases inc <;> rfl

/-! ### The lowered floating conversions -/

/-- **The value a lowered conversion involving a floating type gives**
(`FltConvR`): `itof` of an integer, `ftoi` of a floating value whose
truncation is in range, `fconv` any result `C.FltConv` permits. -/
inductive LCv : Sty → Sty → C.Val → C.Val → Prop
  | itof {w s f z} : LCv (.int w s) (.flt f) (.int z) (intToFltS s f z)
  | ftoi {f w s v r} : fltToIntS w s f v = some r → LCv (.flt f) (.int w s) v (.int r)
  | fconv {f f' v r} : C.FltConv f f' v r → LCv (.flt f) (.flt f') v r

theorem fltConvR_noPtr {t₁ t₂ : Sty} {e : Expr t₁} {n : Nat} {st : St} (h : FltConvR ⟨t₁, e⟩ t₂ n st) :
    t₁ ≠ .ptr ∧ t₂ ≠ .ptr := by
  cases h <;> simp

theorem fltConvR_instr {v : AExpr} {t : Sty} {n : Nat} {st : St} (h : FltConvR v t n st) : ∃ i, st = .instr i := by
  cases h <;> exact ⟨_, rfl⟩

/-- **A step of a lowered floating conversion** of temporary `n` gives
the value `LCv` permits, into temporary `n'`, in the same memory. -/
theorem fltConvR_step {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {t₁ t₂ : Sty} {n n' : Nat} {i : Instr}
    (hcv : FltConvR ⟨t₁, .temp ⟨n⟩⟩ t₂ n' (.instr i)) (h : InstrStep G ρ i m ρ' m') :
    m' = m ∧ ∃ v, LCv t₁ t₂ (ρ ⟨t₁, ⟨n⟩⟩) v ∧ ρ' = ρ.set ⟨t₂, ⟨n'⟩⟩ v := by
  cases hcv with
  | itof =>
    cases h with
    | set he =>
      simp only [Expr.eval] at he
      generalize hx : ρ _ = xv at he
      cases xv with
      | int z => simp only [IR.asInt, Option.some.injEq] at he; subst he; exact ⟨rfl, _, .itof, rfl⟩
      | _ => simp [IR.asInt] at he
  | ftoi =>
    cases h with
    | set he =>
      simp only [Expr.eval, Option.map_eq_some_iff] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact ⟨rfl, _, .ftoi hr, rfl⟩
  | fconv =>
    cases h with
    | fconv he hc =>
      simp only [Expr.eval, Option.some.injEq] at he
      subst he
      exact ⟨rfl, _, .fconv hc, rfl⟩

/-- **A value `LCv` permits is a step** of the lowered conversion. -/
theorem fltConvR_of_lcv {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {t₁ t₂ : Sty} {n n' : Nat} {i : Instr} {v : C.Val}
    (hcv : FltConvR ⟨t₁, .temp ⟨n⟩⟩ t₂ n' (.instr i)) (h : LCv t₁ t₂ (ρ ⟨t₁, ⟨n⟩⟩) v) :
    InstrStep G ρ i m (ρ.set ⟨t₂, ⟨n'⟩⟩ v) m := by
  generalize hx : ρ _ = xv at h
  cases hcv with
  | itof =>
    cases h with
    | itof => exact .set (by simp only [Expr.eval, hx, IR.asInt])
  | ftoi =>
    cases h with
    | ftoi hr => exact .set (by simp only [Expr.eval, hx, hr, Option.map_some])
  | fconv =>
    cases h with
    | fconv hc => exact .fconv (by simp only [Expr.eval, hx]) hc

theorem lcv_tyOK {t₁ t₂ : Sty} {x v : C.Val} (h : LCv t₁ t₂ x v) : TyOK t₂ v := by
  cases h with
  | itof => exact tyOK_intToFltS _ _ _
  | ftoi hr => exact TyOK.int (Bridge.fltToIntS_fits hr)
  | fconv hc => exact tyOK_fltConv hc

theorem lcv_flt {t : Sty} {f : C.FFmt} {x v : C.Val} (h : LCv t (.flt f) x v) : isFltOf f v = true := by
  cases h with
  | @itof _ s _ _ => cases f <;> cases s <;> rfl
  | fconv hc => cases hc <;> rfl

theorem encode_lcv {t₁ t₂ : Sty} {x v : C.Val} (h : LCv t₁ t₂ x v) : ∃ bs, C.Mem.encode (Cfg.chunkOf t₂) v = some bs := by
  cases h with
  | @itof _ _ f _ => cases f <;> simp [intToFltS, Cfg.chunkOf, C.Mem.encode]
  | ftoi => simp [Cfg.chunkOf, C.Mem.encode]
  | fconv hc => cases hc <;> simp [Cfg.chunkOf, C.Mem.encode]

theorem encode_fltArith {f : C.FFmt} {o : ArithOp} {a b r : C.Val} (h : C.FltArith f o a b r) :
    ∃ bs, C.Mem.encode (.flt f) r = some bs := by
  cases h <;> simp [C.Mem.encode]

/-- A store succeeds for any value with an encoding if it does for one:
only the access decides it (`Mem.Store`). -/
theorem store_val {m m' : C.Mem} {c : C.Chunk} {al : Nat} {p : C.Ptr} {v v' : C.Val} {b : C.BlockId} {off : Nat}
    {bs : List C.AByte} (h : m.Store c al p v b off m') (he : C.Mem.encode c v' = some bs) :
    ∃ m'', m.Store c al p v' b off m'' := by
  cases h with
  | mk hr hb hw _ => exact ⟨_, .mk hr hb hw he⟩

/-- **C's conversion involving a floating type is the lowered one**, of
the lowered types of its source and destination, keeping the memory. -/
theorem conv_lcv {T : Target} {P : LeanCFrontend.Ast.Program} {m m' : C.Mem} {k : ConvKind} {ty₁ ty₂ : CType} {t₁ t₂ : Sty} {e : Expr t₁} {n : Nat}
    {st : St} {x v : C.Val} (hcv : FltConvR ⟨t₁, e⟩ t₂ n st) (h₁ : styOf? P.enums T ty₁ true = some t₁)
    (h₂ : styOf? P.enums T ty₂ true = some t₂) (hb₁ : ty₁ ≠ .int .bool) (hb₂ : ty₂ ≠ .int .bool)
    (hk : k = .usualArith ∨ k = .assign) (h : C.Conv T P m k ty₁ ty₂ x m' v) : m' = m ∧ LCv t₁ t₂ x v := by
  cases hcv with
  | @itof w s _ f =>
    have h₁' := styOf?_unflag h₁ (fun _ h => by cases h)
    obtain ⟨k₁, hk₁, hs₁, hnb₁, hsh⟩ := styOf_int_inv h₁'
    obtain ⟨-, hw, hs⟩ := styOf_int hs₁ (hnb₁ hb₁)
    obtain ⟨fk, rfl, hff⟩ := styOf_flt_inv h₂
    rcases hsh with rfl | ⟨e, rfl, -⟩ <;>
    cases h with
    | intToFlt _ hsrc _ hdst hf hr =>
      rw [hk₁] at hsrc; cases hsrc; cases hdst; rw [hff] at hf; cases hf; subst hr
      rw [intToFlt_S hs]; exact ⟨rfl, .itof⟩
    | wideToFlt _ hsrc hw' => rw [hk₁] at hsrc; cases hsrc; have := bits_n_le w; omega
    | toBool => simp at hk
    | _ => first | (simp at hk; done) | simp_all [C.intKindIn]
  | @ftoi f _ w s =>
    obtain ⟨fk, rfl, hff⟩ := styOf_flt_inv h₁
    have h₂' := styOf?_unflag h₂ (fun _ h => by cases h)
    obtain ⟨k₂, hk₂, hs₂, hnb₂, hsh⟩ := styOf_int_inv h₂'
    obtain ⟨-, hw, hs⟩ := styOf_int hs₂ (hnb₂ hb₂)
    rcases hsh with rfl | ⟨e, rfl, -⟩ <;>
    cases h with
    | fltToInt _ hsrc hf hdst _ _ hr =>
      cases hsrc; rw [hk₂] at hdst; cases hdst; rw [hff] at hf; cases hf
      rw [fltToInt_S hw hs] at hr; exact ⟨rfl, .ftoi hr⟩
    | fltToWide _ _ _ hdst hw' => rw [hk₂] at hdst; cases hdst; have := bits_n_le w; omega
    | toBool => simp at hk
    | _ => first | (simp at hk; done) | simp_all [C.intKindIn]
  | @fconv f _ f' =>
    obtain ⟨fk, rfl, hff⟩ := styOf_flt_inv h₁
    obtain ⟨fk', rfl, hff'⟩ := styOf_flt_inv h₂
    cases h with
    | fltToFlt _ hsrc hf₁ hdst hf₂ hc =>
      cases hsrc; cases hdst; rw [hff] at hf₁; cases hf₁; rw [hff'] at hf₂; cases hf₂
      exact ⟨rfl, .fconv hc⟩
    | toBool => simp at hk
    | _ => first | (simp at hk; done) | simp_all [C.intKindIn]

/-- **The lowered conversion is one of C's**, of a kind the conversion
takes (`usualArith` only to a floating type). -/
theorem lcv_conv {T : Target} {P : LeanCFrontend.Ast.Program} {m : C.Mem} {k : ConvKind} {ty₁ ty₂ : CType} {t₁ t₂ : Sty} {x v : C.Val}
    (h₁ : styOf? P.enums T ty₁ true = some t₁) (h₂ : styOf? P.enums T ty₂ true = some t₂) (hb₁ : ty₁ ≠ .int .bool)
    (hb₂ : ty₂ ≠ .int .bool) (hk : k = .assign ∨ (k = .usualArith ∧ ∃ f, t₂ = .flt f)) (h : LCv t₁ t₂ x v) :
    C.Conv T P m k ty₁ ty₂ x m v := by
  cases h with
  | @itof w s f z =>
    have h₁' := styOf?_unflag h₁ (fun _ h => by cases h)
    obtain ⟨k₁, hk₁, hs₁, hnb₁, -⟩ := styOf_int_inv h₁'
    obtain ⟨-, hw, hs⟩ := styOf_int hs₁ (hnb₁ hb₁)
    obtain ⟨fk, rfl, hff⟩ := styOf_flt_inv h₂
    have hk' : k = .usualArith ∨ k = .assign ∨ k = .cast := by
      rcases hk with rfl | ⟨rfl, -⟩ <;> simp
    exact .intToFlt hk' hk₁ (by have := bits_n_le w; omega) rfl hff (intToFlt_S hs f z)
  | @ftoi f w s xv r hr =>
    obtain ⟨fk, rfl, hff⟩ := styOf_flt_inv h₁
    have h₂' := styOf?_unflag h₂ (fun _ h => by cases h)
    obtain ⟨k₂, hk₂, hs₂, hnb₂, -⟩ := styOf_int_inv h₂'
    obtain ⟨hnb, hw, hs⟩ := styOf_int hs₂ (hnb₂ hb₂)
    have hk' : k = .assign ∨ k = .cast := by
      rcases hk with rfl | ⟨-, _, h⟩
      · simp
      · cases h
    exact .fltToInt hk' rfl hff hk₂ hnb (by have := bits_n_le w; omega) (by rw [fltToInt_S hw hs]; exact hr)
  | @fconv f f' xv r hc =>
    obtain ⟨fk, rfl, hff⟩ := styOf_flt_inv h₁
    obtain ⟨fk', rfl, hff'⟩ := styOf_flt_inv h₂
    have hk' : k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion := by
      rcases hk with rfl | ⟨rfl, -⟩ <;> simp
    exact .fltToFlt hk' rfl hff rfl hff' hc

/-- The access of an lvalue of a lowered integer (not `_Bool`) or
floating type, with the flag. -/
theorem accessOf_styT {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {t : Sty} {al : Nat} (hs : styOf? es T q.ty true = some t)
    (hnb : q.ty ≠ .int .bool) (hp : t ≠ .ptr) (hal : C.alignOf T es q.ty = some al)
    (hne : ∀ e, q.ty = .enum e → T = Target.x86_64_linux) :
    C.accessOf T es q = some (Cfg.chunkOf t, al) := by
  by_cases hf : ∃ f, t = .flt f
  · obtain ⟨f, rfl⟩ := hf
    obtain ⟨k, hk, hff⟩ := styOf_flt_inv hs
    unfold C.accessOf
    rw [hk] at hal ⊢
    simp [C.chunkOf, hff, hal, Cfg.chunkOf]
  · have hs' := styOf?_unflag hs (fun f h => hf ⟨f, h⟩)
    cases t with
    | int w s =>
      obtain ⟨k, -, hs₁, -, hsh⟩ := styOf_int_inv hs'
      rcases hsh with hk | ⟨e, he, hek⟩
      · rw [hk] at hnb
        exact accessOf_int hk hs₁ (fun h => hnb (by rw [h])) hal
      · -- An enumerated type of the slice: as its compatible integer type.
        obtain rfl := hne e he
        obtain ⟨t₀, qs, wr⟩ := q
        simp only [QualType.ty] at he hal; subst he
        rw [Frontend.Slice.accessOf_enum_slice hek]
        rw [Frontend.Slice.alignOf_enum_slice hek] at hal
        exact accessOf_int rfl hs₁ (Frontend.Slice.enumSliceKind?_ne_bool hek) hal
    | ptr => exact absurd rfl hp
    | flt f => exact absurd ⟨f, rfl⟩ hf

/-- A floating lvalue's access, with the flag: its format's chunk. -/
theorem flt_access {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {fk : FloatKind} {fl : Bool} {t : Sty} {al : Nat}
    (hq : q.ty = .float fk) (hs : styOf? es T q.ty fl = some t) (hal : C.alignOf T es q.ty = some al) :
    C.accessOf T es q = some (Cfg.chunkOf t, al) := by
  have hs' : styOf? es T q.ty true = some t := by cases fl <;> simp_all [styOf?]
  refine accessOf_styT hs' (by rw [hq]; exact fun h => by cases h) ?_ hal (fun e he => by rw [hq] at he; cases he)
  rw [hq] at hs'; simp only [styOf?, Option.map_eq_some_iff] at hs'
  obtain ⟨_, -, rfl⟩ := hs'; exact fun h => by cases h

/-! ### Floating compound assignment -/

section FCompound
variable (ρ : Cfg.Temps) (n₂ : Nat) (a : Expr .ptr) (al : Nat) (tl : Sty) {f : C.FFmt} (fo : FBin)
  (er : Expr (.flt f)) (cy cz : St) (yv x : C.Val)

/-- The lowered instructions of a floating compound assignment after its
load: the conversion `cy` to the computation type, `farith`, the
conversion `cz` back, the store. -/
def fcompSets : List St :=
  [cy, .instr (.farith ⟨n₂ + 2⟩ fo (.temp (⟨n₂ + 1⟩ : Temp (.flt f))) er), cz,
    .instr (.store a (.temp (⟨n₂ + 3⟩ : Temp tl)) al)]

/-- The temporaries once the load has given `x`. -/
def fcT₁ : Cfg.Temps := ρ.set ⟨tl, ⟨n₂⟩⟩ x

/-- **The stages of a floating compound assignment** between the lowered
load (of `x`, from `ρ`) and the lowered store, the right operand's value
being `yv`: the code still to run and the temporaries, with the values
each instruction chose. -/
inductive FCompStage : List St → Cfg.Temps → Prop
  | s₁ : FCompStage (fcompSets n₂ a al tl fo er cy cz) (fcT₁ ρ n₂ tl x)
  | s₂ {av} : LCv tl (.flt f) x av →
      FCompStage (fcompSets n₂ a al tl fo er cy cz).tail ((fcT₁ ρ n₂ tl x).set ⟨.flt f, ⟨n₂ + 1⟩⟩ av)
  | s₃ {av zv} : LCv tl (.flt f) x av → C.FltArith f fo.op av yv zv →
      FCompStage (fcompSets n₂ a al tl fo er cy cz).tail.tail
        (((fcT₁ ρ n₂ tl x).set ⟨.flt f, ⟨n₂ + 1⟩⟩ av).set ⟨.flt f, ⟨n₂ + 2⟩⟩ zv)
  | s₄ {av zv zv'} : LCv tl (.flt f) x av → C.FltArith f fo.op av yv zv → LCv (.flt f) tl zv zv' →
      FCompStage (fcompSets n₂ a al tl fo er cy cz).tail.tail.tail
        ((((fcT₁ ρ n₂ tl x).set ⟨.flt f, ⟨n₂ + 1⟩⟩ av).set ⟨.flt f, ⟨n₂ + 2⟩⟩ zv).set ⟨tl, ⟨n₂ + 3⟩⟩ zv')

end FCompound

/-- The facts about the types of a floating compound assignment the
lemmas use: the lowered types of the lvalue (`tl`, an integer type
other than `_Bool` or a floating type) and of the computation type (the
format `f`), the arithmetic, and `Typed`'s conversion kinds (C17
6.5.16.2p3: the usual arithmetic conversions to the computation type,
back as if by assignment). -/
structure FCompTy (T : Target) (es : Array EnumInfo) (k : ArithKind) (o : ArithOp) (l : Ast.Expr) (ct : QualType) (tc fc : ConvKind)
    (tl : Sty) (f : C.FFmt) (fo : FBin) : Prop where
  sl : styOf? es T l.ty.ty true = some tl
  sc : styOf? es T ct.ty true = some (.flt f)
  nbl : l.ty.ty ≠ .int .bool
  kind : C.arithFltOf T k = some f
  op : fbinOf o = some fo
  htc : tc = .usualArith
  hfc : fc = .assign
  slice : C.FltCompoundInSlice T es o k l.ty.ty ct.ty tc fc

theorem FCompTy.nbc {es : Array LeanCFrontend.Ast.EnumInfo} {T k o l ct tc fc tl f fo} (h : FCompTy T es k o l ct tc fc tl f fo) : ct.ty ≠ .int .bool := by
  obtain ⟨fk, hk, -⟩ := styOf_flt_inv h.sc
  rw [hk]; exact fun h => by cases h

/-- `FCompTy.sl` in the table of the unit's program (`C.Conv`'s). -/
theorem FCompTy.slP {L : C.Linked} {u : Nat} {k o l ct tc fc tl f fo} (h : FCompTy L.target (L.enums u) k o l ct tc fc tl f fo) :
    styOf? (L.prog u).enums L.target l.ty.ty true = some tl := by
  rw [prog_enums]; exact h.sl

/-- `FCompTy.sc` in the table of the unit's program. -/
theorem FCompTy.scP {L : C.Linked} {u : Nat} {k o l ct tc fc tl f fo} (h : FCompTy L.target (L.enums u) k o l ct tc fc tl f fo) :
    styOf? (L.prog u).enums L.target ct.ty true = some (.flt f) := by
  rw [prog_enums]; exact h.sc

theorem FCompTy.back {es : Array LeanCFrontend.Ast.EnumInfo} {T k o l ct tc fc tl f fo} (h : FCompTy T es k o l ct tc fc tl f fo) :
    C.fltBack fc l.ty.ty = .assign := by
  have hb := h.nbl
  rw [h.hfc]
  unfold C.fltBack
  split
  · rename_i he; exact absurd he hb
  · rfl

section FCompoundLemmas
variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₂ : Nat} {a : Expr .ptr} {al : Nat}
  {tl : Sty} {f : C.FFmt} {fo : FBin} {er : Expr (.flt f)} {cy cz : St} {yv x : C.Val}
  {o : ArithOp} {k : ArithKind} {l r : Ast.Expr} {ct : QualType} {tc fc : ConvKind} {fe : Bool} {ty : QualType}
  {p : C.Ptr} {f₁ f₂ : C.Footprint} {m m₁ : C.Mem} {b : C.BlockId} {off : Nat} {T : Target}

/-- The redex of a floating compound assignment. -/
abbrev fcompRedex (o : ArithOp) (k : ArithKind) (l r : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (fe : Bool)
    (ty : QualType) (p : C.Ptr) (f₁ : C.Footprint) (y : C.Val) (f₂ : C.Footprint) : C.RExpr :=
  .op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂]

/-- The address and the right operand keep their values in the stages. -/
theorem fcompStage_agree {ρ' : Cfg.Temps} {cs : List St}
    (h : FCompStage ρ n₂ a al tl fo er cy cz yv x cs ρ') : AgreeBelow n₂ ρ ρ' := by
  have h₀ : AgreeBelow n₂ ρ (fcT₁ ρ n₂ tl x) := agree_set (Nat.le_refl _) _
  cases h with
  | s₁ => exact h₀
  | s₂ => exact h₀.trans (agree_set (by omega) _)
  | s₃ => exact (h₀.trans (agree_set (by omega) _)).trans (agree_set (by omega) _)
  | s₄ => exact ((h₀.trans (agree_set (by omega) _)).trans (agree_set (by omega) _)).trans (agree_set (by omega) _)

/-- A floating compound assignment of the slice is no integer one: the
node's integer and floating rules do not overlap. -/
theorem fcomp_not_int {es : Array LeanCFrontend.Ast.EnumInfo} (hs : C.FltCompoundInSlice T es o k l.ty.ty ct.ty tc fc) {s : Bool} {w : Nat}
    (hk : C.arithIntOf k = some (s, w)) : False := by
  obtain ⟨-, ⟨_, _, -, -, hf⟩, -⟩ := hs
  cases k <;> simp [C.arithIntOf, C.arithFltOf] at hk hf

/-- **The lowered load of a floating compound assignment**: either the
operands' accesses conflict (with the read of the load), which is
undefined, or the load is the C load and the stages begin. -/
theorem fcompound_load {es : Array LeanCFrontend.Ast.EnumInfo} {ρ' : Cfg.Temps} (hT : L.target = T) (hE : L.enums A.unit = es) (hty : FCompTy T es k o l ct tc fc tl f fo)
    (hp : tl ≠ .ptr) (hal : C.alignOf T es l.ty.ty = some al) (hTe : ∀ e, l.ty.ty = .enum e → T = Target.x86_64_linux)
    (hv : l.ty.quals.volatile = false)
    (ha : a.eval G ρ = some (.ptr p)) (h : InstrStep G ρ (.load (⟨n₂⟩ : Temp tl) a al (readKind T es l.ty)) m ρ' m₁) :
    ∃ b off x, ρ' = fcT₁ ρ n₂ tl x ∧ C.accessOf T es l.ty = some (Cfg.chunkOf tl, al) ∧
      m.LoadV (Cfg.chunkOf tl) al p b off m₁ x ∧
      (C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf tl) l⟩ f₂ ∨
        C.RedWrong ⟨L, A⟩ (fcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m) := by
  cases h with
  | @load _ _ _ _ _ _ _ b off _ _ ha' hl =>
    rw [ha] at ha'; cases ha'
    have hacc := accessOf_styT hty.sl hty.nbl hp hal hTe
    replace hl := loadAt_readKind hacc hl
    refine ⟨_, _, _, rfl, hacc, hl, ?_⟩
    by_cases hnc : C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf tl) l⟩ f₂
    · exact .inl hnc
    · refine .inr (.inl ⟨⟨fun k hk => ?_, ?_⟩, ?_⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> rfl
      · subst hT hE
        exact ⟨hv, by rw [hacc]; rfl, .inr hty.slice⟩
      · subst hT hE
        refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) fun r' m' hr hnp => ?_
        cases hr with
        | defer => exact hnp _ _ rfl
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
        | compound _ _ _ _ _ hk' => exact fcomp_not_int hty.slice hk'
        | fcompound _ hacc' hnc' hl' =>
          rw [hacc] at hacc'; cases hacc'
          obtain ⟨rfl, rfl⟩ := loadV_resolve hl hl'
          exact hnc hnc'

/-- **An instruction of the stages but the store continues them.** -/
theorem fcompStage_step {ρ' ρ'' : Cfg.Temps} {cs cs' : List St} {i : Instr} {m'' : C.Mem}
    (hcy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) cy) (hcz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) cz)
    (hrd : ReadsBelow n₂ er) (hy : er.eval G ρ = some yv)
    (h : FCompStage ρ n₂ a al tl fo er cy cz yv x cs ρ') (hc : cs = .instr i :: cs') (hne : cs' ≠ [])
    (hs : InstrStep G ρ' i m₁ ρ'' m'') : m'' = m₁ ∧ FCompStage ρ n₂ a al tl fo er cy cz yv x cs' ρ'' := by
  have hag := fcompStage_agree h
  cases h with
  | s₁ =>
    simp only [fcompSets, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨rfl, av, hav, rfl⟩ := fltConvR_step hcy hs
    simp only [fcT₁, Cfg.Temps.set, ite_true] at hav
    exact ⟨rfl, .s₂ hav⟩
  | s₂ hav =>
    simp only [fcompSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | farith he₁ he₂ hfa =>
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he₁
      subst he₁
      rw [← eval_agree hag _ hrd, hy] at he₂; cases he₂
      exact ⟨rfl, .s₃ hav hfa⟩
  | s₃ hav hfa =>
    simp only [fcompSets, List.tail, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨rfl, zv', hz, rfl⟩ := fltConvR_step hcz hs
    simp only [Cfg.Temps.set, ite_true] at hz
    exact ⟨rfl, .s₄ hav hfa hz⟩
  | s₄ =>
    simp only [fcompSets, List.tail, List.cons.injEq] at hc
    exact absurd hc.2.symm hne

/-- What C's step from the load of `x` asks, in the lowered values. -/
theorem fcompTail_inv (hty : FCompTy L.target (L.enums A.unit) k o l ct tc fc tl f fo)
    (hcy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) cy) (hcz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) cz)
    {c : C.Chunk} (ht : FCompoundTail ⟨L, A⟩ o k l ct tc fc p yv f₁ f₂ c al b off m m₁ x) :
    ∃ av zv zv' m₄, LCv tl (.flt f) x av ∧ C.FltArith f o av yv zv ∧ LCv (.flt f) tl zv zv' ∧
      m₁.Store c al p zv' b off m₄ ∧ ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩ := by
  obtain ⟨m₂, av, f', zv, m₃, zv', m₄, hc₁, hk, hfa, hc₂, hst, hwc⟩ := ht
  rw [hty.htc] at hc₁
  rw [hty.back] at hc₂
  obtain ⟨rfl, hav⟩ := conv_lcv hcy hty.slP hty.scP hty.nbl hty.nbc (.inl rfl) hc₁
  obtain ⟨rfl, hzv⟩ := conv_lcv hcz hty.scP hty.slP hty.nbc hty.nbl (.inr rfl) hc₂
  rw [hty.kind] at hk; cases hk
  exact ⟨av, zv, zv', m₄, hav, hfa, hzv, hst, hwc⟩

/-- **An instruction of the stages with no step gives an undefined
execution of the C redex**, the one with the values the stages chose: no conversion back of the lowered result
(`RedUB.fcompoundBack`), or no completion of this result of the load
(`CombinedLoadUB`). -/
theorem fcompStage_stuck {ρ' : Cfg.Temps} {cs cs' : List St} {i : Instr}
    (hty : FCompTy L.target (L.enums A.unit) k o l ct tc fc tl f fo) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf tl, al))
    (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf tl) l⟩ f₂)
    (hl : m.LoadV (Cfg.chunkOf tl) al p b off m₁ x)
    (hcy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) cy) (hcz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) cz)
    (hrd : ReadsBelow n₂ er) (hy : er.eval G ρ = some yv) (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₂ a)
    (h : FCompStage ρ n₂ a al tl fo er cy cz yv x cs ρ') (hc : cs = .instr i :: cs')
    (hn : ¬ ∃ ρ'' m'', InstrStep G ρ' i m₁ ρ'' m'') (hnv : IR.NoVolHit m₁ b off (Cfg.chunkOf tl).size) :
    C.RedWrong ⟨L, A⟩ (fcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m := by
  have hag := fcompStage_agree h
  have hfo := fbinOf_op hty.op
  have hnt : ¬ FCompoundTail ⟨L, A⟩ o k l ct tc fc p yv f₁ f₂ (Cfg.chunkOf tl) al b off m m₁ x →
      C.RedWrong ⟨L, A⟩ (fcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m :=
    (combinedLoadUB ⟨L, A⟩).fcompound hw hpos hv hacc hty.slice hnc hl
  cases h with
  | s₁ =>
    simp only [fcompSets, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine hnt fun ht => ?_
    obtain ⟨av, _, _, _, hav, -⟩ := fcompTail_inv hty hcy hcz ht
    exact hn ⟨_, _, fltConvR_of_lcv (v := av) hcy (by simpa only [fcT₁, Cfg.Temps.set, ite_true] using hav)⟩
  | @s₂ av hav =>
    simp only [fcompSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine hnt fun ht => ?_
    obtain ⟨_, _, _, _, -, hfa, -⟩ := fcompTail_inv hty hcy hcz ht
    obtain ⟨-, hyf⟩ := fltArith_src hfa
    obtain ⟨zv, hz⟩ := fltArith_total (fltBinOp_of_fbin hty.op) (lcv_flt hav) hyf
    rw [← hfo] at hz
    refine hn ⟨_, _, .farith (by simp only [Expr.eval, Cfg.Temps.set, ite_true])
      (by rw [← eval_agree hag _ hrd]; exact hy) hz⟩
  | @s₃ av zv hav hfa =>
    simp only [fcompSets, List.tail, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    right
    rw [hfo] at hfa
    refine .fcompoundBack hty.slice hv hacc hl (lcv_conv hty.slP hty.scP hty.nbl hty.nbc
      (.inr ⟨hty.htc, f, rfl⟩) hav) hty.kind hfa ?_
    rintro ⟨m₃, z', hc₂⟩
    rw [hty.back] at hc₂
    obtain ⟨-, hzv⟩ := conv_lcv hcz hty.scP hty.slP hty.nbc hty.nbl (.inr rfl) hc₂
    exact hn ⟨_, _, fltConvR_of_lcv (v := z') hcz (by simpa only [Cfg.Temps.set, ite_true] using hzv)⟩
  | @s₄ av zv zv' hav hfa hzv =>
    simp only [fcompSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine hnt fun ht => ?_
    obtain ⟨_, _, _, m₄, -, -, -, hst, -⟩ := fcompTail_inv hty hcy hcz ht
    obtain ⟨bs, he⟩ := encode_lcv hzv
    obtain ⟨m₄', hst'⟩ := store_val hst he
    exact hn ⟨_, _, .store (by rw [← eval_agree hag _ hra]; exact ha)
      (by simp only [Expr.eval, Cfg.Temps.set, ite_true]) hst' hnv⟩

/-- **The lowered store of a floating compound assignment is the C
step**: in the memory before the combined step, the redex steps to the
stored value, with the memory after the lowered store; or it is
undefined. -/
theorem fcompStage_store {ρ' ρ'' : Cfg.Temps} {cs : List St} {i : Instr} {m₄ : C.Mem}
    (hty : FCompTy L.target (L.enums A.unit) k o l ct tc fc tl f fo) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (Cfg.chunkOf tl, al))
    (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf tl) l⟩ f₂)
    (hl : m.LoadV (Cfg.chunkOf tl) al p b off m₁ x)
    (hcy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) cy) (hcz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) cz)
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₂ a)
    (h : FCompStage ρ n₂ a al tl fo er cy cz yv x cs ρ') (hc : cs = [.instr i])
    (hs : InstrStep G ρ' i m₁ ρ'' m₄) :
    (ρ'' = ρ' ∧ ∃ v, ValR G ρ' v (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) ∧
      C.Red ⟨L, A⟩ (fcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m
        (.val v (f₁ ++ f₂ ++ [⟨false, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf tl) l⟩,
          ⟨true, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf tl) l⟩])) m₄) ∨
      C.RedWrong ⟨L, A⟩ (fcompRedex o k l r ct tc fc fe ty p f₁ yv f₂) m := by
  have hag := fcompStage_agree h
  cases h with
  | s₁ | s₂ | s₃ => simp [fcompSets] at hc
  | @s₄ av zv zv' hav hfa hzv =>
    simp only [fcompSets, List.tail, List.cons.injEq, and_true] at hc
    cases hc
    cases hs with
    | store hp he hst =>
      rw [← eval_agree hag _ hra, ha] at hp; cases hp
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he
      subst he
      by_cases ht : ∃ m₄', m₁.Store (Cfg.chunkOf tl) al p zv' b off m₄' ∧
          ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (Cfg.chunkOf tl) l⟩
      · obtain ⟨m₄', hs', hwc⟩ := ht
        obtain ⟨rfl, rfl⟩ := store_resolve hs' hst
        refine .inl ⟨rfl, zv', ⟨by simp [Expr.eval, Cfg.Temps.set], lcv_tyOK hzv⟩, ?_⟩
        have hc₁ := lcv_conv (P := L.prog A.unit) (m := m₁) hty.slP hty.scP hty.nbl hty.nbc (.inr ⟨hty.htc, f, rfl⟩) hav
        have hc₂ := lcv_conv (P := L.prog A.unit) (m := m₁) hty.scP hty.slP hty.nbc hty.nbl (.inl hty.back) hzv
        rw [fbinOf_op hty.op] at hfa
        exact C.Red.fcompound hv hacc hnc hl hc₁ hty.kind hfa hc₂ hst hwc
      · refine .inr ((combinedLoadUB ⟨L, A⟩).fcompound hw hpos hv hacc hty.slice hnc hl fun ht' => ?_)
        obtain ⟨_, _, _, m₄'', -, -, -, hst'', hwc⟩ := fcompTail_inv hty hcy hcz ht'
        obtain ⟨bs, hen⟩ := encode_lcv hzv
        obtain ⟨m₄', hs'⟩ := store_val hst'' hen
        exact ht ⟨m₄', hs', hwc⟩

end FCompoundLemmas

/-! ### Floating `++` and `--` -/

section FIncDec
variable (ρ : Cfg.Temps) (n₁ : Nat) (a : Expr .ptr) (al : Nat) (f : C.FFmt) (inc : Bool) (x : C.Val)

/-- The lowered instructions of a floating `++`/`--` after its load. -/
def fincSets : List St :=
  [.instr (.farith ⟨n₁ + 1⟩ (if inc then .add else .sub) (.temp (⟨n₁⟩ : Temp (.flt f))) (fltOneE f)),
    .instr (.store a (.temp (⟨n₁ + 1⟩ : Temp (.flt f))) al)]

/-- **The stages of a floating `++`/`--`** between the lowered load (of
`x`, from `ρ`) and the lowered store. -/
inductive FIncStage : List St → Cfg.Temps → Prop
  | s₁ : FIncStage (fincSets n₁ a al f inc) (ρ.set ⟨.flt f, ⟨n₁⟩⟩ x)
  | s₂ {r} : C.FltArith f (if inc then .add else .sub) x (C.fltOne f) r →
      FIncStage (fincSets n₁ a al f inc).tail ((ρ.set ⟨.flt f, ⟨n₁⟩⟩ x).set ⟨.flt f, ⟨n₁ + 1⟩⟩ r)

end FIncDec

section FIncDecLemmas
variable {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {n₁ : Nat} {a : Expr .ptr} {al : Nat}
  {f : C.FFmt} {x : C.Val} {pre inc : Bool} {l : Ast.Expr} {k : ArithKind} {ct ty : QualType} {fe : Bool}
  {p : C.Ptr} {fp : C.Footprint} {m m₁ : C.Mem} {b : C.BlockId} {off : Nat}

theorem fincStage_agree {ρ' : Cfg.Temps} {cs : List St} (h : FIncStage ρ n₁ a al f inc x cs ρ') :
    AgreeBelow n₁ ρ ρ' := by
  have h₀ : AgreeBelow n₁ ρ (ρ.set ⟨.flt f, ⟨n₁⟩⟩ x) := agree_set (Nat.le_refl _) _
  cases h with
  | s₁ => exact h₀
  | s₂ => exact h₀.trans (agree_set (by omega) _)

/-- **The `farith` of the stages continues them.** -/
theorem fincStage_step {ρ' ρ'' : Cfg.Temps} {cs cs' : List St} {i : Instr} {m'' : C.Mem}
    (h : FIncStage ρ n₁ a al f inc x cs ρ') (hc : cs = .instr i :: cs') (hne : cs' ≠ [])
    (hs : InstrStep G ρ' i m₁ ρ'' m'') : m'' = m₁ ∧ FIncStage ρ n₁ a al f inc x cs' ρ'' := by
  cases h with
  | s₁ =>
    simp only [fincSets, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hs with
    | farith he₁ he₂ hfa =>
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he₁
      subst he₁
      rw [fltOneE_eval, Option.some.injEq] at he₂
      subst he₂
      rw [fbin_incOp] at hfa
      exact ⟨rfl, .s₂ hfa⟩
  | s₂ =>
    simp only [fincSets, List.tail, List.cons.injEq] at hc
    exact absurd hc.2.symm hne

/-- What C's step from the load of `x` asks. -/
theorem fincTail_inv (hk : C.arithFltOf L.target k = some f) {c : C.Chunk}
    (ht : FIncDecTail ⟨L, A⟩ inc l k p fp c al b off m m₁ x) :
    ∃ r m₂, C.FltArith f (if inc then .add else .sub) x (C.fltOne f) r ∧ m₁.Store c al p r b off m₂ ∧
      ¬ C.WriteClash fp ⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩ := by
  obtain ⟨f', r, m₂, hk', hfa, hst, hwc⟩ := ht
  rw [hk] at hk'; cases hk'
  exact ⟨r, m₂, hfa, hst, hwc⟩

/-- **An instruction of the stages with no step**: this result of the
load has no completion, so C's redex with it is undefined
(`CombinedLoadUB`). -/
theorem fincStage_stuck {ρ' : Cfg.Temps} {cs cs' : List St} {i : Instr}
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (.flt f, al)) (hk : C.arithFltOf L.target k = some f)
    (hs : C.FltIncDecInSlice L.target k l.ty.ty ct.ty) (hl : m.LoadV (.flt f) al p b off m₁ x)
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₁ a)
    (h : FIncStage ρ n₁ a al f inc x cs ρ') (hc : cs = .instr i :: cs')
    (hn : ¬ ∃ ρ'' m'', InstrStep G ρ' i m₁ ρ'' m'') (hnv : IR.NoVolHit m₁ b off (C.Chunk.flt f).size) :
    C.RedWrong ⟨L, A⟩ (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m := by
  have hag := fincStage_agree h
  refine (combinedLoadUB ⟨L, A⟩).fincDec hw hpos hv hacc hs hl fun ht => ?_
  obtain ⟨r, m₂, hfa, hst, -⟩ := fincTail_inv hk ht
  cases h with
  | s₁ =>
    simp only [fincSets, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [← fbin_incOp] at hfa
    exact hn ⟨_, _, .farith (by simp only [Expr.eval, Cfg.Temps.set, ite_true]) (fltOneE_eval f) hfa⟩
  | @s₂ r' hfa' =>
    simp only [fincSets, List.tail, List.cons.injEq, Lc.Stmt.instr.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨bs, he⟩ := encode_fltArith hfa'
    obtain ⟨m₂', hst'⟩ := store_val hst he
    exact hn ⟨_, _, .store (by rw [← eval_agree hag _ hra]; exact ha)
      (by simp only [Expr.eval, Cfg.Temps.set, ite_true]) hst' hnv⟩

/-- **The lowered store of a floating `++`/`--` is the C step**, or the
redex is undefined. The value is the new one for a prefix operator, the
loaded one for a postfix one. -/
theorem fincStage_store {ρ' ρ'' : Cfg.Temps} {cs : List St} {i : Instr} {m₂ : C.Mem}
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf L.target (L.enums A.unit) l.ty = some (.flt f, al)) (hk : C.arithFltOf L.target k = some f)
    (hs : C.FltIncDecInSlice L.target k l.ty.ty ct.ty) (hl : m.LoadV (.flt f) al p b off m₁ x)
    (ha : a.eval G ρ = some (.ptr p)) (hra : ReadsBelow n₁ a)
    (h : FIncStage ρ n₁ a al f inc x cs ρ') (hc : cs = [.instr i]) (hst : InstrStep G ρ' i m₁ ρ'' m₂) :
    (ρ'' = ρ' ∧ ∃ v, ValR G ρ' v (some (if pre then ⟨.flt f, .temp ⟨n₁ + 1⟩⟩ else ⟨.flt f, .temp ⟨n₁⟩⟩)) ∧
      C.Red ⟨L, A⟩ (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m
        (.val v (fp ++ [⟨false, b, off, (C.Chunk.flt f).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (C.Chunk.flt f) l⟩,
          ⟨true, b, off, (C.Chunk.flt f).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (C.Chunk.flt f) l⟩])) m₂) ∨
      C.RedWrong ⟨L, A⟩ (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m := by
  have hag := fincStage_agree h
  cases h with
  | s₁ => simp [fincSets] at hc
  | @s₂ r hfa =>
    simp only [fincSets, List.tail, List.cons.injEq, and_true] at hc
    cases hc
    cases hst with
    | store hp he hst =>
      rw [← eval_agree hag _ hra, ha] at hp; cases hp
      simp only [Expr.eval, Cfg.Temps.set, ite_true, Option.some.injEq] at he
      subst he
      by_cases ht : ∃ m₂', m₁.Store (.flt f) al p r b off m₂' ∧
          ¬ C.WriteClash fp ⟨true, b, off, (C.Chunk.flt f).size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off (C.Chunk.flt f) l⟩
      · obtain ⟨m₂', hs', hwc⟩ := ht
        obtain ⟨rfl, rfl⟩ := store_resolve hs' hst
        refine .inl ⟨rfl, if pre then r else x, ?_, C.Red.fincDec hv hacc hk hl hfa hst hwc⟩
        cases pre
        · refine ⟨?_, loadV_tyOK (t := .flt f) hl⟩
          show (Expr.temp (⟨n₁⟩ : Temp (.flt f))).eval G _ = _
          rw [eval_temp_set_ne (by omega), eval_temp_set]; rfl
        · exact ⟨by simp [Expr.eval, Cfg.Temps.set], tyOK_fltArith hfa⟩
      · refine .inr ((combinedLoadUB ⟨L, A⟩).fincDec hw hpos hv hacc hs hl fun ht' => ?_)
        obtain ⟨r', m₂'', -, hst'', hwc⟩ := fincTail_inv hk ht'
        obtain ⟨bs, hen⟩ := encode_fltArith hfa
        obtain ⟨m₂', hs'⟩ := store_val hst'' hen
        exact ht ⟨m₂', hs', hwc⟩

end FIncDecLemmas

end VerifiedCC.Proof.Lower
