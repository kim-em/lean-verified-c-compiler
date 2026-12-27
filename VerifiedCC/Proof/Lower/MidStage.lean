/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CombinedPtr
import VerifiedCC.Proof.Lower.CombinedFlt
import VerifiedCC.Proof.Lower.MatchFull
import VerifiedCC.Proof.Lower.MemExt
import VerifiedCC.Proof.Lower.BfStage

/-!
# A combined redex between its lowered load and its lowered store

`compoundAssign`, `incDec`, `ptrCompoundAssign` and `ptrIncDec` load,
compute and store in one C step (`Combined.lean`, `CombinedPtr.lean`,
and for the floating ones `CombinedFlt.lean`).
Between the lowered load and the lowered store C has not stepped: its
memory `m` is the one before the combined step, and its expression has
the redex, its operands values, at an evaluable position. `MidH` is the
redex in that state: the facts of the C load (in `m`, to `m₁`), the
stage (`CompStage`, `PtrStage`; with the floats slice also `FCompStage`,
`FIncStage`) of the code still to run `code` and of the
lowered temporaries `ρ` (from the temporaries `ρ₀` at the load), and the
C memory of the stage equal to the lowered one `mL` but for `extCalls`.
`MidR` places it in an operand match: the rest of the expression is a
context of the match (`MCtx`, inlined). Both are indexed by the flag
(`MidHAt`, `MidRAt`), the floating redexes (`Red.fcompound`,
`Red.fincDec`) at `true` only; `MidH` and `MidR` are the instances
without it. A bit-field compound assignment in an integer computation
type (`Red.bfCompound`; the floating one is BF-7's) or `++`/`--` between
its lowered `bfload` and `bfstore` is `MidHAt.bf`, carrying `BfMidH`
(`BfStage`, BF-4b-iii-c-2), at either flag; for it `MidHAt` takes the
units' structures and unions `cs` besides their enumerations `es`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.C.Mem

variable (G : Cfg.Ctx) (ρ₀ : Cfg.Temps) (m : C.Mem) in
/-- **A combined redex between its lowered load and store**: the redex
`h` (from temporary `n₀`), the lowered temporaries `ρ` and memory `mL`,
the code `code` still to run of its own, its lowered result `r₀` and the
end `n₀'` of its temporaries; `es` and `cs` are the units' enumerations
and structures and unions. -/
inductive MidHAt (es : Array EnumInfo) (cs : Array Composite) : Bool → C.RExpr → Nat → Cfg.Temps → C.Mem → List St → Option AExpr → Nat → Prop
  | compound {fl op ak lv rv ct tc fc fe ty p f₁ y f₂ n₀ a al n₂ wl sl wc sc kl kc vr er b off m₁ x code ρ mL} :
      CompTy Target.x86_64_linux es ak lv ct tc fc wl wc sl sc kl kc → lv.ty.quals.volatile = false →
      C.accessOf Target.x86_64_linux es lv.ty = some (Cfg.chunkOf (.int wl sl), al) →
      C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.MemberRepr m b off lv, C.touchKindAt m b off (Cfg.chunkOf (.int wl sl)) lv⟩ f₂ →
      m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ → ReadsBelow n₂ vr.2 →
      vr.2.eval G ρ₀ = some (.int y) → a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₂ a → n₀ ≤ n₂ →
      CompStage G ρ₀ n₂ a al er x (wl := wl) (sl := sl) code ρ → MemEq m₁ mL →
      MidHAt es cs fl (compRedex op ak lv rv ct tc fc fe ty p f₁ y f₂) n₀ ρ mL code (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | incDec {fl pre inc lv ak ct fe ty p fp n₀ a al n₁ wl sl wc sc kl kc b off m₁ x code ρ mL} :
      IncTy Target.x86_64_linux es ak lv ct wl wc sl sc kl kc → lv.ty.quals.volatile = false →
      C.accessOf Target.x86_64_linux es lv.ty = some (Cfg.chunkOf (.int wl sl), al) →
      m.LoadV (Cfg.chunkOf (.int wl sl)) al p b off m₁ x →
      a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₁ a → n₀ ≤ n₁ →
      CompStage G ρ₀ n₁ a al (incEr inc n₁ wc sc) x (wl := wl) (sl := sl) code ρ → MemEq m₁ mL →
      MidHAt es cs fl (incRedex pre inc lv ak ct fe ty p fp) n₀ ρ mL code
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrCompound {fl lv i sz sub ty p f₁ y f₂ n₀ a al n₂ b off m₁ x xr n₃ code ρ mC mL} :
      lv.ty.quals.volatile = false → C.accessOf Target.x86_64_linux es lv.ty = some (.ptr, al) →
      C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off lv, C.touchKindAt m b off .ptr lv⟩ f₂ → m.LoadV .ptr al p b off m₁ x →
      a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₂ a → n₀ ≤ n₂ →
      PtrStage G ρ₀ n₂ a al sz x m₁ (if sub then -y else y) code ρ mC → MemEq mC mL →
      (∃ pre, code = pre ++ [.instr (.store a xr al)]) → ReadsBelow n₃ xr → n₀ ≤ n₃ →
      MidHAt es cs fl (ptrCompRedex lv i sz sub ty p f₁ y f₂) n₀ ρ mL code (some ⟨.ptr, xr⟩) n₃
  | ptrIncDec {fl pre inc lv sz ty p fp n₀ a al n₁ b off m₁ x code ρ mC mL} :
      lv.ty.quals.volatile = false → C.accessOf Target.x86_64_linux es lv.ty = some (.ptr, al) →
      m.LoadV .ptr al p b off m₁ x → a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₁ a → n₀ ≤ n₁ →
      PtrStage G ρ₀ n₁ a al sz x m₁ (if inc then 1 else -1) code ρ mC → MemEq mC mL →
      (∃ pre', code = pre' ++ [.instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)]) →
      MidHAt es cs fl (ptrIncRedex pre inc lv sz ty p fp) n₀ ρ mL code
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)
  /-- A floating compound assignment (`Red.fcompound`), with the floats
  slice (`fl = true`): the right operand's value `yv`, of the lowered
  `er`, and the conversions `cy` to the computation type and `cz` back. -/
  | fcompound {op ak lv rv ct tc fc fe ty p f₁ yv f₂ n₀ a al n₂ tl f fo} {er : Expr (.flt f)}
      {cy cz b off m₁ x code ρ mL} :
      FCompTy Target.x86_64_linux es ak op lv ct tc fc tl f fo → lv.ty.quals.volatile = false →
      C.accessOf Target.x86_64_linux es lv.ty = some (Cfg.chunkOf tl, al) →
      C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf tl).size, false, false, C.MemberRepr m b off lv, C.touchKindAt m b off (Cfg.chunkOf tl) lv⟩ f₂ →
      m.LoadV (Cfg.chunkOf tl) al p b off m₁ x →
      FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) cy → FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) cz →
      ReadsBelow n₂ er → er.eval G ρ₀ = some yv → a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₂ a → n₀ ≤ n₂ →
      FCompStage ρ₀ n₂ a al tl fo er cy cz yv x code ρ → MemEq m₁ mL →
      MidHAt es cs true (fcompRedex op ak lv rv ct tc fc fe ty p f₁ yv f₂) n₀ ρ mL code (some ⟨tl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  /-- A floating `++`/`--` (`Red.fincDec`), with the floats slice. -/
  | fincDec {pre inc lv ak ct fe ty p fp n₀ a al n₁ f b off m₁ x code ρ mL} :
      lv.ty.quals.volatile = false → C.accessOf Target.x86_64_linux es lv.ty = some (.flt f, al) →
      C.arithFltOf Target.x86_64_linux ak = some f → C.FltIncDecInSlice Target.x86_64_linux ak lv.ty.ty ct.ty →
      m.LoadV (.flt f) al p b off m₁ x → a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₁ a → n₀ ≤ n₁ →
      FIncStage ρ₀ n₁ a al f inc x code ρ → MemEq m₁ mL →
      MidHAt es cs true (.op (.incDec pre inc lv ak ct fe) ty [.loc p fp]) n₀ ρ mL code
        (some (if pre then ⟨.flt f, .temp ⟨n₁ + 1⟩⟩ else ⟨.flt f, .temp ⟨n₁⟩⟩)) (n₁ + 2)
  /-- A bit-field compound assignment or `++`/`--` (`Red.bfCompound`,
  `Red.bfIncDec`) between its lowered `bfload` and `bfstore`
  (BF-4b-iii-c-2), at either flag: its state `BfMidH`, with the facts of
  the target, the enumerations `es` and the structures and unions `cs`. -/
  | bf {fl h n₀ ρ mL code r₀ n₀'} :
      BfMidH G ρ₀ m Target.x86_64_linux es cs h n₀ ρ mL code r₀ n₀' → MidHAt es cs fl h n₀ ρ mL code r₀ n₀'

/-- A combined redex between its lowered load and store, without the
floats slice. -/
abbrev MidH (G : Cfg.Ctx) (ρ₀ : Cfg.Temps) (m : C.Mem) (es : Array EnumInfo) (cs : Array Composite) :=
  MidHAt G ρ₀ m es cs false

/-- **An operand match with a combined redex between its lowered load
and store**: the redex at an evaluable position `K` of `e`, its own code
`cs` followed by `tail`, and the rest of `e` a context of the match (as
`MCtx`): a match of the redex's temporaries, in temporaries that agree
with `ρ₀` below `n₀` and in any memory, gives one of `e`. -/
def MidRAt (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m mL : C.Mem) (fl : Bool) (e : C.RExpr) (n : Nat)
    (code : List St) (r : Option AExpr) (n' : Nat) : Prop :=
  ∃ K h ρ₀ n₀ cs r₀ n₀' tail, IsCtx K ∧ e = K h ∧ code = cs ++ tail ∧ MidHAt G ρ₀ m X.P.enums X.P.composites fl h n₀ ρ mL cs r₀ n₀' ∧
    ∀ ρ' m' k' c', MRAt X G ρ' m' fl k' n₀ c' r₀ n₀' → AgreeBelow n₀ ρ₀ ρ' →
      MRAt X G ρ' m' fl (K k') n (c' ++ tail) r n'

/-- `MidRAt` without the floats slice. -/
abbrev MidR (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m mL : C.Mem) := MidRAt X G ρ m mL false

theorem compStage_head {G ρ n₂ a al wl sl wc sc} {er : Expr (.int wc sc)} {x cs ρ'}
    (h : CompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') :
    ∃ i rest, cs = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false := by
  cases h <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ptrStage_head {G ρ n a al sz x m₁ δ cs ρ' m'} (h : PtrStage G ρ n a al sz x m₁ δ cs ρ' m') :
    ∃ i rest, cs = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false := by
  cases h <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem fcompStage_head {ρ n₂ a al tl f fo cy cz yv x cs ρ'} {er : Expr (.flt f)}
    (hcy : FltConvR ⟨tl, .temp ⟨n₂⟩⟩ (.flt f) (n₂ + 1) cy) (hcz : FltConvR ⟨.flt f, .temp ⟨n₂ + 2⟩⟩ tl (n₂ + 3) cz)
    (h : FCompStage ρ n₂ a al tl fo er cy cz yv x cs ρ') :
    ∃ i rest, cs = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false := by
  cases h <;> cases hcy <;> cases hcz <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem fincStage_head {ρ n₁ a al f inc x cs ρ'} (h : FIncStage ρ n₁ a al f inc x cs ρ') :
    ∃ i rest, cs = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false := by
  cases h <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem MidHAt.head {fl G ρ₀ m es cs h n₀ ρ mL code r₀ n₀'} (h : MidHAt G ρ₀ m es cs fl h n₀ ρ mL code r₀ n₀') :
    ∃ i rest, code = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false := by
  cases h with
  | bf h => exact h.head
  | compound _ _ _ _ _ _ _ _ _ _ _ hs => exact compStage_head hs
  | incDec _ _ _ _ _ _ _ hs => exact compStage_head hs
  | ptrCompound _ _ _ _ _ _ _ hs => exact ptrStage_head hs
  | ptrIncDec _ _ _ _ _ _ hs => exact ptrStage_head hs
  | fcompound _ _ _ _ _ hcy hcz _ _ _ _ _ hs => exact fcompStage_head hcy hcz hs
  | fincDec _ _ _ _ _ _ _ _ hs => exact fincStage_head hs

theorem MidRAt.head {fl X G ρ m mL e n code r n'} (h : MidRAt X G ρ m mL fl e n code r n') :
    ∃ i rest, code = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false := by
  obtain ⟨_, _, _, _, _, _, _, tail, _, _, rfl, hm, _⟩ := h
  obtain ⟨i, rest, rfl, hi, hv, hva⟩ := hm.head
  exact ⟨i, rest ++ tail, rfl, hi, hv, hva⟩

/-- The head instruction of a combined stage is no atomic operation. -/
theorem MidHAt.head_nonAtomic {fl G ρ₀ m es cs h n₀ ρ mL code r₀ n₀'} (h : MidHAt G ρ₀ m es cs fl h n₀ ρ mL code r₀ n₀')
    {i : Instr} {rest : List St} (he : code = .instr i :: rest) : i.isAtomic = false := by
  cases h with
  | bf h => exact h.head_nonAtomic he
  | compound _ _ _ _ _ _ _ _ _ _ _ hs => cases hs <;> cases he <;> rfl
  | incDec _ _ _ _ _ _ _ hs => cases hs <;> cases he <;> rfl
  | ptrCompound _ _ _ _ _ _ _ hs => cases hs <;> cases he <;> rfl
  | ptrIncDec _ _ _ _ _ _ hs => cases hs <;> cases he <;> rfl
  | fcompound _ _ _ _ _ hcy hcz _ _ _ _ _ hs => cases hs <;> cases hcy <;> cases hcz <;> cases he <;> rfl
  | fincDec _ _ _ _ _ _ _ _ hs => cases hs <;> cases he <;> rfl

end VerifiedCC.Proof.Lower
