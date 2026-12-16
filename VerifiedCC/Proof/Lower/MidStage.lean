/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CombinedPtr
import VerifiedCC.Proof.Lower.MatchFull
import VerifiedCC.Proof.Lower.MemExt

/-!
# A combined redex between its lowered load and its lowered store

`compoundAssign`, `incDec`, `ptrCompoundAssign` and `ptrIncDec` load,
compute and store in one C step (`Combined.lean`, `CombinedPtr.lean`).
Between the lowered load and the lowered store C has not stepped: its
memory `m` is the one before the combined step, and its expression has
the redex, its operands values, at an evaluable position. `MidH` is the
redex in that state: the facts of the C load (in `m`, to `m₁`), the
stage (`CompStage`, `PtrStage`) of the code still to run `cs` and of the
lowered temporaries `ρ` (from the temporaries `ρ₀` at the load), and the
C memory of the stage equal to the lowered one `mL` but for `extDefs`.
`MidR` places it in an operand match: the rest of the expression is a
context of the match (`MCtx`, inlined).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.C.Mem

variable (G : Cfg.Ctx) (ρ₀ : Cfg.Temps) (m : C.Mem) in
/-- **A combined redex between its lowered load and store**: the redex
`h` (from temporary `n₀`), the lowered temporaries `ρ` and memory `mL`,
the code `cs` still to run of its own, its lowered result `r₀` and the
end `n₀'` of its temporaries. -/
inductive MidH : C.RExpr → Nat → Cfg.Temps → C.Mem → List St → Option AExpr → Nat → Prop
  | compound {op ak lv rv ct tc fc fe ty p f₁ y f₂ n₀ a al n₂ wl sl wc sc kl kc vr er b off m₁ x cs ρ mL} :
      CompTy Target.x86_64_linux ak lv ct tc fc wl wc sl sc kl kc → lv.ty.quals.volatile = false →
      C.accessOf Target.x86_64_linux lv.ty = some (Cfg.chunkOf (.int wl sl), al) →
      C.CompoundNoConflict f₁ ⟨false, b, off, (Cfg.chunkOf (.int wl sl)).size, false, false, C.lvRepr lv, C.touchKind (Cfg.chunkOf (.int wl sl)) lv⟩ f₂ →
      m.Load (Cfg.chunkOf (.int wl sl)) al p b off m₁ x →
      ArithR op ⟨.int wc sc, .temp ⟨n₂ + 1⟩⟩ vr ⟨.int wc sc, er⟩ → ReadsBelow n₂ vr.2 →
      vr.2.eval G ρ₀ = some (.int y) → a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₂ a → n₀ ≤ n₂ →
      CompStage G ρ₀ n₂ a al er x (wl := wl) (sl := sl) cs ρ → MemEq m₁ mL →
      MidH (compRedex op ak lv rv ct tc fc fe ty p f₁ y f₂) n₀ ρ mL cs (some ⟨.int wl sl, .temp ⟨n₂ + 3⟩⟩) (n₂ + 4)
  | incDec {pre inc lv ak ct fe ty p fp n₀ a al n₁ wl sl wc sc kl kc b off m₁ x cs ρ mL} :
      IncTy Target.x86_64_linux ak lv ct wl wc sl sc kl kc → lv.ty.quals.volatile = false →
      C.accessOf Target.x86_64_linux lv.ty = some (Cfg.chunkOf (.int wl sl), al) →
      m.Load (Cfg.chunkOf (.int wl sl)) al p b off m₁ x →
      a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₁ a → n₀ ≤ n₁ →
      CompStage G ρ₀ n₁ a al (incEr inc n₁ wc sc) x (wl := wl) (sl := sl) cs ρ → MemEq m₁ mL →
      MidH (incRedex pre inc lv ak ct fe ty p fp) n₀ ρ mL cs
        (some (if pre then ⟨.int wl sl, .temp ⟨n₁ + 3⟩⟩ else ⟨.int wl sl, .temp ⟨n₁⟩⟩)) (n₁ + 4)
  | ptrCompound {lv i sz sub ty p f₁ y f₂ n₀ a al n₂ b off m₁ x xr n₃ cs ρ mC mL} :
      lv.ty.quals.volatile = false → C.accessOf Target.x86_64_linux lv.ty = some (.ptr, al) →
      C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.lvRepr lv, .plain⟩ f₂ → m.Load .ptr al p b off m₁ x →
      a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₂ a → n₀ ≤ n₂ →
      PtrStage G ρ₀ n₂ a al sz x m₁ (if sub then -y else y) cs ρ mC → MemEq mC mL →
      (∃ pre, cs = pre ++ [.instr (.store a xr al)]) → ReadsBelow n₃ xr → n₀ ≤ n₃ →
      MidH (ptrCompRedex lv i sz sub ty p f₁ y f₂) n₀ ρ mL cs (some ⟨.ptr, xr⟩) n₃
  | ptrIncDec {pre inc lv sz ty p fp n₀ a al n₁ b off m₁ x cs ρ mC mL} :
      lv.ty.quals.volatile = false → C.accessOf Target.x86_64_linux lv.ty = some (.ptr, al) →
      m.Load .ptr al p b off m₁ x → a.eval G ρ₀ = some (.ptr p) → ReadsBelow n₁ a → n₀ ≤ n₁ →
      PtrStage G ρ₀ n₁ a al sz x m₁ (if inc then 1 else -1) cs ρ mC → MemEq mC mL →
      (∃ pre', cs = pre' ++ [.instr (.store a (.temp (⟨n₁ + 1⟩ : Temp .ptr)) al)]) →
      MidH (ptrIncRedex pre inc lv sz ty p fp) n₀ ρ mL cs
        (some ⟨.ptr, .temp (if pre then ⟨n₁ + 1⟩ else ⟨n₁⟩)⟩) (n₁ + 2)

/-- **An operand match with a combined redex between its lowered load
and store**: the redex at an evaluable position `K` of `e`, its own code
`cs` followed by `tail`, and the rest of `e` a context of the match (as
`MCtx`): a match of the redex's temporaries, in temporaries that agree
with `ρ₀` below `n₀` and in any memory, gives one of `e`. -/
def MidR (X : ECtx) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m mL : C.Mem) (e : C.RExpr) (n : Nat) (code : List St)
    (r : Option AExpr) (n' : Nat) : Prop :=
  ∃ K h ρ₀ n₀ cs r₀ n₀' tail, IsCtx K ∧ e = K h ∧ code = cs ++ tail ∧ MidH G ρ₀ m h n₀ ρ mL cs r₀ n₀' ∧
    ∀ ρ' m' k' c', MR X G ρ' m' k' n₀ c' r₀ n₀' → AgreeBelow n₀ ρ₀ ρ' → MR X G ρ' m' (K k') n (c' ++ tail) r n'

theorem compStage_head {G ρ n₂ a al wl sl wc sc} {er : Expr (.int wc sc)} {x cs ρ'}
    (h : CompStage G ρ n₂ a al er x (wl := wl) (sl := sl) cs ρ') :
    ∃ i rest, cs = .instr i :: rest ∧ Cfg.isCall i = false := by
  cases h <;> exact ⟨_, _, rfl, rfl⟩

theorem ptrStage_head {G ρ n a al sz x m₁ δ cs ρ' m'} (h : PtrStage G ρ n a al sz x m₁ δ cs ρ' m') :
    ∃ i rest, cs = .instr i :: rest ∧ Cfg.isCall i = false := by
  cases h <;> exact ⟨_, _, rfl, rfl⟩

theorem MidH.head {G ρ₀ m h n₀ ρ mL cs r₀ n₀'} (h : MidH G ρ₀ m h n₀ ρ mL cs r₀ n₀') :
    ∃ i rest, cs = .instr i :: rest ∧ Cfg.isCall i = false := by
  cases h with
  | compound _ _ _ _ _ _ _ _ _ _ _ hs => exact compStage_head hs
  | incDec _ _ _ _ _ _ _ hs => exact compStage_head hs
  | ptrCompound _ _ _ _ _ _ _ hs => exact ptrStage_head hs
  | ptrIncDec _ _ _ _ _ _ hs => exact ptrStage_head hs

theorem MidR.head {X G ρ m mL e n code r n'} (h : MidR X G ρ m mL e n code r n') :
    ∃ i rest, code = .instr i :: rest ∧ Cfg.isCall i = false := by
  obtain ⟨_, _, _, _, _, _, _, tail, _, _, rfl, hm, _⟩ := h
  obtain ⟨i, rest, rfl, hi⟩ := hm.head
  exact ⟨i, rest ++ tail, rfl, hi⟩

end VerifiedCC.Proof.Lower
