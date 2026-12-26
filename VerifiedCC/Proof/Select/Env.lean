/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Syms

/-!
# The environment and memory domains

`Mx` lets the environment allocate over the units' memory, which the flat
semantics forbids: an `Mx` environment step is a flat one or a flat
contract violation (`envOps_widen`, `envBadOps_widen`). Every memory
transformer of both semantics keeps the set of mapped bytes (`SameDom`),
so a stack mapped at the start stays mapped (`Mapped`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (EnvOps EnvBadOps EnvMem FrameMem writeBytes)

theorem envOps_widen {R W O : Nat → Prop} :
    ∀ {m : FMem} {ops : List C.EnvOp} {m' : FMem}, EnvOps R (fun _ => False) W m ops m' →
      EnvOps R O W m ops m' ∨ EnvBadOps R O W m ops := by
  intro m ops m' h
  induction h with
  | nil => exact .inl .nil
  | read hr hv _ ih => rcases ih with ih | ih; exact .inl (.read hr hv ih); exact .inr (.read hr hv ih)
  | write hr hw hm _ ih => rcases ih with ih | ih; exact .inl (.write hr hw hm ih); exact .inr (.write hr hw hm ih)
  | @alloc m m' a n ops hall _ ih =>
      by_cases ho : ∃ i, i < n ∧ O (a + i)
      · exact .inr (.allocBad ho)
      · have hall' : ∀ i, i < n → ¬ O (a + i) ∧ (m (a + i)).isSome := fun i hi =>
          ⟨fun h => ho ⟨i, hi, h⟩, (hall i hi).2⟩
        rcases ih with ih | ih; exact .inl (.alloc hall' ih); exact .inr (.alloc hall' ih)
  | free _ ih => rcases ih with ih | ih; exact .inl (.free ih); exact .inr (.free ih)
  | output _ ih => rcases ih with ih | ih; exact .inl (.output ih); exact .inr (.output ih)
  | input _ ih => rcases ih with ih | ih; exact .inl (.input ih); exact .inr (.input ih)

theorem envBadOps_widen {R W O : Nat → Prop} :
    ∀ {m : FMem} {ops : List C.EnvOp}, EnvBadOps R (fun _ => False) W m ops → EnvBadOps R O W m ops := by
  intro m ops h
  induction h with
  | readBad h => exact .readBad h
  | read hr hv _ ih => exact .read hr hv ih
  | writeBad h => exact .writeBad h
  | write hr hw hm _ ih => exact .write hr hw hm ih
  | allocBad h => obtain ⟨_, _, h⟩ := h; exact h.elim
  | @alloc m a n ops hall _ ih =>
      by_cases ho : ∃ i, i < n ∧ O (a + i)
      · exact .allocBad ho
      · exact .alloc (fun i hi => ⟨fun h => ho ⟨i, hi, h⟩, (hall i hi).2⟩) ih
  | free _ ih => exact .free ih
  | output _ ih => exact .output ih
  | input _ ih => exact .input ih

/-! ### Mapped bytes -/

/-- The same bytes are mapped. -/
def SameDom (m m' : FMem) : Prop := ∀ x, (m' x).isSome = (m x).isSome

theorem SameDom.refl (m : FMem) : SameDom m m := fun _ => rfl

theorem SameDom.trans {m₁ m₂ m₃ : FMem} (h₁ : SameDom m₁ m₂) (h₂ : SameDom m₂ m₃) : SameDom m₁ m₃ :=
  fun x => (h₂ x).trans (h₁ x)

theorem writeBytes_dom {m m' : FMem} {a : Nat} {bs : List (BitVec 8)} (h : writeBytes m a bs = some m') :
    SameDom m m' := by
  unfold writeBytes at h
  split at h
  · rename_i hall
    simp only [Option.some.injEq] at h
    subst h
    intro x
    simp only
    split
    · rename_i hx
      have hlt : x - a < bs.length := by omega
      have := List.all_eq_true.mp hall (x - a) (List.mem_range.mpr hlt)
      rw [show a + (x - a) = x by omega] at this
      simp [List.getElem?_eq_getElem hlt, this]
    · rfl
  · cases h

theorem envMem_dom {lo sp : Nat} {m m' : FMem} (h : EnvMem lo sp m m') : SameDom m m' := by
  intro x
  by_cases hx : lo ≤ x ∧ x < sp
  · exact (h x).1 hx
  · rw [(h x).2 hx]

theorem frameMem_dom {lo hi : Nat} {m m' : FMem} (h : FrameMem lo hi m m') : SameDom m m' := by
  intro x
  by_cases hx : lo ≤ x ∧ x < hi
  · exact (h x).1 hx
  · rw [(h x).2 hx]

theorem envOps_dom {R O W : Nat → Prop} {m : FMem} {ops : List C.EnvOp} {m' : FMem}
    (h : EnvOps R O W m ops m') : SameDom m m' := by
  induction h with
  | nil => exact .refl _
  | read _ _ _ ih => exact ih
  | write _ _ hm _ ih => exact (writeBytes_dom hm).trans ih
  | alloc _ _ ih => exact ih
  | free _ ih => exact ih
  | output _ ih => exact ih
  | input _ ih => exact ih

/-- The stack's bytes are mapped. -/
def Mapped (FL : FlatLayout) (m : FMem) : Prop := ∀ x, FL.stackLo ≤ x → x < FL.top → (m x).isSome

theorem Mapped.dom {FL : FlatLayout} {m m' : FMem} (h : Mapped FL m) (hd : SameDom m m') : Mapped FL m' :=
  fun x h1 h2 => (hd x).trans (h x h1 h2)

theorem storeBytes_dom {R W : Nat → Bool} {m m' : FMem} {a : Nat} {bs : List (BitVec 8)}
    (h : Cfg.storeBytes R W m a bs = some m') : SameDom m m' := by
  unfold Cfg.storeBytes at h
  split at h
  · cases h
  · exact writeBytes_dom h

theorem copyPieces_dom {R W : Nat → Bool} {d s : BitVec 64} {k : Nat} :
    ∀ (o q : Nat) {m m' : FMem}, Cfg.copyPieces R W d s k o q m = some m' → SameDom m m'
  | _, 0, _, _, h => by simp only [Cfg.copyPieces, Option.some.injEq] at h; subst h; exact .refl _
  | o, q + 1, _, _, h => by
    simp only [Cfg.copyPieces, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, hst, h⟩ := h
    exact (storeBytes_dom hst).trans (copyPieces_dom (o + k) q h)

theorem copyBytes_dom {R W : Nat → Bool} {d s : BitVec 64} {n : Nat} {m m' : FMem}
    (h : Cfg.copyBytes R W d s n m = some m') : SameDom m m' := by
  simp only [Cfg.copyBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, h₁, h₂⟩ := h
  exact (copyPieces_dom _ _ h₁).trans (copyPieces_dom _ _ h₂)

theorem zeroBytes_dom {R W : Nat → Bool} {d : BitVec 64} :
    ∀ {pad : List Nat} {m m' : FMem}, Cfg.zeroBytes R W d pad m = some m' → SameDom m m'
  | [], _, _, h => by cases h; exact .refl _
  | _ :: _, _, _, h => by
    simp only [Cfg.zeroBytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h₁, h₂⟩ := h
    exact (storeBytes_dom h₁).trans (zeroBytes_dom h₂)

theorem instr_dom {FL : FlatLayout} {fa : Cfg.FAct} {R W : Nat → Bool} {m m' : FMem} {i : IR.Instr}
    {temps : FTemps} (h : fa.instr FL R W m i = some (temps, m')) : SameDom m m' := by
  cases i <;> simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
  case store =>
    obtain ⟨_, _, _, _, m₁, hm, -, rfl⟩ := h
    exact storeBytes_dom hm
  case init =>
    obtain ⟨_, _, _, _, m₁, hm, -, rfl⟩ := h
    exact storeBytes_dom hm
  case ptrDiff =>
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact .refl _
  case ptrDiffDyn =>
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact .refl _
  case ptrAddDyn =>
    obtain ⟨_, _, _, _, _, _, -, rfl⟩ := h; exact .refl _
  case call => cases h
  case copy =>
    obtain ⟨_, _, _, _, m₁, hm, m₂, hz, -, rfl⟩ := h
    exact (copyBytes_dom hm).trans (zeroBytes_dom hz)
  case vaStart =>
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨m₁, hm, -, rfl⟩ := h
      exact storeBytes_dom hm
    · cases h
  case vaEnd =>
    obtain ⟨-, rfl⟩ := h; exact .refl _
  case astore =>
    obtain ⟨_, _, _, _, m₁, hm, -, rfl⟩ := h
    exact storeBytes_dom hm
  case armw =>
    obtain ⟨_, _, _, _, _, _, m₁, hm, -, rfl⟩ := h
    exact storeBytes_dom hm
  case afence | asfence =>
    obtain ⟨-, rfl⟩ := h; exact .refl _
  case bfstore =>
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, m₁, hm, -, rfl⟩ := h
      exact storeBytes_dom hm
    · cases h
  case bfload =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, -, rfl⟩ := h
      exact .refl _
    · cases h
  case vaCopy =>
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, -, m₁, hm, -, rfl⟩ := h
      exact storeBytes_dom hm
    · cases h
  case vaArg =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, _, m₁, hm₁, m₂, hm₂, -, rfl⟩ := h
      exact (storeBytes_dom hm₁).trans (storeBytes_dom hm₂)
    · cases h
  all_goals
    first
    | (cases h; done)
    | (obtain ⟨_, _, _, _, -, rfl⟩ := h; exact .refl _)
    | (obtain ⟨_, _, -, rfl⟩ := h; exact .refl _)
    | (obtain ⟨_, _, _, _, -, rfl⟩ := h; exact .refl _)

end VerifiedCC.Backend.X64.Select
