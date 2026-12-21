/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEntry
import VerifiedCC.Proof.Emit.VaLayout

/-!
# A variadic callee's trailing arguments

The facts the call of a variadic function of the units needs
(`SimCall.entry_va`): the named arguments are a prefix of the call's
(`intArgs_take`, `abiArgs_take`), each trailing argument's INTEGER and
SSE counts before it (`count_take_add`), and the bytes of an argument's
low bits (`extract_of_low`, `bytesOf_low`).
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

theorem va_some {f : Mx.Func} {a : Assignment} {p : Bool} (h : f.va.isSome = true) :
    ∃ r, (Frame.ofFunc f a p).va = some r := by
  have hr : (Frame.ofFunc f a p).va =
      if f.va.isSome then some (vaEnd f (layoutSlots (slotStart p) f.slots).2) else none := rfl
  rw [hr, if_pos h]; exact ⟨_, rfl⟩

/-! ## Bytes of low bits -/

/-- Two numbers of the same low `w` bits have the same bytes below `w`. -/
theorem extract_of_low {w : Bits} {X v : BitVec 64} (h : Mx.low w X = Mx.low w v) {i : Nat}
    (hi : 8 * i + 8 ≤ w.n) : X.extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := congrArg (fun y => y.getLsbD (8 * i + j)) h
  simp only [Mx.low, BitVec.getLsbD_setWidth] at this
  have hlt : 8 * i + j < w.n := by omega
  simp only [hlt, decide_true, Bool.true_and] at this
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  exact this

/-- The bytes of a value's low `w` bits are its own below `w`. -/
theorem bytesOf_low (w : Bits) (V : BitVec 64) {i : Nat} (hi : i < w.n / 8) :
    (Bridge.Flat.bytesOf (Mx.low w V) (w.n / 8))[i]? = some (V.extractLsb' (8 * i) 8) := by
  simp only [Bridge.Flat.bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : 8 * i + j < w.n := by have := Nat.div_mul_le_self w.n 8; omega
  simp [Mx.low, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj, this]

theorem isSseV_abiOf (fl : Bool) (w : Bits) (x : BitVec w.n) : isSseV (Mx.abiOf fl w x) = fl := by
  cases fl <;> rfl

theorem abiVaBytes_abiOf (fl : Bool) (w : Bits) (x : BitVec w.n) :
    Cfg.abiVaBytes (Mx.abiOf fl w x) = Bridge.Flat.bytesOf x (w.n / 8) := by
  cases fl <;> rfl

/-! ## The named arguments, a prefix of the call's -/

theorem abiArgs_take (ρ : Mx.Regs) (args : List Mx.Arg) (n : Nat) :
    Mx.abiArgs ρ (args.take n) = (Mx.abiArgs ρ args).take n := by
  simp only [Mx.abiArgs, List.map_take]

theorem abiArgs_drop (ρ : Mx.Regs) (args : List Mx.Arg) (n : Nat) :
    Mx.abiArgs ρ (args.drop n) = (Mx.abiArgs ρ args).drop n := by
  simp only [Mx.abiArgs, List.map_drop]

theorem getElem?_of_prefix {α : Type _} {l₁ l₂ : List α} (h : l₁ <+: l₂) {i : Nat} {x : α}
    (hx : l₁[i]? = some x) : l₂[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx

theorem mem_zip_of_prefix {α β : Type _} {l₁ l₂ : List α} (h : l₁ <+: l₂) (l : List β) {q : α × β}
    (hq : q ∈ l₁.zip l) : q ∈ l₂.zip l := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  rw [List.getElem?_zip_eq_some] at hi
  refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
  rw [List.getElem?_zip_eq_some]
  exact ⟨getElem?_of_prefix h hi.1, hi.2⟩

theorem intArgs_take (args : List Mx.Arg) (n : Nat) : intArgs (args.take n) <+: intArgs args :=
  (List.take_prefix n args).filter _

theorem sseArgs_take (args : List Mx.Arg) (n : Nat) : sseArgs (args.take n) <+: sseArgs args :=
  (List.take_prefix n args).filter _

/-- A trailing argument's count of arguments of a class before it, in
the whole call. -/
theorem count_take_add (l : List Bool) (n i : Nat) (b : Bool) :
    (l.take (n + i)).count b = (l.take n).count b + ((l.drop n).take i).count b := by
  rw [List.take_add, List.count_append]

theorem countP_abiArgs_cls (ρ : Mx.Regs) : ∀ (l : List Mx.Arg),
    (Mx.abiArgs ρ l).countP (fun v => !isSseV v) = (l.map (·.flt)).count false ∧
    (Mx.abiArgs ρ l).countP isSseV = (l.map (·.flt)).count true
  | [] => ⟨rfl, rfl⟩
  | x :: l => by
    obtain ⟨h1, h2⟩ := countP_abiArgs_cls ρ l
    simp only [Mx.abiArgs, List.map_cons, List.countP_cons, List.count_cons, isSseV_abiOf] at h1 h2 ⊢
    rw [h1, h2]; cases x.flt <;> simp

theorem countP_abiArgs_take (ρ : Mx.Regs) (args : List Mx.Arg) (i : Nat) :
    ((Mx.abiArgs ρ args).take i).countP (fun v => !isSseV v) = ((args.map (·.flt)).take i).count false ∧
    ((Mx.abiArgs ρ args).take i).countP isSseV = ((args.map (·.flt)).take i).count true := by
  rw [← abiArgs_take, ← List.map_take]; exact countP_abiArgs_cls ρ _

theorem count_flt (l : List Mx.Arg) :
    (l.map (·.flt)).count false = (intArgs l).length ∧ (l.map (·.flt)).count true = (sseArgs l).length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    simp only [List.map_cons, List.count_cons, intArgs, sseArgs, List.filter_cons] at ih ⊢
    cases hx : x.flt <;> simp [ih.1, ih.2]

end VerifiedCC.Proof.Emit
