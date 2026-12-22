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

theorem countP_isFlt (ts : List Sty) :
    ts.countP (fun t => !t.isFlt) = (ts.map Sty.isFlt).count false ∧
    ts.countP Sty.isFlt = (ts.map Sty.isFlt).count true := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    simp only [List.map_cons, List.countP_cons, List.count_cons, ih.1, ih.2]
    cases t.isFlt <;> simp

/-- **The layout of a variadic callee's trailing arguments**: with its
offsets those past the named parameters `ts` (`vaFixedOk`), whose classes
are the named arguments' (`args.take n`), the places counted from the
named arguments (`vaPlaces`), and the overflow area the eightbytes of the
INTEGER arguments past the sixth (at least one byte). -/
theorem va_layout {ρ : Mx.Regs} {args : List Mx.Arg} {n : Nat} {ts : List Sty} {gp fp o : Nat}
    (hts : ts.map Sty.isFlt = (args.map (·.flt)).take n) (hS : (sseArgs args).length ≤ 8)
    (hfix : (gp, fp, o) = fvaFix 0 C.vaGpEnd 0 ts) :
    (Cfg.avaLayout gp fp o ((Mx.abiArgs ρ args).drop n)).1 =
        vaPlaces (((args.map (·.flt)).take n).count false) (((args.map (·.flt)).take n).count true)
          ((Mx.abiArgs ρ args).drop n) ∧
      Cfg.avaSize (some (gp, fp, o)) ((Mx.abiArgs ρ args).drop n) = max (8 * ((intArgs args).length - 6)) 1 := by
  obtain ⟨cK, cJ⟩ := countP_isFlt ts
  rw [hts] at cK cJ
  obtain ⟨tK, tJ⟩ := count_flt args
  obtain ⟨rK, rJ⟩ := countP_abiArgs_cls ρ (args.drop n)
  rw [abiArgs_drop, List.map_drop] at rK rJ
  have eK := List.count_append (l₁ := (args.map (·.flt)).take n) (l₂ := (args.map (·.flt)).drop n) (a := false)
  have eJ := List.count_append (l₁ := (args.map (·.flt)).take n) (l₂ := (args.map (·.flt)).drop n) (a := true)
  rw [List.take_append_drop] at eK eJ
  have h8 : ts.countP Sty.isFlt ≤ 8 := by omega
  rw [fvaFix_zero ts h8, cK, cJ] at hfix
  simp only [Prod.mk.injEq] at hfix
  obtain ⟨rfl, rfl, rfl⟩ := hfix
  have hL := avaLayout_eq ((Mx.abiArgs ρ args).drop n) (((args.map (·.flt)).take n).count false)
    (((args.map (·.flt)).take n).count true) (by omega)
  refine ⟨by rw [hL], ?_⟩
  simp only [Cfg.avaSize, hL]
  omega

/-! ## The trailing arguments' slots -/

theorem argRegs_get_of_lt {K : Nat} (h : K < 6) : ∃ R, Backend.X64.argRegs[K]? = some R :=
  ⟨_, List.getElem?_eq_getElem (by simp [Backend.X64.argRegs]; omega)⟩

theorem xmmRegs_get_of_lt {J : Nat} (h : J < 8) : ∃ x, xmmRegs[J]? = some x :=
  ⟨_, List.getElem?_eq_getElem (by simp [xmmRegs]; omega)⟩

/-- **Each trailing argument's bytes are where the layout places it**
(`Cfg.FVaSlotIn`): the register save area `rb` holding each INTEGER
argument register's eight bytes at `8 i` and each `%xmm`j's low eight at
`48 + 16 j` (`gv`, `xv`: the registers at the call), the overflow area
`ob` each stack argument's eightbyte at `8 j` (as `stackArgs` stores it),
the places counted from the named arguments `args.take n`
(`vaPlaces_getElem?`). -/
theorem va_slots {ρ : Mx.Regs} {args : List Mx.Arg} {n : Nat} {rb ob : List (BitVec 8)}
    {gv : Reg64 → BitVec 64} {xv : RegMm → BitVec 64}
    (hS : (sseArgs args).length ≤ 8)
    (hlow : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs, Mx.low q.1.w (gv q.2) = Mx.low q.1.w (ρ q.1.reg))
    (hxlow : ∀ q ∈ (sseArgs args).zip xmmRegs, xv q.2 = ρ q.1.reg)
    (hR : ∀ i R, Backend.X64.argRegs[i]? = some R → ∀ i' < 8,
      rb[8 * i + i']? = some ((gv R).extractLsb' (8 * i') 8))
    (hX : ∀ j x, xmmRegs[j]? = some x → ∀ i' < 8, rb[48 + 16 * j + i']? = some ((xv x).extractLsb' (8 * i') 8))
    (hO : ∀ j y, ((intArgs args).drop 6)[j]? = some y → ∃ X, Mx.low y.w X = Mx.low y.w (ρ y.reg) ∧
      ∀ i' < 8, ob[8 * j + i']? = some (X.extractLsb' (8 * i') 8)) :
    ∀ x ∈ vaPlaces (((args.map (·.flt)).take n).count false) (((args.map (·.flt)).take n).count true)
      ((Mx.abiArgs ρ args).drop n), Cfg.FVaSlotIn rb ob x.1 x.2 := by
  intro x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  have hil : i < ((Mx.abiArgs ρ args).drop n).length := by
    rw [← vaPlaces_length (((args.map (·.flt)).take n).count false) (((args.map (·.flt)).take n).count true)]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have hil' : n + i < args.length := by
    simp only [List.length_drop, Mx.abiArgs, List.length_map] at hil; omega
  obtain ⟨y, hy⟩ : ∃ y, args[n + i]? = some y := ⟨_, List.getElem?_eq_getElem hil'⟩
  have hv : ((Mx.abiArgs ρ args).drop n)[i]? = some (Mx.abiOf y.flt y.w (Mx.low y.w (ρ y.reg))) := by
    rw [List.getElem?_drop]; simp [Mx.abiArgs, hy]
  rw [vaPlaces_getElem? _ _ _ i _ hv] at hi
  cases hi
  rw [← abiArgs_drop] at *
  obtain ⟨c1, c2⟩ := countP_abiArgs_take ρ (args.drop n) i
  rw [c1, c2, List.map_drop, ← count_take_add, ← count_take_add, isSseV_abiOf, abiVaBytes_abiOf]
  generalize hK : ((args.map (·.flt)).take (n + i)).count false = K
  generalize hJ : ((args.map (·.flt)).take (n + i)).count true = J
  have hw8 : y.w.n / 8 ≤ 8 := by cases y.w <;> decide
  have hb : ∀ i' (h : i' < (Bridge.Flat.bytesOf (Mx.low y.w (ρ y.reg)) (y.w.n / 8)).length),
      (Bridge.Flat.bytesOf (Mx.low y.w (ρ y.reg)) (y.w.n / 8))[i'] = (ρ y.reg).extractLsb' (8 * i') 8 := by
    intro i' h
    have h' : i' < y.w.n / 8 := by simpa [Bridge.Flat.bytesOf] using h
    exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (bytesOf_low y.w (ρ y.reg) h'))
  have hlen : (Bridge.Flat.bytesOf (Mx.low y.w (ρ y.reg)) (y.w.n / 8)).length = y.w.n / 8 := by
    simp [Bridge.Flat.bytesOf]
  have h8 : ∀ i', i' < y.w.n / 8 → 8 * i' + 8 ≤ y.w.n := fun i' h => by
    have := Nat.div_mul_le_self y.w.n 8; omega
  cases hf : y.flt
  · have hia := intArgs_getElem? hy hf
    rw [hK] at hia
    simp only [vaPlace, Bool.false_eq_true, ite_false]
    split
    · rename_i hK6
      obtain ⟨R, hR'⟩ := argRegs_get_of_lt hK6
      have hl := hlow (y, R) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hia, hR'⟩))
      intro i' hi'
      rw [hlen] at hi'
      rw [hR K R hR' i' (by omega), hb, extract_of_low hl (h8 i' hi')]
    · rename_i hK6
      obtain ⟨X, hX1, hX2⟩ := hO (K - 6) y (by rw [List.getElem?_drop, show 6 + (K - 6) = K by omega]; exact hia)
      intro i' hi'
      rw [hlen] at hi'
      rw [hX2 i' (by omega), hb, extract_of_low hX1 (h8 i' hi')]
  · have hsa := sseArgs_getElem? hy hf
    rw [hJ] at hsa
    have hJ8 : J < 8 := by have := (List.getElem?_eq_some_iff.mp hsa).1; omega
    obtain ⟨x, hx'⟩ := xmmRegs_get_of_lt hJ8
    have hl := hxlow (y, x) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hsa, hx'⟩))
    simp only [vaPlace, ite_true]
    intro i' hi'
    rw [hlen] at hi'
    rw [hX J x hx' i' (by omega), hb]
    simp only at hl
    rw [hl]

end VerifiedCC.Proof.Emit
