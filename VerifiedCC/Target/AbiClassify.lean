/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Abi

/-!
# The ABI relation on the slice's calls: the classifier's layout of scalars

Decision 50 (docs/design/ABI-MATCH.md, section 4), groundwork for PR C2c's
emission proof. The trusted ABI relation (`Target.Abi.AbiMatch`) reads a
call's arguments through the shared classifier (`X86Asm.Call.classify`).
For the slice's calls, INTEGER scalars of 1, 2, 4 or 8 bytes
(`IntArg`), this file computes that layout and states the relation's
parts from register and stack facts:

* `classify_ints`: for at most six, the classifier puts the `i`-th
  argument whole in the `i`-th of `%rdi, %rsi, %rdx, %rcx, %r8, %r9`
  (one piece, at offset 0, of the value's bytes), uses no vector
  register (`sseUsed = 0`), and places every argument; `classify_ints'`,
  for any number, puts the seventh on in the stack's eightbyte slots
  (`intLoc`: `.stack (8 * (i - 6))`, which is the INTEGER overflow index
  only because every argument is INTEGER);
* `argsInAt_of_regs`: `ArgsInAt vs d top`, for a call in of at most six,
  when the low `w` bits of each argument register are the argument's
  value (`argGpr`); `argsInAt_of_slots`, for any number, each stack
  argument either passed (`IntArg`), its value bytes readable and
  holding it, or not passed (`AbiVal.unread`, `IntArgIn`), its value
  bytes not readable;
* `alOk_of_al_zero`: `AlOk vs d` when `%al` is `0`;
* `retAt_of_rax`: `RetAt (some (.mk w v)) d` when the low `w` bits of
  `%rax` are `v`;
* for INTEGER and SSE scalars together (`ScalarArg`, #692's S2b2b),
  `classify_scalars` (the classifier counts the banks apart:
  `scalarLoc`), `argsAt_of_scalars` and `argsInAt_of_scalars` (an SSE
  argument in the low bits of its `%xmm` register, `xmmVal`),
  `alOk_of_al` (`%al` the number of SSE arguments, as the emitter's
  `alSet` leaves it) and `retAt_of_xmm0`; `argsInAt_of_scalarSlots`, for
  a call in of any number of INTEGER and at most eight SSE arguments
  (`ScalarArgIn`), the INTEGER ones past the sixth in the stack slot of
  their INTEGER position, passed or not.

Not part of the trusted base.
-/

namespace VerifiedCC.Target.AbiClassify

open VerifiedCC.C (AbiVal)
open VerifiedCC.Target.Abi
open VerifiedAsm.Call (CType Scalar IntSize)
open X86Asm.Call

/-- An INTEGER scalar ABI value of the slice's calls: 1, 2, 4 or 8
bytes. -/
def IntArg : AbiVal → Prop
  | .mk w _ => w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
  | _ => False

/-- An INTEGER scalar of a call in's arguments: a passed one (as
`IntArg`), or an INTEGER slot of the same widths the environment did not
pass (`AbiVal.unread`). -/
def IntArgIn : AbiVal → Prop
  | .mk w _ | .unread false w => w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
  | _ => False

theorem intArgIn_of {v : AbiVal} (h : IntArg v) : IntArgIn v := by
  match v, h with
  | .mk _ _, h => exact h

/-- The `i`-th INTEGER argument register's value (`%rdi, %rsi, %rdx,
%rcx, %r8, %r9`), as `regVal` reads it. Only for `i < 6`: from 6 on there
is no such register, and this is `%r9`'s value (the lemmas here all
take `i < 6`). -/
def argGpr (d : MachineData) : Nat → Nat
  | 0 => d.regs.rdi.toNat | 1 => d.regs.rsi.toNat | 2 => d.regs.rdx.toNat
  | 3 => d.regs.rcx.toNat | 4 => d.regs.r8.toNat | _ => d.regs.r9.toNat

theorem regVal_intArgReg (d : MachineData) {i : Nat} (hi : i < 6) :
    regVal d (.gpr (intArgReg i)) = some (argGpr d i, 8) := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-! ## The classifier on INTEGER scalars -/

/-- A type the classifier gives one INTEGER eightbyte, which on the stack
takes one eightbyte slot (alignment 8, size rounded up to 8). -/
def IntTy (t : CType) : Prop :=
  classifyType t = [.integer] ∧ t.size ≤ 8 ∧ slotAlign t = 8 ∧ VerifiedAsm.Call.Layout.alignUp t.size 8 = 8

theorem abiTy_intArgIn {v : AbiVal} (h : IntArgIn v) :
    ∃ t, abiTy v = some t ∧ IntTy t ∧ t.size = valWidth v / 8 := by
  match v, h with
  | .mk w _, h | .unread false w, h =>
    rcases h with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl, ⟨by decide, by decide, by decide, by decide⟩, by simp only [valWidth]; rfl⟩

theorem abiTy_intArg {v : AbiVal} (h : IntArg v) :
    ∃ t, abiTy v = some t ∧ IntTy t ∧ t.size = valWidth v / 8 :=
  abiTy_intArgIn (intArgIn_of h)

theorem mapM_abiTy_intsIn : ∀ {vs : List AbiVal}, (∀ v ∈ vs, IntArgIn v) →
    ∃ tys, vs.mapM abiTy = some tys ∧ tys.length = vs.length ∧
      ∀ (i : Nat) v, vs[i]? = some v → ∃ t, tys[i]? = some t ∧ IntTy t ∧ t.size = valWidth v / 8
  | [], _ => ⟨[], rfl, rfl, fun _ _ h => by simp at h⟩
  | v :: vs, h => by
    obtain ⟨t, ht, hit, hsz⟩ := abiTy_intArgIn (h v (List.mem_cons_self ..))
    obtain ⟨tys, hm, hl, hi⟩ := mapM_abiTy_intsIn (vs := vs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨t :: tys, ?_, by simp [hl], ?_⟩
    · simp [List.mapM_cons, ht, hm]
    · intro i x hx
      cases i with
      | zero => simp at hx; subst hx; exact ⟨t, rfl, hit, hsz⟩
      | succ i => simpa using hi i x (by simpa using hx)

theorem mapM_abiTy_ints {vs : List AbiVal} (h : ∀ v ∈ vs, IntArg v) :
    ∃ tys, vs.mapM abiTy = some tys ∧ tys.length = vs.length ∧
      ∀ (i : Nat) v, vs[i]? = some v → ∃ t, tys[i]? = some t ∧ IntTy t ∧ t.size = valWidth v / 8 :=
  mapM_abiTy_intsIn fun v hv => intArgIn_of (h v hv)

/-- One INTEGER type, with an INTEGER register left (`st.gp < 6`) and the
SSE count within its bound (`st.sse ≤ 8`, which `fitsInRegs` also
checks): in that register, whole. -/
theorem placeArg_int {st : PlaceState} {t : CType} (ht : IntTy t) (hg : st.gp < 6) (hs : st.sse ≤ 8) :
    placeArg st t = (⟨t, [.integer], .regs [⟨.gpr (intArgReg st.gp), 0, t.size⟩]⟩,
      { st with gp := st.gp + 1, sse := st.sse + 0 }) := by
  have hfit : fitsInRegs [.integer] st = true := by
    simp [fitsInRegs, ArgClass.regPassable, numInt, numSse]
    refine ⟨?_, ?_⟩ <;> first | omega | exact decide_eq_true (by omega)
  simp only [placeArg, ht.1, hfit, ite_true, argPieces, Nat.mul_zero, Nat.sub_zero,
    Nat.min_eq_right ht.2.1, numInt, numSse]

theorem placeArgs_ints : ∀ (tys : List CType) (st : PlaceState), (∀ t ∈ tys, IntTy t) → st.gp + tys.length ≤ 6 →
    st.sse ≤ 8 →
    (placeArgs st tys).2.sse = st.sse ∧ (placeArgs st tys).1.length = tys.length ∧
      ∀ (i : Nat) t, tys[i]? = some t →
        (placeArgs st tys).1[i]? = some ⟨t, [.integer], .regs [⟨.gpr (intArgReg (st.gp + i)), 0, t.size⟩]⟩
  | [], _, _, _, _ => ⟨rfl, rfl, fun _ _ h => by simp at h⟩
  | t :: ts, st, h, hl, hs => by
    have ht := h t (List.mem_cons_self ..)
    simp only [List.length_cons] at hl
    have ih := placeArgs_ints ts { st with gp := st.gp + 1, sse := st.sse + 0 }
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by show st.gp + 1 + _ ≤ 6; omega) (by show st.sse + 0 ≤ 8; omega)
    have hpa := placeArg_int (st := st) ht (by omega) hs
    simp only [placeArgs, hpa]
    refine ⟨ih.1, by simp only [List.length_cons, ih.2.1], ?_⟩
    intro i x hx
    cases i with
    | zero => simp at hx; subst hx; simp
    | succ i =>
      have := ih.2.2 i x (by simpa using hx)
      simp only [List.getElem?_cons_succ]
      rw [this, show st.gp + (i + 1) = st.gp + 1 + i by omega]

/-- **The classifier's layout of the slice's arguments**: at most six
INTEGER scalars, the `i`-th whole in the `i`-th INTEGER argument
register, no vector register used. -/
theorem classify_ints {vs : List AbiVal} {tys : List CType} (hm : vs.mapM abiTy = some tys)
    (hint : ∀ v ∈ vs, IntArg v) (hlen : vs.length ≤ 6) :
    (classify ⟨none, tys, false⟩).sseUsed = 0 ∧ (classify ⟨none, tys, false⟩).args.length = vs.length ∧
      ∀ (i : Nat) v, vs[i]? = some v → ∃ t, (classify ⟨none, tys, false⟩).args[i]? =
        some ⟨t, [.integer], .regs [⟨.gpr (intArgReg i), 0, valWidth v / 8⟩]⟩ ∧ t.size = valWidth v / 8 := by
  obtain ⟨tys', hm', hl', hi'⟩ := mapM_abiTy_ints hint
  rw [hm] at hm'
  cases hm'
  have hall : ∀ t ∈ tys, IntTy t := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i]'(by omega), by simp⟩
    obtain ⟨t', ht', hit, -⟩ := hi' i v hv
    rw [List.getElem?_eq_getElem hi] at ht'
    cases ht'; exact hit
  have hp := placeArgs_ints tys (initState .void) hall (by simp [initState]; omega) (by simp [initState])
  simp only [classify, retLocOf, List.append_nil]
  refine ⟨by rw [hp.1]; rfl, by rw [hp.2.1, hl'], fun i v hv => ?_⟩
  obtain ⟨t, ht, -, hsz⟩ := hi' i v hv
  refine ⟨t, ?_, hsz⟩
  rw [hp.2.2 i t ht]
  simp [initState, hsz]

/-- One INTEGER type with no INTEGER register left (`st.gp = 6`): on the
stack, in the next eightbyte slot (`st.stack`, a multiple of 8). -/
theorem placeArg_int_stack {st : PlaceState} {t : CType} (ht : IntTy t) (hg : st.gp = 6) (h8 : st.stack % 8 = 0) :
    placeArg st t = (⟨t, [.integer], .stack st.stack⟩,
      { st with stack := st.stack + 8, stackAlign := max st.stackAlign 8 }) := by
  have hfit : fitsInRegs [.integer] st = false := by
    simp [fitsInRegs, ArgClass.regPassable, numInt, numSse, hg]
  have hal : VerifiedAsm.Call.Layout.alignUp st.stack 8 = st.stack := by
    unfold VerifiedAsm.Call.Layout.alignUp; split <;> omega
  simp only [placeArg, ht.1, hfit, Bool.false_eq_true, ite_false, ht.2.2.1, hal, ht.2.2.2]

/-- The place of the `i`-th of the slice's INTEGER arguments: the `i`-th
INTEGER argument register for the first six, whole, then the stack's
eightbyte slots in order. -/
def intLoc (i size : Nat) : ArgLoc :=
  if i < 6 then .regs [⟨.gpr (intArgReg i), 0, size⟩] else .stack (8 * (i - 6))

theorem placeArgs_ints' : ∀ (tys : List CType) (st : PlaceState), (∀ t ∈ tys, IntTy t) → st.gp ≤ 6 →
    st.sse ≤ 8 → st.stack % 8 = 0 → (st.gp < 6 → st.stack = 0) →
    (placeArgs st tys).2.sse = st.sse ∧ (placeArgs st tys).1.length = tys.length ∧
      ∀ (i : Nat) t, tys[i]? = some t →
        (placeArgs st tys).1[i]? = some ⟨t, [.integer], intLoc (st.gp + i + st.stack / 8) t.size⟩
  | [], _, _, _, _, _, _ => ⟨rfl, rfl, fun _ _ h => by simp at h⟩
  | t :: ts, st, h, hl, hs, h8, h0 => by
    have ht := h t (List.mem_cons_self ..)
    have hts : ∀ x ∈ ts, IntTy x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases hg : st.gp < 6
    · have ih := placeArgs_ints' ts { st with gp := st.gp + 1, sse := st.sse + 0 } hts
        (by show st.gp + 1 ≤ 6; omega) (by show st.sse + 0 ≤ 8; omega) h8 (fun _ => h0 hg)
      simp only [placeArgs, placeArg_int (st := st) ht hg hs]
      refine ⟨ih.1, by simp only [List.length_cons, ih.2.1], ?_⟩
      intro i x hx
      cases i with
      | zero =>
        simp at hx; subst hx
        simp [intLoc, h0 hg, hg]
      | succ i =>
        rw [List.getElem?_cons_succ, ih.2.2 i x (by simpa using hx)]
        simp only [h0 hg]
        congr 3; simp; omega
    · have hg6 : st.gp = 6 := by omega
      have ih := placeArgs_ints' ts { st with stack := st.stack + 8, stackAlign := max st.stackAlign 8 } hts
        (by show st.gp ≤ 6; omega) hs (by show (st.stack + 8) % 8 = 0; omega) (fun h' => absurd h' (by show ¬ st.gp < 6; omega))
      simp only [placeArgs, placeArg_int_stack ht hg6 h8]
      refine ⟨ih.1, by simp only [List.length_cons, ih.2.1], ?_⟩
      intro i x hx
      cases i with
      | zero =>
        simp at hx; subst hx
        simp only [List.getElem?_cons_zero, intLoc, Option.some.injEq]
        split
        · omega
        · congr 2; omega
      | succ i =>
        rw [List.getElem?_cons_succ, ih.2.2 i x (by simpa using hx)]
        simp only [intLoc]
        split
        · omega
        · split
          · omega
          · congr 3; omega

/-- **The classifier's layout of the slice's arguments, any number**: the
`i`-th INTEGER scalar at `intLoc i`, no vector register used. -/
theorem classify_intsIn {vs : List AbiVal} {tys : List CType} (hm : vs.mapM abiTy = some tys)
    (hint : ∀ v ∈ vs, IntArgIn v) :
    (classify ⟨none, tys, false⟩).sseUsed = 0 ∧ (classify ⟨none, tys, false⟩).args.length = vs.length ∧
      ∀ (i : Nat) v, vs[i]? = some v → ∃ t, (classify ⟨none, tys, false⟩).args[i]? =
        some ⟨t, [.integer], intLoc i (valWidth v / 8)⟩ ∧ t.size = valWidth v / 8 := by
  obtain ⟨tys', hm', hl', hi'⟩ := mapM_abiTy_intsIn hint
  rw [hm] at hm'
  cases hm'
  have hall : ∀ t ∈ tys, IntTy t := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i]'(by omega), by simp⟩
    obtain ⟨t', ht', hit, -⟩ := hi' i v hv
    rw [List.getElem?_eq_getElem hi] at ht'
    cases ht'; exact hit
  have hp := placeArgs_ints' tys (initState .void) hall (by simp [initState]) (by simp [initState])
    (by simp [initState]) (fun _ => by simp [initState])
  simp only [classify, retLocOf, List.append_nil]
  refine ⟨by rw [hp.1]; rfl, by rw [hp.2.1, hl'], fun i v hv => ?_⟩
  obtain ⟨t, ht, -, hsz⟩ := hi' i v hv
  refine ⟨t, ?_, hsz⟩
  rw [hp.2.2 i t ht]
  simp [initState, hsz]

theorem classify_ints' {vs : List AbiVal} {tys : List CType} (hm : vs.mapM abiTy = some tys)
    (hint : ∀ v ∈ vs, IntArg v) :
    (classify ⟨none, tys, false⟩).sseUsed = 0 ∧ (classify ⟨none, tys, false⟩).args.length = vs.length ∧
      ∀ (i : Nat) v, vs[i]? = some v → ∃ t, (classify ⟨none, tys, false⟩).args[i]? =
        some ⟨t, [.integer], intLoc i (valWidth v / 8)⟩ ∧ t.size = valWidth v / 8 :=
  classify_intsIn hm fun v hv => intArgIn_of (hint v hv)

/-! ## The classifier on INTEGER and SSE scalars -/

/-- An SSE scalar ABI value of the compiled calls: a `float` or a
`double`. -/
def SseArg : AbiVal → Prop
  | .sse w _ => w = 32 ∨ w = 64
  | _ => False

/-- A scalar ABI value of the compiled calls: INTEGER (`IntArg`) or SSE
(`SseArg`). -/
def ScalarArg (v : AbiVal) : Prop := IntArg v ∨ SseArg v

/-- Whether an ABI value is of class SSE. -/
def isSse : AbiVal → Bool
  | .sse .. => true
  | _ => false

/-- A type the classifier gives one SSE eightbyte. -/
def SseTy (t : CType) : Prop := classifyType t = [.sse] ∧ t.size ≤ 8

/-- A scalar type of class `b` (`true`: SSE). -/
def ClsTy (b : Bool) (t : CType) : Prop := if b then SseTy t else IntTy t

theorem abiTy_sseArg {v : AbiVal} (h : SseArg v) :
    ∃ t, abiTy v = some t ∧ SseTy t ∧ t.size = valWidth v / 8 := by
  match v, h with
  | .sse w _, h =>
    rcases h with rfl | rfl
    all_goals exact ⟨_, rfl, ⟨by decide, by decide⟩, by simp only [valWidth]; rfl⟩

/-- A scalar of a call in's arguments: an INTEGER one, passed or not
(`IntArgIn`), or a passed SSE one (`SseArg`; an SSE argument is in a
register, always readable). -/
def ScalarArgIn (v : AbiVal) : Prop := IntArgIn v ∨ SseArg v

theorem scalarArgIn_of {v : AbiVal} (h : ScalarArg v) : ScalarArgIn v := h.imp intArgIn_of id

theorem abiTy_scalar {v : AbiVal} (h : ScalarArgIn v) :
    ∃ t, abiTy v = some t ∧ ClsTy (isSse v) t ∧ t.size = valWidth v / 8 := by
  rcases h with h | h
  · obtain ⟨t, h1, h2, h3⟩ := abiTy_intArgIn h
    match v, h with
    | .mk _ _, _ | .unread false _, _ => exact ⟨t, h1, by simpa [ClsTy, isSse] using h2, h3⟩
  · obtain ⟨t, h1, h2, h3⟩ := abiTy_sseArg h
    match v, h with
    | .sse _ _, _ => exact ⟨t, h1, by simpa [ClsTy, isSse] using h2, h3⟩

theorem mapM_abiTy_scalars : ∀ {vs : List AbiVal}, (∀ v ∈ vs, ScalarArgIn v) →
    ∃ tys, vs.mapM abiTy = some tys ∧ tys.length = vs.length ∧
      ∀ (i : Nat) v, vs[i]? = some v → ∃ t, tys[i]? = some t ∧ ClsTy (isSse v) t ∧ t.size = valWidth v / 8
  | [], _ => ⟨[], rfl, rfl, fun _ _ h => by simp at h⟩
  | v :: vs, h => by
    obtain ⟨t, ht, hit, hsz⟩ := abiTy_scalar (h v (List.mem_cons_self ..))
    obtain ⟨tys, hm, hl, hi⟩ := mapM_abiTy_scalars (vs := vs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨t :: tys, ?_, by simp [hl], ?_⟩
    · simp [List.mapM_cons, ht, hm]
    · intro i x hx
      cases i with
      | zero => simp at hx; subst hx; exact ⟨t, rfl, hit, hsz⟩
      | succ i => simpa using hi i x (by simpa using hx)

/-- One SSE type, with an SSE register left (`st.sse < 8`): in that
register, whole. -/
theorem placeArg_sse {st : PlaceState} {t : CType} (ht : SseTy t) (hg : st.gp ≤ 6) (hs : st.sse < 8) :
    placeArg st t = (⟨t, [.sse], .regs [⟨.xmm st.sse, 0, t.size⟩]⟩,
      { st with gp := st.gp + 0, sse := st.sse + 1 }) := by
  have hfit : fitsInRegs [.sse] st = true := by
    simp [fitsInRegs, ArgClass.regPassable, numInt, numSse]
    refine ⟨?_, ?_⟩ <;> first | omega | exact decide_eq_true (by omega)
  simp only [placeArg, ht.1, hfit, ite_true, argPieces, sseUpRun, Nat.mul_zero, Nat.sub_zero, Nat.zero_add,
    Nat.mul_one, Nat.min_eq_right ht.2, numInt, numSse]

/-- The place of a scalar of class `b`: for SSE, the vector register
`k`; for INTEGER, `intLoc g`. -/
def scalarLoc (g k : Nat) (b : Bool) (size : Nat) : ArgLoc :=
  if b then .regs [⟨.xmm k, 0, size⟩] else intLoc g size

theorem scalarLoc_congr {g g' k k' : Nat} {b : Bool} {size : Nat} (h1 : g = g') (h2 : k = k') :
    scalarLoc g k b size = scalarLoc g' k' b size := by subst h1; subst h2; rfl

/-- The classes of a scalar of class `b`. -/
def scalarCls (b : Bool) : List ArgClass := if b then [.sse] else [.integer]

theorem placeArgs_scalars : ∀ (tys : List CType) (cls : List Bool) (st : PlaceState),
    tys.length = cls.length → (∀ (i : Nat) t b, tys[i]? = some t → cls[i]? = some b → ClsTy b t) →
    st.gp ≤ 6 → st.sse + cls.count true ≤ 8 → st.stack % 8 = 0 → (st.gp < 6 → st.stack = 0) →
    (placeArgs st tys).2.sse = st.sse + cls.count true ∧ (placeArgs st tys).1.length = tys.length ∧
      ∀ (i : Nat) t b, tys[i]? = some t → cls[i]? = some b →
        (placeArgs st tys).1[i]? = some ⟨t, scalarCls b,
          scalarLoc (st.gp + (cls.take i).count false + st.stack / 8) (st.sse + (cls.take i).count true) b t.size⟩
  | [], [], _, _, _, _, _, _, _ => ⟨by simp [placeArgs], rfl, fun _ _ _ h => by simp at h⟩
  | [], _ :: _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _, _ => by simp at h
  | t :: ts, b :: bs, st, hl, hc, hg, hs, h8, h0 => by
    have ht := hc 0 t b rfl rfl
    have hc' : ∀ (i : Nat) t b, ts[i]? = some t → bs[i]? = some b → ClsTy b t :=
      fun i t b h1 h2 => hc (i + 1) t b (by simpa using h1) (by simpa using h2)
    have hl' : ts.length = bs.length := by simpa using hl
    cases b with
    | true =>
      have ht : SseTy t := by simpa [ClsTy] using ht
      simp [List.count_cons] at hs
      have ih := placeArgs_scalars ts bs { st with gp := st.gp + 0, sse := st.sse + 1 } hl' hc'
        (by show st.gp + 0 ≤ 6; omega) (by show st.sse + 1 + _ ≤ 8; omega) h8 (fun h => h0 (by simpa using h))
      simp only [placeArgs, placeArg_sse ht hg (by omega)]
      refine ⟨by have := ih.1; simp [List.count_cons] at this ⊢; omega, by simp only [List.length_cons, ih.2.1], ?_⟩
      intro i x c hx hcx
      cases i with
      | zero => simp at hx hcx; subst hx; subst hcx; simp [scalarLoc, scalarCls]
      | succ i =>
        rw [List.getElem?_cons_succ, ih.2.2 i x c (by simpa using hx) (by simpa using hcx)]
        refine congrArg (fun l => some (ArgInfo.mk x (scalarCls c) l)) (scalarLoc_congr ?_ ?_) <;> simp [List.count_cons] <;> omega
    | false =>
      have ht : IntTy t := by simpa [ClsTy] using ht
      simp [List.count_cons] at hs
      by_cases hg6 : st.gp < 6
      · have ih := placeArgs_scalars ts bs { st with gp := st.gp + 1, sse := st.sse + 0 } hl' hc'
          (by show st.gp + 1 ≤ 6; omega) (by show st.sse + 0 + _ ≤ 8; omega) h8 (fun _ => h0 hg6)
        simp only [placeArgs, placeArg_int (st := st) ht hg6 (by omega)]
        refine ⟨by have := ih.1; simp [List.count_cons] at this ⊢; omega, by simp only [List.length_cons, ih.2.1], ?_⟩
        intro i x c hx hcx
        cases i with
        | zero => simp at hx hcx; subst hx; subst hcx; simp [scalarLoc, scalarCls, intLoc, h0 hg6, hg6]
        | succ i =>
          rw [List.getElem?_cons_succ, ih.2.2 i x c (by simpa using hx) (by simpa using hcx)]
          refine congrArg (fun l => some (ArgInfo.mk x (scalarCls c) l)) (scalarLoc_congr ?_ ?_) <;> simp [List.count_cons] <;> omega
      · have hg6' : st.gp = 6 := by omega
        have ih := placeArgs_scalars ts bs { st with stack := st.stack + 8, stackAlign := max st.stackAlign 8 } hl'
          hc' (by show st.gp ≤ 6; omega) hs (by show (st.stack + 8) % 8 = 0; omega)
          (fun h' => absurd h' (by show ¬ st.gp < 6; omega))
        simp only [placeArgs, placeArg_int_stack ht hg6' h8]
        refine ⟨by have := ih.1; simp [List.count_cons] at this ⊢; omega, by simp only [List.length_cons, ih.2.1], ?_⟩
        intro i x c hx hcx
        cases i with
        | zero =>
          simp at hx hcx; subst hx; subst hcx
          simp only [scalarLoc, scalarCls, intLoc, hg6', List.getElem?_cons_zero, List.take_zero, List.count_nil,
            Nat.add_zero, Bool.false_eq_true, ite_false, Option.some.injEq]
          rw [if_neg (by omega), show 8 * (6 + st.stack / 8 - 6) = st.stack by omega]
        | succ i =>
          rw [List.getElem?_cons_succ, ih.2.2 i x c (by simpa using hx) (by simpa using hcx)]
          refine congrArg (fun l => some (ArgInfo.mk x (scalarCls c) l)) (scalarLoc_congr ?_ ?_) <;> simp [List.count_cons] <;> omega

/-- The classes of the values `vs` (`true`: SSE). -/
def clsOf (vs : List AbiVal) : List Bool := vs.map isSse

/-- **The classifier's layout of scalar arguments**, INTEGER and SSE, at
most eight SSE ones: the `i`-th, after `g` INTEGER and `k` SSE ones, is
whole in `%xmm`k if SSE, and at `intLoc g` if INTEGER (the `g`-th
INTEGER argument register, or for `g ≥ 6` the eightbyte slot
`8 (g - 6)`); `sseUsed` is the number of SSE ones. -/
theorem classify_scalars {vs : List AbiVal} {tys : List CType} (hm : vs.mapM abiTy = some tys)
    (hall : ∀ v ∈ vs, ScalarArgIn v) (hsse : (clsOf vs).count true ≤ 8) :
    (classify ⟨none, tys, false⟩).sseUsed = (clsOf vs).count true ∧
      (classify ⟨none, tys, false⟩).args.length = vs.length ∧
      ∀ (i : Nat) v, vs[i]? = some v → ∃ t, (classify ⟨none, tys, false⟩).args[i]? =
        some ⟨t, scalarCls (isSse v), scalarLoc (((clsOf vs).take i).count false) (((clsOf vs).take i).count true)
          (isSse v) (valWidth v / 8)⟩ ∧ t.size = valWidth v / 8 := by
  obtain ⟨tys', hm', hl', hi'⟩ := mapM_abiTy_scalars hall
  rw [hm] at hm'
  cases hm'
  have hc : ∀ (i : Nat) t b, tys[i]? = some t → (clsOf vs)[i]? = some b → ClsTy b t := by
    intro i t b ht hb
    simp only [clsOf, List.getElem?_map, Option.map_eq_some_iff] at hb
    obtain ⟨v, hv, rfl⟩ := hb
    obtain ⟨t', ht', hit, -⟩ := hi' i v hv
    rw [ht] at ht'; cases ht'; exact hit
  have hp := placeArgs_scalars tys (clsOf vs) (initState .void) (by simp [clsOf, hl']) hc
    (by simp [initState]) (by simpa [initState] using hsse) (by simp [initState]) (fun _ => by simp [initState])
  simp only [classify, retLocOf, List.append_nil]
  refine ⟨by rw [hp.1]; simp [initState], by rw [hp.2.1, hl'], fun i v hv => ?_⟩
  obtain ⟨t, ht, -, hsz⟩ := hi' i v hv
  refine ⟨t, ?_, hsz⟩
  rw [hp.2.2 i t (isSse v) ht (by simp [clsOf, hv])]
  simp [initState, hsz]

/-- The SSE register `%xmm`k's low 128 bits, as `regVal` reads them
(for `k < 8`; from 8 on, `%xmm7`'s). -/
def xmmVal (d : MachineData) : Nat → Nat
  | 0 => (d.zmms.zmm0.setWidth 128).toNat | 1 => (d.zmms.zmm1.setWidth 128).toNat
  | 2 => (d.zmms.zmm2.setWidth 128).toNat | 3 => (d.zmms.zmm3.setWidth 128).toNat
  | 4 => (d.zmms.zmm4.setWidth 128).toNat | 5 => (d.zmms.zmm5.setWidth 128).toNat
  | 6 => (d.zmms.zmm6.setWidth 128).toNat | _ => (d.zmms.zmm7.setWidth 128).toNat

theorem regVal_xmm (d : MachineData) {k : Nat} (hk : k < 8) : regVal d (.xmm k) = some (xmmVal d k, 16) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

/-! ## Bytes of a register -/

theorem leBytes_mod (x n : Nat) : leBytes (x % 2 ^ (8 * n)) n = leBytes x n := by
  unfold leBytes
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := List.mem_range.mp hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have h256 : 2 ^ (8 * n) = 256 ^ i * 256 ^ (n - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi), Nat.pow_mul]
  rw [h256, Nat.mod_mul_right_div_self]
  have hd : 2 ^ 8 ∣ 256 ^ (n - i) := by
    obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    rw [hk, Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  exact Nat.mod_mod_of_dvd _ hd

/-- An INTEGER value of `w` bits is the low `w / 8` bytes, in
little-endian order, of any 64-bit register whose low `w` bits it is. -/
theorem valBytes_of_low {w : Nat} {x : BitVec w} {X : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hX : X % 2 ^ w = x.toNat) : valBytes (.mk w x) = leBytes X (w / 8) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = 8 * n := ⟨w / 8, by omega⟩
  have hn : 8 * n / 8 = n := by omega
  simp only [valBytes]
  rw [hn, ← hX, leBytes_mod]

/-! ## The relation's parts from register facts -/

theorem mapM_range_some {β : Type} {f : Nat → Option β} {g : Nat → β} :
    ∀ n, (∀ k < n, f k = some (g k)) → (List.range n).mapM f = some ((List.range n).map g)
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.mapM_append, mapM_range_some n fun k hk => h k (by omega)]
    simp [h n (by omega)]

/-- **`ArgsInAt` of the slice's arguments**: at most six INTEGER
scalars, each the low bits of its argument register (`argGpr`), are a
call in's arguments, all passed (registers are always readable). -/
theorem argsInAt_of_regs {vs : List AbiVal} {d : MachineData} {top : Nat}
    (hint : ∀ v ∈ vs, IntArg v) (hlen : vs.length ≤ 6)
    (hreg : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.mk w x) → argGpr d i % 2 ^ w = x.toNat) :
    ArgsInAt vs d top := by
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_ints hint
  obtain ⟨-, hl, hi⟩ := classify_ints hm hint hlen
  refine ⟨tys, hm, hl, fun i v a hv ha => ?_⟩
  obtain ⟨t, ht, -⟩ := hi i v hv
  rw [ht] at ha
  cases ha
  have hlt : i < 6 := by
    have := (List.getElem?_eq_some_iff.mp hv).1; omega
  have hiv := hint v (List.mem_of_getElem? hv)
  refine .inr ?_
  match v, hiv with
  | .mk w x, hw =>
    have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hw
    have hX := hreg i w x hv
    refine ⟨rfl, trivial, ?_⟩
    simp only [argBytes, piecesBytes, regVal_intArgReg d hlt]
    have hsz : w / 8 ≤ 8 := by omega
    simp [hsz, valBytes_of_low hw hX, valWidth]

/-- **`ArgsInAt` of a call in's INTEGER arguments, any number**: each of
the first six passed and the low bits of its argument register
(`argGpr`), and each further one, at `8 (i - 6)` above the caller's
`%rsp`, either passed, its value bytes below `top` and mapped holding
it, or not passed (`AbiVal.unread`) and its value bytes not so. -/
theorem argsInAt_of_slots {vs : List AbiVal} {d : MachineData} {top : Nat}
    (hint : ∀ v ∈ vs, IntArgIn v)
    (hreg : ∀ (i : Nat) v, vs[i]? = some v → i < 6 →
      ∃ (w : Nat) (x : BitVec w), v = .mk w x ∧ argGpr d i % 2 ^ w = x.toNat)
    (hstk : ∀ (i : Nat) v, vs[i]? = some v → 6 ≤ i →
      (v.isUnread = true ∧ ¬ (d.regs.rsp.toNat + 8 + 8 * (i - 6) + valWidth v / 8 ≤ top ∧
          (memBytes d.dmem (d.regs.rsp.toNat + 8 + 8 * (i - 6)) (valWidth v / 8)).isSome)) ∨
        (v.isUnread = false ∧ d.regs.rsp.toNat + 8 + 8 * (i - 6) + valWidth v / 8 ≤ top ∧
          memBytes d.dmem (d.regs.rsp.toNat + 8 + 8 * (i - 6)) (valWidth v / 8) = some (valBytes v))) :
    ArgsInAt vs d top := by
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_intsIn hint
  obtain ⟨-, hl, hi⟩ := classify_intsIn hm hint
  refine ⟨tys, hm, hl, fun i v a hv ha => ?_⟩
  obtain ⟨t, ht, htsz⟩ := hi i v hv
  rw [ht] at ha
  cases ha
  by_cases hlt : i < 6
  · obtain ⟨w, x, rfl, hX⟩ := hreg i v hv hlt
    have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hint _ (List.mem_of_getElem? hv)
    refine .inr ⟨rfl, by simp [Readable, intLoc, hlt], ?_⟩
    simp only [argBytes, intLoc, hlt, ite_true, piecesBytes, regVal_intArgReg d hlt]
    have hsz : w / 8 ≤ 8 := by omega
    simp [hsz, valBytes_of_low hw hX, valWidth]
  · simp only [Readable, InWindow, argBytes, intLoc, hlt, ite_false, htsz]
    rcases hstk i v hv (by omega) with h | ⟨hu, hw, hb⟩
    · exact .inl h
    · exact .inr ⟨hu, ⟨hw, by rw [hb]; rfl⟩, hb⟩

/-- **`AlOk` with `%al = 0`** for the slice's arguments, which use no
vector register. -/
theorem alOk_of_al_zero {vs : List AbiVal} {d : MachineData} (hint : ∀ v ∈ vs, IntArg v)
    (hal : (d.regs.rax.toBitVec.setWidth 8).toNat = 0) : AlOk vs d := by
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_ints hint
  obtain ⟨hs, -, -⟩ := classify_ints' hm hint
  exact ⟨tys, hm, by simp [hs, hal], by simp [hal]⟩

/-- **`RetAt` of an INTEGER result**: the low `w` bits of `%rax`. -/
theorem retAt_of_rax {w : Nat} {v : BitVec w} {d : MachineData} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hX : d.regs.rax.toNat % 2 ^ w = v.toNat) : RetAt (some (.mk w v)) d := by
  obtain ⟨t, ht, hit, hsz⟩ := abiTy_intArg (v := .mk w v) hw
  refine ⟨t, ht, ?_⟩
  have hsz' : t.size = w / 8 := hsz
  simp only [retLocOf, retLoc, hit.1, List.contains_cons, List.contains_nil, List.head?_cons, retPieces,
    intRetReg, Nat.mul_zero, Nat.sub_zero, Nat.min_eq_right hit.2.1]
  simp [piecesBytes, regVal, hsz', valBytes_of_low hw hX, show w / 8 ≤ 8 by omega]

/-! ## The relation's parts for INTEGER and SSE scalars -/

/-- An SSE value of `w` bits is the low `w / 8` bytes, in little-endian
order, of any register whose low `w` bits it is. -/
theorem valBytes_sse_of_low {w : Nat} {x : BitVec w} {X : Nat} (hw : w = 32 ∨ w = 64)
    (hX : X % 2 ^ w = x.toNat) : valBytes (.sse w x) = leBytes X (w / 8) := by
  obtain ⟨n, rfl⟩ : ∃ n, w = 8 * n := ⟨w / 8, by omega⟩
  have hn : 8 * n / 8 = n := by omega
  simp only [valBytes]
  rw [hn, ← hX, leBytes_mod]

/-- Before an element `b` at `i`, fewer elements `b` than in the whole list. -/
theorem count_take_lt {l : List Bool} {i : Nat} {b : Bool} (h : l[i]? = some b) :
    (l.take i).count b < l.count b := by
  have h1 : l.take (i + 1) = l.take i ++ [b] := by rw [List.take_succ, h]; rfl
  have h2 : l.count b = (l.take (i + 1)).count b + (l.drop (i + 1)).count b := by
    rw [← List.count_append, List.take_append_drop]
  rw [h2, h1, List.count_append]; simp; omega

theorem clsOf_getElem? {vs : List AbiVal} {i : Nat} {v : AbiVal} (h : vs[i]? = some v) :
    (clsOf vs)[i]? = some (isSse v) := by
  simp [clsOf, h]

/-- **`ArgsAt` of INTEGER and SSE scalar arguments**, at most eight SSE
ones: each INTEGER one, after `g` INTEGER ones, the low bits of the `g`-th
INTEGER argument register (`argGpr`) for `g < 6`, and otherwise the low
bits of a 64-bit number `X` whose little-endian bytes are its eightbyte
stack slot (`8 (g - 6)` above the caller's `%rsp`, the callee's
`%rsp + 8`) below `top`; each SSE one, after `k` SSE ones, the low bits
of `%xmm`k (`xmmVal`). -/
theorem argsAt_of_scalars {vs : List AbiVal} {d : MachineData} {top : Nat}
    (hall : ∀ v ∈ vs, ScalarArg v) (hsse : (clsOf vs).count true ≤ 8)
    (hreg : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.mk w x) → ((clsOf vs).take i).count false < 6 →
      argGpr d (((clsOf vs).take i).count false) % 2 ^ w = x.toNat)
    (hxmm : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.sse w x) →
      xmmVal d (((clsOf vs).take i).count true) % 2 ^ w = x.toNat)
    (hstk : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.mk w x) → 6 ≤ ((clsOf vs).take i).count false →
      d.regs.rsp.toNat + 8 + 8 * (((clsOf vs).take i).count false - 6) + 8 ≤ top ∧ ∃ X : Nat, X % 2 ^ w = x.toNat ∧
        ∀ k < 8, X64.byte d.dmem (d.regs.rsp.toNat + 8 + 8 * (((clsOf vs).take i).count false - 6) + k) =
          some (BitVec.ofNat 8 (X / 256 ^ k))) :
    ArgsAt vs d top := by
  have hall' := fun v hv => scalarArgIn_of (hall v hv)
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_scalars hall'
  obtain ⟨-, hl, hi⟩ := classify_scalars hm hall' hsse
  refine ⟨tys, hm, hl, fun i v a hv ha => ?_⟩
  obtain ⟨t, ht, htsz⟩ := hi i v hv
  rw [ht] at ha
  cases ha
  rcases hall v (List.mem_of_getElem? hv) with hiv | hiv
  · match v, hiv with
    | .mk w x, hw =>
      have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hw
      have hsz : w / 8 ≤ 8 := by omega
      simp only [isSse, scalarLoc, Bool.false_eq_true, ite_false]
      by_cases hlt : ((clsOf vs).take i).count false < 6
      · refine ⟨by simp [InWindow, intLoc, hlt], ?_⟩
        have hX := hreg i w x hv hlt
        simp only [argBytes, intLoc, hlt, ite_true, piecesBytes, regVal_intArgReg d hlt]
        simp [hsz, valBytes_of_low hw hX, valWidth]
      · obtain ⟨htop, X, hX, hb⟩ := hstk i w x hv (by omega)
        have htsz' : t.size = w / 8 := htsz
        refine ⟨by simp only [InWindow, intLoc, hlt, ite_false, htsz']; omega, ?_⟩
        simp only [argBytes, intLoc, hlt, ite_false, htsz', memBytes]
        rw [valBytes_of_low hw hX]
        exact mapM_range_some _ fun k hk => hb k (by omega)
  · match v, hiv with
    | .sse w x, hw =>
      have hw : w = 32 ∨ w = 64 := hw
      have hk : ((clsOf vs).take i).count true < 8 :=
        Nat.lt_of_lt_of_le (count_take_lt (clsOf_getElem? hv)) hsse
      have hX := hxmm i w x hv
      refine ⟨by simp [InWindow, scalarLoc, isSse], ?_⟩
      simp only [argBytes, isSse, scalarLoc, ite_true, piecesBytes, regVal_xmm d hk]
      simp [show w / 8 ≤ 16 by omega, valBytes_sse_of_low hw hX, valWidth]

/-- **`ArgsInAt` of INTEGER and SSE scalar arguments in registers**, at
most six INTEGER and eight SSE ones, each the low bits of its register
(`argGpr`, `xmmVal`): a call in's arguments, all passed (registers are
always readable). -/
theorem argsInAt_of_scalars {vs : List AbiVal} {d : MachineData} {top : Nat}
    (hall : ∀ v ∈ vs, ScalarArg v) (hint : (clsOf vs).count false ≤ 6) (hsse : (clsOf vs).count true ≤ 8)
    (hreg : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.mk w x) →
      argGpr d (((clsOf vs).take i).count false) % 2 ^ w = x.toNat)
    (hxmm : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.sse w x) →
      xmmVal d (((clsOf vs).take i).count true) % 2 ^ w = x.toNat) :
    ArgsInAt vs d top := by
  have hall' := fun v hv => scalarArgIn_of (hall v hv)
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_scalars hall'
  obtain ⟨-, hl, hi⟩ := classify_scalars hm hall' hsse
  refine ⟨tys, hm, hl, fun i v a hv ha => ?_⟩
  obtain ⟨t, ht, -⟩ := hi i v hv
  rw [ht] at ha
  cases ha
  refine .inr ?_
  rcases hall v (List.mem_of_getElem? hv) with hiv | hiv
  · match v, hiv with
    | .mk w x, hw =>
      have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hw
      have hlt : ((clsOf vs).take i).count false < 6 :=
        Nat.lt_of_lt_of_le (count_take_lt (clsOf_getElem? hv)) hint
      have hX := hreg i w x hv
      refine ⟨rfl, by simp [Readable, scalarLoc, isSse, intLoc, hlt], ?_⟩
      simp only [argBytes, isSse, scalarLoc, Bool.false_eq_true, ite_false, intLoc, hlt, ite_true, piecesBytes,
        regVal_intArgReg d hlt]
      have hsz : w / 8 ≤ 8 := by omega
      simp [hsz, valBytes_of_low hw hX, valWidth]
  · match v, hiv with
    | .sse w x, hw =>
      have hw : w = 32 ∨ w = 64 := hw
      have hk : ((clsOf vs).take i).count true < 8 :=
        Nat.lt_of_lt_of_le (count_take_lt (clsOf_getElem? hv)) hsse
      have hX := hxmm i w x hv
      refine ⟨rfl, by simp [Readable, scalarLoc, isSse], ?_⟩
      simp only [argBytes, isSse, scalarLoc, ite_true, piecesBytes, regVal_xmm d hk]
      simp [show w / 8 ≤ 16 by omega, valBytes_sse_of_low hw hX, valWidth]

/-- **`ArgsInAt` of a call in's INTEGER and SSE scalar arguments, any
number of INTEGER ones and at most eight SSE ones**: each SSE one, after
`k` SSE ones, passed and the low bits of `%xmm`k (`xmmVal`); each
INTEGER one, after `g` INTEGER ones, for `g < 6` passed and the low bits
of the `g`-th INTEGER argument register (`argGpr`), and otherwise, at
`8 (g - 6)` above the caller's `%rsp`, either passed, its value bytes
below `top` and mapped holding it, or not passed (`AbiVal.unread`) and
its value bytes not so. -/
theorem argsInAt_of_scalarSlots {vs : List AbiVal} {d : MachineData} {top : Nat}
    (hall : ∀ v ∈ vs, ScalarArgIn v) (hsse : (clsOf vs).count true ≤ 8)
    (hreg : ∀ (i : Nat) v, vs[i]? = some v → isSse v = false → ((clsOf vs).take i).count false < 6 →
      ∃ (w : Nat) (x : BitVec w), v = .mk w x ∧ argGpr d (((clsOf vs).take i).count false) % 2 ^ w = x.toNat)
    (hxmm : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.sse w x) →
      xmmVal d (((clsOf vs).take i).count true) % 2 ^ w = x.toNat)
    (hstk : ∀ (i : Nat) v, vs[i]? = some v → isSse v = false → 6 ≤ ((clsOf vs).take i).count false →
      (v.isUnread = true ∧ ¬ (d.regs.rsp.toNat + 8 + 8 * (((clsOf vs).take i).count false - 6) + valWidth v / 8 ≤ top ∧
          (memBytes d.dmem (d.regs.rsp.toNat + 8 + 8 * (((clsOf vs).take i).count false - 6))
            (valWidth v / 8)).isSome)) ∨
        (v.isUnread = false ∧
          d.regs.rsp.toNat + 8 + 8 * (((clsOf vs).take i).count false - 6) + valWidth v / 8 ≤ top ∧
          memBytes d.dmem (d.regs.rsp.toNat + 8 + 8 * (((clsOf vs).take i).count false - 6)) (valWidth v / 8) =
            some (valBytes v))) :
    ArgsInAt vs d top := by
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_scalars hall
  obtain ⟨-, hl, hi⟩ := classify_scalars hm hall hsse
  refine ⟨tys, hm, hl, fun i v a hv ha => ?_⟩
  obtain ⟨t, ht, htsz⟩ := hi i v hv
  rw [ht] at ha
  cases ha
  cases hs : isSse v with
  | true =>
    rcases hall v (List.mem_of_getElem? hv) with hiv | hiv
    · match v, hiv with
      | .mk _ _, _ | .unread false _, _ => simp [isSse] at hs
    · match v, hiv with
      | .sse w x, hw =>
        have hw : w = 32 ∨ w = 64 := hw
        have hk : ((clsOf vs).take i).count true < 8 :=
          Nat.lt_of_lt_of_le (count_take_lt (clsOf_getElem? hv)) hsse
        have hX := hxmm i w x hv
        refine .inr ⟨rfl, by simp [Readable, scalarLoc], ?_⟩
        simp only [argBytes, scalarLoc, ite_true, piecesBytes, regVal_xmm d hk]
        simp [show w / 8 ≤ 16 by omega, valBytes_sse_of_low hw hX, valWidth]
  | false =>
    have hiv : IntArgIn v := by
      rcases hall v (List.mem_of_getElem? hv) with h | h
      · exact h
      · match v, h with
        | .sse _ _, _ => simp [isSse] at hs
    by_cases hlt : ((clsOf vs).take i).count false < 6
    · obtain ⟨w, x, rfl, hX⟩ := hreg i v hv hs hlt
      have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hiv
      refine .inr ⟨rfl, by simp [Readable, scalarLoc, intLoc, hlt], ?_⟩
      simp only [argBytes, scalarLoc, Bool.false_eq_true, ite_false, intLoc, hlt, ite_true, piecesBytes,
        regVal_intArgReg d hlt]
      have hsz : w / 8 ≤ 8 := by omega
      simp [hsz, valBytes_of_low hw hX, valWidth]
    · simp only [Readable, InWindow, argBytes, scalarLoc, Bool.false_eq_true, ite_false, intLoc, hlt, htsz]
      rcases hstk i v hv hs (by omega) with h | ⟨hu, hw, hb⟩
      · exact .inl h
      · exact .inr ⟨hu, ⟨hw, by rw [hb]; rfl⟩, hb⟩

/-- **`AlOk`** for INTEGER and SSE scalar arguments, at most eight SSE
ones, with `%al` their number of SSE ones (as the emitter's `alSet`
leaves it before every call). -/
theorem alOk_of_al {vs : List AbiVal} {d : MachineData} (hall : ∀ v ∈ vs, ScalarArg v)
    (hsse : (clsOf vs).count true ≤ 8)
    (hal : (d.regs.rax.toBitVec.setWidth 8).toNat = (clsOf vs).count true) : AlOk vs d := by
  have hall' := fun v hv => scalarArgIn_of (hall v hv)
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_scalars hall'
  obtain ⟨hs, -, -⟩ := classify_scalars hm hall' hsse
  exact ⟨tys, hm, by rw [hs, hal]; exact Nat.le_refl _, by rw [hal]; exact hsse⟩

/-- **`RetAt` of an SSE result**: the low `w` bits of `%xmm0`. -/
theorem retAt_of_xmm0 {w : Nat} {v : BitVec w} {d : MachineData} (hw : w = 32 ∨ w = 64)
    (hX : xmmVal d 0 % 2 ^ w = v.toNat) : RetAt (some (.sse w v)) d := by
  obtain ⟨t, ht, hit, hsz⟩ := abiTy_sseArg (v := .sse w v) hw
  refine ⟨t, ht, ?_⟩
  have hsz' : t.size = w / 8 := hsz
  simp only [retLocOf, retLoc, hit.1, List.contains_cons, List.contains_nil, List.head?_cons, retPieces,
    sseUpRun, Nat.mul_zero, Nat.sub_zero, Nat.zero_add, Nat.mul_one, Nat.min_eq_right hit.2]
  simp [piecesBytes, regVal, hsz', valBytes_sse_of_low hw hX, show w / 8 ≤ 16 by omega, xmmVal]

end VerifiedCC.Target.AbiClassify
