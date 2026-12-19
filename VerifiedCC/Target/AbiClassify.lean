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
* `argsAt_of_regs`: `ArgsAt vs d top` when the low `w` bits of each
  argument register, and of each stack slot `rsp + 8 + 8 * (i - 6)`, are
  the argument's value (`argGpr`);
* `argsInAt_of_regs`: likewise `ArgsInAt vs d top`, for a call in of
  at most six; `argsInAt_of_slots`, for any number, each stack argument
  either passed (`IntArg`), its value bytes readable and holding it, or
  not passed (`AbiVal.unread`, `IntArgIn`), its value bytes not
  readable;
* `alOk_of_al_zero`: `AlOk vs d` when `%al` is `0` (as the emitter's
  `alZero` leaves it before every call, `Proof.Emit.al_zero_of_rax`);
* `retAt_of_rax`: `RetAt (some (.mk w v)) d` when the low `w` bits of
  `%rax` are `v`.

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

/-- **`ArgsAt` of the slice's arguments**: INTEGER scalars, each of the
first six the low bits of its argument register (`argGpr`), and each
further one the low bits of a 64-bit number `X` whose little-endian bytes
are its eightbyte stack slot (`8 (i - 6)` above the caller's `%rsp`, which
is the callee's `%rsp + 8`), below `top`, are where the psABI puts
them. Any number of arguments: the 22-argument bound of the compiler's
calls is emission's (`Emit.maxArgs`), not this lemma's. -/
theorem argsAt_of_regs {vs : List AbiVal} {d : MachineData} {top : Nat}
    (hint : ∀ v ∈ vs, IntArg v)
    (hreg : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.mk w x) → i < 6 → argGpr d i % 2 ^ w = x.toNat)
    (hstk : ∀ (i : Nat) (w : Nat) (x : BitVec w), vs[i]? = some (.mk w x) → 6 ≤ i →
      d.regs.rsp.toNat + 8 + 8 * (i - 6) + 8 ≤ top ∧ ∃ X : Nat, X % 2 ^ w = x.toNat ∧
        ∀ k < 8, X64.byte d.dmem (d.regs.rsp.toNat + 8 + 8 * (i - 6) + k) = some (BitVec.ofNat 8 (X / 256 ^ k))) :
    ArgsAt vs d top := by
  obtain ⟨tys, hm, -, -⟩ := mapM_abiTy_ints hint
  obtain ⟨-, hl, hi⟩ := classify_ints' hm hint
  refine ⟨tys, hm, hl, fun i v a hv ha => ?_⟩
  obtain ⟨t, ht, htsz⟩ := hi i v hv
  rw [ht] at ha
  cases ha
  have hiv := hint v (List.mem_of_getElem? hv)
  match v, hiv with
  | .mk w x, hw =>
    have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hw
    have hsz : w / 8 ≤ 8 := by omega
    by_cases hlt : i < 6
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

end VerifiedCC.Target.AbiClassify
