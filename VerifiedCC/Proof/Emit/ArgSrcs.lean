/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Run
import VerifiedCC.Target.AbiClassify

/-!
# The registers of arguments and parameters (`argSrcs`)

System V passes the INTEGER and SSE arguments in two banks, each counted
apart (psABI §3.2.3): the argument at index `i`, of class `fl[i]`, is in
the `g`-th INTEGER argument register or the `k`-th SSE one, `g` and `k`
the numbers of INTEGER and SSE arguments before it (`argSrcs_getElem?`).
The emitted code moves the arguments bank by bank (`intArgs`,
`sseArgs`), whose `g`-th and `k`-th entries are that argument
(`intArgs_getElem?`, `sseArgs_getElem?`). An INTEGER parameter past
the sixth has no register (`argSrcs_split`); it is the `k`-th stack
parameter (`stackParams_getElem?`), `k` its INTEGER position less six.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target.X64 VerifiedCC.Backend.X64

set_option linter.unusedSimpArgs false

/-- The 64 bits of an argument's register: an INTEGER register's, or the
low 64 bits of a vector register (`xlo`). -/
def srcVal (d : MachineData) : ArgSrc → BitVec 64
  | .gpr r => d.regs.get64 r
  | .xmm r => xlo d r

/-- The 64 bits of a call's result, of class SSE (`fl`, from `%xmm0`)
or INTEGER (from `rax`), as the code after the call reads it
(`callRet`). -/
def retVal (fl : Bool) (d : MachineData) : BitVec 64 := if fl then xlo d .mm0 else d.regs.get64 .rax

/-- The register of the argument at index `i` of classes `fl`, after `g`
INTEGER and `k` SSE ones: `none` past its bank. -/
def srcAt (fl : List Bool) (g k i : Nat) (b : Bool) : Option ArgSrc :=
  if b then (xmmRegs[k + (fl.take i).count true]?).map .xmm
  else (Backend.X64.argRegs[g + (fl.take i).count false]?).map .gpr

theorem argSrcsFrom_getElem? : ∀ (fl : List Bool) (g k i : Nat),
    (argSrcsFrom fl g k)[i]? = fl[i]?.map (srcAt fl g k i)
  | [], _, _, _ => rfl
  | b :: fl, g, k, 0 => by cases b <;> simp [argSrcsFrom, srcAt]
  | false :: fl, g, k, i + 1 => by
    simp only [argSrcsFrom, List.getElem?_cons_succ, argSrcsFrom_getElem? fl (g + 1) k i]
    congr 1; funext b
    simp only [srcAt, List.take_succ_cons, List.count_cons]
    cases b <;> simp [Nat.add_assoc, Nat.add_comm 1]
  | true :: fl, g, k, i + 1 => by
    simp only [argSrcsFrom, List.getElem?_cons_succ, argSrcsFrom_getElem? fl g (k + 1) i]
    congr 1; funext b
    simp only [srcAt, List.take_succ_cons, List.count_cons]
    cases b <;> simp [Nat.add_assoc, Nat.add_comm 1]

/-- **The register of argument `i`**: for SSE, the `k`-th of
`%xmm0`-`%xmm7`, for INTEGER the `g`-th of `argRegs`, with `k` and `g`
the numbers of SSE and INTEGER arguments before it. -/
theorem argSrcs_getElem? (fl : List Bool) (i : Nat) :
    (argSrcs fl)[i]? = fl[i]?.map fun b =>
      if b then (xmmRegs[(fl.take i).count true]?).map .xmm else (Backend.X64.argRegs[(fl.take i).count false]?).map .gpr := by
  rw [argSrcs, argSrcsFrom_getElem?]
  congr 1; funext b; simp [srcAt]

theorem argSrcsFrom_length : ∀ (fl : List Bool) (g k : Nat), (argSrcsFrom fl g k).length = fl.length
  | [], _, _ => rfl
  | false :: fl, g, k => by simp [argSrcsFrom, argSrcsFrom_length fl]
  | true :: fl, g, k => by simp [argSrcsFrom, argSrcsFrom_length fl]

theorem argSrcs_length (fl : List Bool) : (argSrcs fl).length = fl.length := argSrcsFrom_length fl 0 0

/-- A parameter that arrives in a register is at an index of the
parameters whose register it is. -/
theorem mem_paramSrcs {params : List (Bits × Mx.VReg)} {fl : List Bool} {q : (Bits × Mx.VReg) × ArgSrc} :
    q ∈ paramSrcs params fl ↔ ∃ j : Nat, params[j]? = some q.1 ∧ (argSrcs fl)[j]? = some (some q.2) := by
  unfold paramSrcs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, o⟩, hm, he⟩
    obtain ⟨j, hj⟩ := List.getElem_of_mem hm
    cases o with
    | none => cases he
    | some r =>
      simp only [Option.map_some, Option.some.injEq] at he
      subst he
      have hj' := List.getElem?_eq_some_iff.mpr ⟨hj.1, hj.2⟩ -- index facts
      rw [List.getElem?_zip_eq_some] at hj'
      exact ⟨j, hj'.1, hj'.2⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨(q.1, some q.2), List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩), rfl⟩

theorem filterMap_zip_fst_sublist {α β : Type _} :
    ∀ (ps : List α) (os : List (Option β)), List.Sublist (((ps.zip os).filterMap fun (p, o) => o.map (p, ·)).map (·.1)) ps
  | [], _ => by simp
  | _ :: _, [] => by simp
  | p :: ps, o :: os => by
    cases o with
    | none => simpa [List.zip_cons_cons, List.filterMap_cons] using (filterMap_zip_fst_sublist ps os).cons p
    | some b => simpa [List.zip_cons_cons, List.filterMap_cons] using (filterMap_zip_fst_sublist ps os).cons₂ p

/-- The parameters in registers are among the parameters, in order. -/
theorem paramSrcs_fst_sublist (params : List (Bits × Mx.VReg)) (fl : List Bool) :
    List.Sublist ((paramSrcs params fl).map (·.1)) params :=
  filterMap_zip_fst_sublist params (argSrcs fl)

theorem paramSrcs_mem_params {params : List (Bits × Mx.VReg)} {fl : List Bool} {q : (Bits × Mx.VReg) × ArgSrc}
    (h : q ∈ paramSrcs params fl) : q.1 ∈ params :=
  (paramSrcs_fst_sublist params fl).subset (List.mem_map_of_mem h)

theorem filter_getElem?_count {α : Type _} (p : α → Bool) :
    ∀ (l : List α) {i : Nat} {y : α}, l[i]? = some y → p y = true →
      (l.filter p)[((l.map p).take i).count true]? = some y
  | [], _, _, h, _ => by simp at h
  | x :: l, 0, y, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [List.filter_cons, hp]
  | x :: l, i + 1, y, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filter_getElem?_count p l h hp
    cases hx : p x
    · simp [List.filter_cons, hx, List.take_succ_cons, ih]
    · simp only [List.filter_cons, hx, ite_true, List.map_cons, List.take_succ_cons, List.count_cons, beq_self_eq_true,
        ite_true]
      simpa using ih

theorem count_map_not (l : List Mx.Arg) (i : Nat) :
    ((l.map (!·.flt)).take i).count true = ((l.map (·.flt)).take i).count false := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp
    | succ i => cases hx : x.flt <;> simp [List.count_cons, hx, ih]

/-- **The `g`-th INTEGER argument** is the argument at index `i` of
class INTEGER, `g` the number of INTEGER ones before it. -/
theorem intArgs_getElem? {args : List Mx.Arg} {i : Nat} {y : Mx.Arg} (h : args[i]? = some y) (hf : y.flt = false) :
    (intArgs args)[((args.map (·.flt)).take i).count false]? = some y := by
  rw [← count_map_not]
  exact filter_getElem?_count (!·.flt) args h (by simp [hf])

/-- **The `k`-th SSE argument** is the argument at index `i` of class
SSE, `k` the number of SSE ones before it. -/
theorem sseArgs_getElem? {args : List Mx.Arg} {i : Nat} {y : Mx.Arg} (h : args[i]? = some y) (hf : y.flt = true) :
    (sseArgs args)[((args.map (·.flt)).take i).count true]? = some y :=
  filter_getElem?_count (fun x : Mx.Arg => x.flt) args h hf

theorem intArgs_length (args : List Mx.Arg) : (intArgs args).length = (args.map (·.flt)).count false := by
  induction args with
  | nil => rfl
  | cons x l ih => cases hx : x.flt <;> simp [intArgs, List.filter_cons, hx, List.count_cons] at ih ⊢ <;> omega

theorem sseArgs_length (args : List Mx.Arg) : (sseArgs args).length = (args.map (·.flt)).count true := by
  induction args with
  | nil => rfl
  | cons x l ih => cases hx : x.flt <;> simp [sseArgs, List.filter_cons, hx, List.count_cons] at ih ⊢ <;> omega

theorem xmmRegs_nodup : xmmRegs.Nodup := by decide

/-- **Every parameter has a register, or is an INTEGER one on the
stack**, when the classes fit the banks (`regsFit`: at most eight SSE
ones): an SSE parameter, or an INTEGER one among the first six, has a
register; an INTEGER one past the sixth has none. -/
theorem argSrcs_split {fl : List Bool} (hfit : regsFit fl = true) {j : Nat} {b : Bool} (hb : fl[j]? = some b) :
    (∃ q, (argSrcs fl)[j]? = some (some q)) ∨
      (b = false ∧ Backend.X64.argRegs.length ≤ (fl.take j).count false ∧ (argSrcs fl)[j]? = some none) := by
  simp only [regsFit, Bool.and_eq_true, decide_eq_true_eq] at hfit
  rw [argSrcs_getElem?, hb]
  have hlt := VerifiedCC.Target.AbiClassify.count_take_lt hb
  cases b with
  | true =>
    have : (fl.take j).count true < xmmRegs.length := by have := hfit.2; unfold maxSse at this; omega
    exact .inl ⟨_, by simp [List.getElem?_eq_getElem this]; rfl⟩
  | false =>
    by_cases h6 : (fl.take j).count false < Backend.X64.argRegs.length
    · exact .inl ⟨_, by simp [List.getElem?_eq_getElem h6]; rfl⟩
    · refine .inr ⟨rfl, by omega, ?_⟩
      simp [List.getElem?_eq_none (Nat.le_of_not_lt h6)]

/-- The `k`-th INTEGER parameter is at an index `j` of the parameters,
of class INTEGER, with `k` INTEGER ones before it. -/
theorem intParams_getElem? : ∀ {ps : List (Bits × Mx.VReg)} {fl : List Bool} {k : Nat} {p : Bits × Mx.VReg},
    (intParams ps fl)[k]? = some p ↔
      ∃ j, ps[j]? = some p ∧ fl[j]? = some false ∧ (fl.take j).count false = k
  | [], fl, k, p => by simp [intParams]
  | _ :: _, [], k, p => by simp [intParams]
  | q :: ps, b :: fl, k, p => by
    have ih := @intParams_getElem? ps fl
    have hc : intParams (q :: ps) (b :: fl) = if b then intParams ps fl else q :: intParams ps fl := by
      cases b <;> simp [intParams]
    rw [hc]
    constructor
    · intro h
      cases b with
      | true =>
        obtain ⟨j, h1, h2, h3⟩ := ih.1 h
        exact ⟨j + 1, by simpa using h1, by simpa using h2, by simpa [List.count_cons] using h3⟩
      | false =>
        cases k with
        | zero => simp at h; subst h; exact ⟨0, rfl, rfl, rfl⟩
        | succ k =>
          obtain ⟨j, h1, h2, h3⟩ := ih.1 (by simpa using h)
          exact ⟨j + 1, by simpa using h1, by simpa using h2, by simp [List.count_cons, h3]⟩
    · rintro ⟨j, h1, h2, h3⟩
      cases j with
      | zero =>
        simp at h1 h2 h3; subst h1; subst h2; subst h3; simp
      | succ j =>
        simp only [List.getElem?_cons_succ, List.take_succ_cons, List.count_cons] at h1 h2 h3
        cases b with
        | true => simpa using ih.2 ⟨j, h1, h2, by simpa using h3⟩
        | false =>
          simp only [beq_self_eq_true, ite_true] at h3
          rw [← h3]; simpa using ih.2 ⟨j, h1, h2, rfl⟩

/-- The `k`-th stack parameter is at an index `j` of the parameters, an
INTEGER one with `6 + k` INTEGER ones before it, so with no register
(`argSrcs`). -/
theorem stackParams_getElem? {ps : List (Bits × Mx.VReg)} {fl : List Bool} {k : Nat} {p : Bits × Mx.VReg} :
    (stackParams ps fl)[k]? = some p ↔
      ∃ j, ps[j]? = some p ∧ fl[j]? = some false ∧ (fl.take j).count false = Backend.X64.argRegs.length + k := by
  rw [stackParams, List.getElem?_drop, intParams_getElem?]

theorem argSrcs_of_stack {fl : List Bool} {j k : Nat} (hb : fl[j]? = some false)
    (hc : (fl.take j).count false = Backend.X64.argRegs.length + k) : (argSrcs fl)[j]? = some none := by
  rw [argSrcs_getElem?, hb]
  simp [hc, List.getElem?_eq_none (show Backend.X64.argRegs.length ≤ Backend.X64.argRegs.length + k by omega)]

theorem stackParams_mem {ps : List (Bits × Mx.VReg)} {fl : List Bool} {p : Bits × Mx.VReg}
    (h : p ∈ stackParams ps fl) : p ∈ ps := by
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem h
  obtain ⟨j, hj, -⟩ := stackParams_getElem?.mp (List.getElem?_eq_some_iff.mpr ⟨hk, hk'⟩)
  exact List.mem_of_getElem? hj

theorem intParams_sublist : ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool), List.Sublist (intParams ps fl) ps
  | [], _ => by simp [intParams]
  | _ :: _, [] => by simp [intParams]
  | q :: ps, b :: fl => by
    have ih := intParams_sublist ps fl
    cases b <;> simp [intParams] at ih ⊢ <;> first | exact ih | exact ih.cons q

theorem stackParams_sublist (ps : List (Bits × Mx.VReg)) (fl : List Bool) : List.Sublist (stackParams ps fl) ps :=
  (List.drop_sublist _ _).trans (intParams_sublist ps fl)

/-- A parameter in a register and one on the stack are different
parameters, so of different registers when the parameters' registers
are distinct. -/
theorem paramSrcs_stack_ne {ps : List (Bits × Mx.VReg)} {fl : List Bool} (hnd : (ps.map (·.2)).Nodup)
    {q : (Bits × Mx.VReg) × ArgSrc} (hq : q ∈ paramSrcs ps fl) {p : Bits × Mx.VReg} (hp : p ∈ stackParams ps fl) :
    q.1.2 ≠ p.2 := by
  intro he
  obtain ⟨j, hj, hsj⟩ := mem_paramSrcs.mp hq
  obtain ⟨k, hk, hk'⟩ := List.getElem_of_mem hp
  obtain ⟨j', hj', hb', hc'⟩ := stackParams_getElem?.mp (List.getElem?_eq_some_iff.mpr ⟨hk, hk'⟩)
  have hs' := argSrcs_of_stack hb' hc'
  have hjj : j = j' := by
    have h1 : (ps.map (·.2))[j]? = some q.1.2 := by simp [hj]
    have h2 : (ps.map (·.2))[j']? = some p.2 := by simp [hj']
    rw [he] at h1
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h1).1 hnd).mp (h1.trans h2.symm)
  subst hjj
  rw [hsj] at hs'; cases hs'

/-- An SSE argument register is one of `%xmm0`-`%xmm7`. -/
theorem argSrcs_xmm {fl : List Bool} {j : Nat} {r : RegMm} (h : (argSrcs fl)[j]? = some (some (.xmm r))) :
    r ∈ xmmRegs := by
  rw [argSrcs_getElem?] at h
  cases hb : fl[j]? with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    cases b <;> simp only [Option.map_some, Option.some.injEq, ite_true, Bool.false_eq_true, ite_false] at h
    · cases hg : Backend.X64.argRegs[(fl.take j).count false]? <;> rw [hg] at h <;> cases h
    · cases hg : xmmRegs[(fl.take j).count true]? with
      | none => rw [hg] at h; cases h
      | some r' => rw [hg] at h; cases h; exact List.mem_of_getElem? hg

/-- An INTEGER argument register is one of `argRegs`. -/
theorem argSrcs_gpr {fl : List Bool} {j : Nat} {r : Reg64} (h : (argSrcs fl)[j]? = some (some (.gpr r))) :
    r ∈ Backend.X64.argRegs := by
  rw [argSrcs_getElem?] at h
  cases hb : fl[j]? with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    cases b <;> simp only [Option.map_some, Option.some.injEq, ite_true, Bool.false_eq_true, ite_false] at h
    · cases hg : Backend.X64.argRegs[(fl.take j).count false]? with
      | none => rw [hg] at h; cases h
      | some r' => rw [hg] at h; cases h; exact List.mem_of_getElem? hg
    · cases hg : xmmRegs[(fl.take j).count true]? <;> rw [hg] at h <;> cases h

/-- The vector registers' low halves, kept with the SSE argument
registers (`ZKeep`). -/
theorem xlo_of_zkeep {s d : MachineData} (h : ZKeep s d) {r : RegMm} (hr : r ∈ xmmRegs) : xlo d r = xlo s r := by
  unfold xlo; rw [h r hr]

/-- The low `w ≤ 64` bits of the `k`-th SSE argument register
(`AbiClassify.xmmVal`) are those of `xlo`. -/
theorem xmmVal_xlo_at (d : MachineData) {k : Nat} {r : RegMm} (hk : xmmRegs[k]? = some r) (w : Nat)
    (hw : w ≤ 64) : VerifiedCC.Target.AbiClassify.xmmVal d k % 2 ^ w = ((xlo d r).setWidth w).toNat := by
  have key : ∀ x : BitVec 512, (x.setWidth 128).toNat % 2 ^ w = ((x.setWidth 64).setWidth w).toNat := by
    intro x
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show w ≤ 128 by omega)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [xmmRegs] at hk <;> subst hk
  · exact key (d.zmms.get512 .mm0)
  · exact key (d.zmms.get512 .mm1)
  · exact key (d.zmms.get512 .mm2)
  · exact key (d.zmms.get512 .mm3)
  · exact key (d.zmms.get512 .mm4)
  · exact key (d.zmms.get512 .mm5)
  · exact key (d.zmms.get512 .mm6)
  · exact key (d.zmms.get512 .mm7)

end VerifiedCC.Proof.Emit
