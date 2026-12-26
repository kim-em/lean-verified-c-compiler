/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Alloc.Lookup

/-!
# Renamed instructions compute what the originals compute

docs/design/SSA.md, section 5.5 (A3). For activations `a'` (running the
renamed function) and `a` (the original) that agree on every field but
the registers (`Same`), and register files with `a'.regs (σ v) = a.regs v`
for every register an instruction reads, the renamed instruction has the
original's outcome (`ExecRel`): undefined or stuck alike, or the same
memory and the same values written, to `σ d` for each definition `d`.
Likewise for the parameters of a call (`ArgsIn`) and of an edge
(`assignParams`).
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx

/-- Two activations that differ at most in their function's registers. -/
structure Same (a' a : Act) : Prop where
  unit : a'.unit = a.unit
  base : a'.base = a.base
  frame : a'.frame = a.frame
  outSP : a'.outSP = a.outSP
  heap : a'.heap = a.heap
  slots : a'.fn.slots = a.fn.slots
  sig : a'.fn.sig = a.fn.sig
  va : a'.fn.va = a.fn.va
  vaOut : a'.vaOut = a.vaOut
  sp : a'.sp = a.sp
  dyn : a'.dyn = a.dyn
  tables : a'.fn.tables = a.fn.tables

theorem Same.reserved {a' a : Act} (h : Same a' a) : a'.reserved = a.reserved := by
  funext x
  unfold Act.reserved Act.inSlot Act.inVa Act.inOut Act.inDyn
  rw [h.sp, h.base, h.slots, h.frame, h.va, h.vaOut, h.dyn]

theorem Same.volSlotB {a' a : Act} (h : Same a' a) : a'.volSlotB = a.volSlotB := by
  funext x
  simp only [Act.volSlotB, h.tables, h.unit, h.slots, h.frame, h.base]

/-! ### The dynamic stack (docs/design/VLA.md section 4.5) -/

theorem Same.push {a' a : Act} (h : Same a' a) (b : Nat) (mk : Option Nat) (ρ' ρ : Regs) :
    Same { a'.push b mk with regs := ρ' } { a.push b mk with regs := ρ } :=
  ⟨h.unit, h.base, h.frame, h.outSP, h.heap, h.slots, h.sig, h.va, h.vaOut,
    by simp only [Act.push, h.sp, h.frame], by simp only [Act.push, h.sp, h.dyn], h.tables⟩

theorem Same.release {a' a : Act} (h : Same a' a) (v : Nat) (rest : List Dyn) :
    Same { a' with sp := v, dyn := rest } { a with sp := v, dyn := rest } :=
  ⟨h.unit, h.base, h.frame, h.outSP, h.heap, h.slots, h.sig, h.va, h.vaOut, rfl, rfl, h.tables⟩

theorem Instr.dynSizeReg_rename (σ : VReg → VReg) (i : Mx.Instr) : (i.rename σ).dynSizeReg = i.dynSizeReg.map σ := by
  cases i <;> rfl

theorem Instr.dynSizeReg_uses {i : Mx.Instr} {n : VReg} (h : i.dynSizeReg = some n) : n ∈ i.uses := by
  cases i <;> simp_all [Instr.dynSizeReg, Instr.uses]

theorem Instr.rename_dynAlloc_inv {σ : VReg → VReg} {i : Mx.Instr} {d mk n : VReg} (h : i.rename σ = .dynAlloc d mk n) :
    ∃ d0 mk0 n0, i = .dynAlloc d0 mk0 n0 ∧ d = σ d0 ∧ mk = σ mk0 ∧ n = σ n0 := by
  cases i <;> cases h; exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem Instr.rename_alloca_inv {σ : VReg → VReg} {i : Mx.Instr} {d n : VReg} (h : i.rename σ = .alloca d n) :
    ∃ d0 n0, i = .alloca d0 n0 ∧ d = σ d0 ∧ n = σ n0 := by
  cases i <;> cases h; exact ⟨_, _, rfl, rfl, rfl⟩

theorem Instr.rename_release_inv {σ : VReg → VReg} {i : Mx.Instr} {mk : VReg} (h : i.rename σ = .release mk) :
    ∃ mk0, i = .release mk0 ∧ mk = σ mk0 := by
  cases i <;> cases h; exact ⟨_, rfl, rfl⟩

variable {σ : VReg → VReg}

/-! ### Operands -/

theorem baseVal_rename (FL : Bridge.FlatLayout) {a' a : Act} (hs : Same a' a) (b : Base)
    (hu : ∀ r, b = .reg r → a'.regs (σ r) = a.regs r) : baseVal FL a' (b.rename σ) = baseVal FL a b := by
  cases b with
  | reg r => simp [Base.rename, baseVal, hu r rfl]
  | slot s => simp [Base.rename, baseVal, hs.frame, hs.base]
  | sym g => simp [Base.rename, baseVal, hs.unit]
  | regSave | inArgs => simp [Base.rename, baseVal, hs.frame, hs.base]

theorem addrOf_rename (FL : Bridge.FlatLayout) {a' a : Act} (hs : Same a' a) (x : Addr)
    (hu : ∀ v ∈ x.vregs, a'.regs (σ v) = a.regs v) : addrOf FL a' (x.rename σ) = addrOf FL a x := by
  rcases x with ⟨b, i, d⟩
  have hb : baseVal FL a' (b.rename σ) = baseVal FL a b :=
    baseVal_rename FL hs b fun r hr => hu r (by subst hr; simp [Addr.vregs])
  unfold addrOf Addr.rename
  simp only [hb]
  cases i with
  | none => rfl
  | some p =>
    rcases p with ⟨r, sc⟩
    have := hu r (by simp [Addr.vregs])
    simp [this]

theorem readOp_rename (FL : Bridge.FlatLayout) (R : Nat → Bool) {a' a : Act} (hs : Same a' a) (m : FMem)
    (w : Bits) (o : Opnd) (hu : ∀ v ∈ o.vregs, a'.regs (σ v) = a.regs v) :
    readOp FL R a' m w (o.rename σ) = readOp FL R a m w o := by
  cases o with
  | reg r => simp [Opnd.rename, readOp, hu r (by simp [Opnd.vregs])]
  | imm v => rfl
  | mem x =>
    simp only [Opnd.rename, readOp]
    rw [addrOf_rename FL hs x hu]

/-! ### Register updates -/

/-- `ρ'` and `ρ` are `ρ₀'` and `ρ₀` updated at the definitions `defs`
(at `σ d` for `ρ'`), with the same values. -/
structure Upd (σ : VReg → VReg) (ds : List VReg) (ρ₀' ρ₀ ρ' ρ : Regs) : Prop where
  defs : ∀ v ∈ ds, ρ' (σ v) = ρ v
  keep : ∀ v, v ∉ ds → ρ v = ρ₀ v
  keep' : ∀ w, (∀ d ∈ ds, σ d ≠ w) → ρ' w = ρ₀' w

theorem upd_none (ρ₀' ρ₀ : Regs) : Upd σ [] ρ₀' ρ₀ ρ₀' ρ₀ :=
  ⟨by simp, fun _ _ => rfl, fun _ _ => rfl⟩

theorem upd_set (ρ₀' ρ₀ : Regs) (d : VReg) (x : BitVec 64) :
    Upd σ [d] ρ₀' ρ₀ (ρ₀'.set (σ d) x) (ρ₀.set d x) where
  defs v hv := by simp at hv; subst hv; simp [Regs.set]
  keep v hv := by simp at hv; simp [Regs.set, hv]
  keep' w hw := by
    have : σ d ≠ w := hw d (by simp)
    simp [Regs.set, Ne.symm this]

theorem upd_set2 (ρ₀' ρ₀ : Regs) (q r : VReg) (x y : BitVec 64) (hqr : r ≠ q → σ q ≠ σ r) :
    Upd σ [q, r] ρ₀' ρ₀ ((ρ₀'.set (σ q) x).set (σ r) y) ((ρ₀.set q x).set r y) where
  defs v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · by_cases h : r = v
      · subst h; simp [Regs.set]
      · have := hqr h
        simp [Regs.set, Ne.symm h, this]
    · simp [Regs.set]
  keep v hv := by simp at hv; simp [Regs.set, hv.1, hv.2]
  keep' w hw := by
    have h1 : σ q ≠ w := hw q (by simp)
    have h2 : σ r ≠ w := hw r (by simp)
    simp [Regs.set, Ne.symm h1, Ne.symm h2]

/-- The outcomes of a renamed instruction and of the original. -/
def ExecRel (σ : VReg → VReg) (defs : List VReg) (ρ₀' ρ₀ : Regs) : Res (Regs × FMem) → Res (Regs × FMem) → Prop
  | .ok (ρ', m₁), .ok (ρ, m₂) => m₁ = m₂ ∧ Upd σ defs ρ₀' ρ₀ ρ' ρ
  | .wrong, .wrong => True
  | .stuck, .stuck => True
  | _, _ => False

theorem exec_renU (S : Func → VReg → VReg) (P : List Mx.Unit) (FL : Bridge.FlatLayout) :
    exec (P.map (renU S)) FL = exec P FL := by
  funext R a m i
  cases i <;> simp only [exec, writable_renU]

theorem res_ok_bind {α β : Type} (x : α) (f : α → Res β) : (Res.ok x >>= f) = f x := rfl

theorem res_ofOption_some {α : Type} (x : α) : Res.ofOption (some x) = .ok x := rfl

theorem low_eq {w : Bits} {x y : BitVec 64} (h : x = y) : low w x = low w y := by rw [h]

/-- **A renamed instruction computes what the original computes.** -/
theorem exec_rename (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R : Nat → Bool) {a' a : Act} (hs : Same a' a)
    (m : FMem) (i : Mx.Instr) (hu : ∀ v ∈ i.uses, a'.regs (σ v) = a.regs v)
    (hinj : ∀ d ∈ i.defs, ∀ v ∈ i.defs, v ≠ d → σ d ≠ σ v) :
    ExecRel σ i.defs a'.regs a.regs (exec P FL R a' m (i.rename σ)) (exec P FL R a m i) := by
  cases i with
  | mov w d s =>
    simp only [Instr.rename, exec]
    rw [readOp_rename FL R hs m w s (by simpa [Instr.uses] using hu)]
    cases readOp FL R a m w s <;> first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | store w x s =>
    simp only [Instr.rename, exec]
    have hu' : ∀ v ∈ x.vregs ++ s.vregs, a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [readOp_rename FL R hs m w s (fun v hv => hu' v (List.mem_append_right _ hv)),
      addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap]
    cases readOp FL R a m w s with
    | ok v =>
      cases addrOf FL a x with
      | none => trivial
      | some p =>
        simp only [res_ok_bind, res_ofOption_some]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w v) with
        | ok m' => exact ⟨rfl, upd_none _ _⟩
        | wrong => trivial
        | stuck => trivial
    | wrong => trivial
    | stuck => trivial
  | movx e w d s =>
    simp only [Instr.rename, exec]
    rw [readOp_rename FL R hs m w s (by simpa [Instr.uses] using hu)]
    cases readOp FL R a m w s <;> first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | lea d x =>
    simp only [Instr.rename, exec]
    rw [addrOf_rename FL hs x (by simpa [Instr.uses] using hu)]
    cases addrOf FL a x with
    | none => trivial
    | some p => exact ⟨rfl, upd_set _ _ _ _⟩
  | alu op w d x y =>
    simp only [Instr.rename, exec]
    have hx : a'.regs (σ x) = a.regs x := hu x (by simp [Instr.uses])
    rw [readOp_rename FL R hs m w y (fun v hv => hu v (by simp [Instr.uses, hv])), hx]
    cases readOp FL R a m w y <;> first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | neg w d x =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses])]
    exact ⟨rfl, upd_set _ _ _ _⟩
  | not w d x =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses])]
    exact ⟨rfl, upd_set _ _ _ _⟩
  | div sg w q r x y =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses]), hu y (by simp [Instr.uses])]
    split
    · trivial
    split
    · trivial
    cases q with
    | none =>
      cases r with
      | none => exact ⟨rfl, upd_none _ _⟩
      | some r => exact ⟨rfl, upd_set _ _ _ _⟩
    | some q =>
      cases r with
      | none => exact ⟨rfl, upd_set _ _ _ _⟩
      | some r =>
        refine ⟨rfl, upd_set2 _ _ q r _ _ fun h => hinj q (by simp [Instr.defs]) r (by simp [Instr.defs]) h⟩
  | shift op w d x c =>
    simp only [Instr.rename, exec]
    have hx : a'.regs (σ x) = a.regs x := hu x (by simp [Instr.uses])
    rw [readOp_rename FL R hs m .b8 c (fun v hv => hu v (by simp [Instr.uses, hv])), hx]
    cases readOp FL R a m .b8 c <;> first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | setcc w c d x y =>
    simp only [Instr.rename, exec]
    have hx : a'.regs (σ x) = a.regs x := hu x (by simp [Instr.uses])
    rw [readOp_rename FL R hs m w y (fun v hv => hu v (by simp [Instr.uses, hv])), hx]
    cases readOp FL R a m w y <;> first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | fbin f op d x y =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses]), hu y (by simp [Instr.uses])]
    exact ⟨rfl, upd_set _ _ _ _⟩
  | fneg f d x =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses])]
    cases Res.ofOption ((C.fltNeg f (fltVal f (fget f (a.regs x)))).bind (fltBits f)) <;>
      first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | fcvt f f' d x =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses])]
    exact ⟨rfl, upd_set _ _ _ _⟩
  | itof w sg f d x =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses])]
    cases Res.ofOption (fltBits f (intToFltS sg f (ival sg (low w (a.regs x))))) <;>
      first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | ftoi f w sg d x =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses])]
    cases Res.ofOption (fltToIntS w sg f (fltVal f (fget f (a.regs x)))) <;>
      first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | fsetcc f op d x y =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses]), hu y (by simp [Instr.uses])]
    cases Res.ofOption (C.fltCmp f op.op (fltVal f (fget f (a.regs x))) (fltVal f (fget f (a.regs y)))) <;>
      first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | ftest f d x =>
    simp only [Instr.rename, exec]
    rw [hu x (by simp [Instr.uses])]
    cases Res.ofOption (C.fltTruth (fltVal f (fget f (a.regs x)))) <;>
      first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | call f args ret => trivial
  | callInd f args ret => trivial
  | vload _ _ _ => trivial
  | vstore _ _ _ => trivial
  | aload w d x =>
    simp only [Instr.rename, exec]
    have hr := readOp_rename FL R hs m w (.mem x) (by simpa [Instr.uses, Opnd.vregs] using hu)
    simp only [Opnd.rename] at hr
    rw [hr]
    cases readOp FL R a m w (.mem x) <;> first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
  | astore w o x s =>
    simp only [Instr.rename, exec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap,
      hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs s)) <;>
        first | trivial | exact ⟨rfl, upd_none _ _⟩
  | axchg w d x s =>
    simp only [Instr.rename, exec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap,
      hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes with
      | ok bs =>
        simp only [res_ok_bind]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs s)) <;>
          first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
      | wrong => trivial
      | stuck => trivial
  | axadd sb w d x s =>
    simp only [Instr.rename, exec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap,
      hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes with
      | ok bs =>
        simp only [res_ok_bind]
        split <;> (
          cases storeBytes R (fun x => !writable P FL a.heap x) m p _ <;>
            first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩)
      | wrong => trivial
      | stuck => trivial
  | aloop op w d x s =>
    simp only [Instr.rename, exec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap,
      hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes with
      | ok bs =>
        simp only [res_ok_bind]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p _ <;>
          first | trivial | exact ⟨rfl, upd_set _ _ _ _⟩
      | wrong => trivial
      | stuck => trivial
  | alock op w x s =>
    simp only [Instr.rename, exec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap,
      hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes with
      | ok bs =>
        simp only [res_ok_bind]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p _ <;>
          first | trivial | exact ⟨rfl, upd_none _ _⟩
      | wrong => trivial
      | stuck => trivial
  | afence => exact ⟨rfl, upd_none _ _⟩
  | dynAlloc _ _ _ => trivial
  | alloca _ _ => trivial
  | release _ => trivial

/-! ### Volatile accesses -/

/-- The outcomes of a renamed volatile access and of the original. -/
def VExecRel (σ : VReg → VReg) (defs : List VReg) (ρ₀' ρ₀ : Regs) :
    Res (C.Event × Regs × FMem) → Res (C.Event × Regs × FMem) → Prop
  | .ok (e₁, ρ', m₁), .ok (e₂, ρ, m₂) => e₁ = e₂ ∧ m₁ = m₂ ∧ Upd σ defs ρ₀' ρ₀ ρ' ρ
  | .wrong, .wrong => True
  | .stuck, .stuck => True
  | _, _ => False

theorem vexec_renU (S : Func → VReg → VReg) (P : List Mx.Unit) (FL : Bridge.FlatLayout) :
    vexec (P.map (renU S)) FL = vexec P FL := by
  funext R Ro a m i
  cases i <;> simp only [vexec, writable_renU]

/-- **A renamed volatile access makes the original's event**, with what
the original computes. -/
theorem vexec_rename (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R Ro : Nat → Bool) {a' a : Act} (hs : Same a' a)
    (m : FMem) (i : Mx.Instr) (hu : ∀ v ∈ i.uses, a'.regs (σ v) = a.regs v) :
    VExecRel σ i.defs a'.regs a.regs (vexec P FL R Ro a' m (i.rename σ)) (vexec P FL R Ro a m i) := by
  cases i
  case vload w d x =>
    simp only [Instr.rename, vexec]
    rw [addrOf_rename FL hs x (by simpa [Instr.uses] using hu)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes <;> first | trivial | exact ⟨rfl, rfl, upd_set _ _ _ _⟩
  case vstore w x s =>
    simp only [Instr.rename, vexec]
    have hu' : ∀ v ∈ x.vregs ++ s.vregs, a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [readOp_rename FL Ro hs m w s (fun v hv => hu' v (List.mem_append_right _ hv)),
      addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap]
    cases readOp FL Ro a m w s with
    | ok v =>
      cases addrOf FL a x with
      | none => trivial
      | some p =>
        simp only [res_ok_bind, res_ofOption_some]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w v) with
        | ok m' => exact ⟨rfl, rfl, upd_none _ _⟩
        | wrong => trivial
        | stuck => trivial
    | wrong => trivial
    | stuck => trivial
  all_goals trivial

/-! ### Atomic accesses that hit a volatile byte -/

/-- A renamed atomic access hits a volatile byte where the original does
(`atomHit`). -/
theorem atomHit_rename (FL : Bridge.FlatLayout) {a' a : Act} (hs : Same a' a) {stk' stk : List Frame}
    (hv : volByte FL a' stk' = volByte FL a stk)
    (i : Mx.Instr) (hu : ∀ v ∈ i.uses, a'.regs (σ v) = a.regs v) :
    atomHit FL a' stk' (i.rename σ) = atomHit FL a stk i := by
  cases i
  case aload w d x =>
    simp only [Instr.rename, atomHit]
    rw [addrOf_rename FL hs x (by simpa [Instr.uses, Opnd.vregs] using hu), hv]
  case astore w o x s | axchg w d x s | axadd sb w d x s | alock op w x s | aloop op w d x s =>
    simp only [Instr.rename, atomHit]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hv]
  all_goals rfl

theorem aexec_renU (S : Func → VReg → VReg) (P : List Mx.Unit) (FL : Bridge.FlatLayout) :
    aexec (P.map (renU S)) FL = aexec P FL := by
  funext R a m i
  cases i <;> simp only [aexec, writable_renU]

/-- **A renamed atomic access that hits a volatile byte makes the
original's event**, with what the original computes. -/
theorem aexec_rename (P : List Mx.Unit) (FL : Bridge.FlatLayout) (R : Nat → Bool) {a' a : Act} (hs : Same a' a)
    (m : FMem) (i : Mx.Instr) (hu : ∀ v ∈ i.uses, a'.regs (σ v) = a.regs v) :
    VExecRel σ i.defs a'.regs a.regs (aexec P FL R a' m (i.rename σ)) (aexec P FL R a m i) := by
  cases i
  case aload w d x =>
    simp only [Instr.rename, aexec]
    rw [addrOf_rename FL hs x (by simpa [Instr.uses, Opnd.vregs] using hu)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes <;> first | trivial | exact ⟨rfl, rfl, upd_set _ _ _ _⟩
  case astore w o x s =>
    simp only [Instr.rename, aexec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap, hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs s)) <;>
        first | trivial | exact ⟨rfl, rfl, upd_none _ _⟩
  case axchg w d x s =>
    simp only [Instr.rename, aexec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap, hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes with
      | ok bs =>
        simp only [res_ok_bind]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w (a.regs s)) <;>
          first | trivial | exact ⟨rfl, rfl, upd_set _ _ _ _⟩
      | wrong => trivial
      | stuck => trivial
  case axadd sb w d x s =>
    simp only [Instr.rename, aexec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap, hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes with
      | ok bs =>
        simp only [res_ok_bind]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p _ <;>
          first | trivial | exact ⟨rfl, rfl, upd_set _ _ _ _⟩
      | wrong => trivial
      | stuck => trivial
  case alock op w x s =>
    simp only [Instr.rename, aexec]
    have hu' : ∀ v ∈ x.vregs ++ [s], a'.regs (σ v) = a.regs v := by simpa [Instr.uses] using hu
    rw [addrOf_rename FL hs x (fun v hv => hu' v (List.mem_append_left _ hv)), hs.heap, hu' s (by simp)]
    cases addrOf FL a x with
    | none => trivial
    | some p =>
      simp only [res_ok_bind, res_ofOption_some]
      cases loadBytes R m p w.bytes with
      | ok bs =>
        simp only [res_ok_bind]
        cases storeBytes R (fun x => !writable P FL a.heap x) m p _ <;>
          first | trivial | exact ⟨rfl, rfl, upd_none _ _⟩
      | wrong => trivial
      | stuck => trivial
  all_goals trivial

/-! ### Calls -/

theorem abiArgs_rename {ρ' ρ : Regs} (args : List Arg) (h : ∀ x ∈ args, ρ' (σ x.reg) = ρ x.reg) :
    abiArgs ρ' (args.map (Arg.rename σ)) = abiArgs ρ args := by
  unfold abiArgs
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp [Arg.rename, h x hx]

theorem argsFit_rename : ∀ (ps : List (Bits × VReg)) (fl : List Bool) (vs : List C.AbiVal),
    argsFit (ps.map fun p => (p.1, σ p.2)) fl vs = argsFit ps fl vs
  | [], fl, vs => by cases fl <;> cases vs <;> rfl
  | _ :: _, [], vs => by cases vs <;> rfl
  | (w, r) :: ps, b :: fl, [] => by cases b <;> rfl
  | (w, r) :: ps, b :: fl, v :: vs => by
    cases b <;> cases v <;> simp only [List.map_cons, argsFit] <;> rw [argsFit_rename ps fl vs]

theorem argsIn_rename {ρ' : Regs} : ∀ (ps : List (Bits × VReg)) (vs : List C.AbiVal),
    ArgsIn (ps.map fun p => (p.1, σ p.2)) vs ρ' ↔ ArgsIn ps vs (fun v => ρ' (σ v))
  | [], [] => Iff.rfl
  | [], _ :: _ => Iff.rfl
  | _ :: _, [] => Iff.rfl
  | (w, r) :: ps, .mk n x :: vs => by
    simp only [List.map_cons, ArgsIn]
    rw [argsIn_rename ps vs]
  | (w, r) :: ps, .sse n x :: vs => by
    simp only [List.map_cons, ArgsIn]
    rw [argsIn_rename ps vs]
  | _ :: _, .agg _ :: _ => Iff.rfl
  | _ :: _, .unread _ _ :: _ => Iff.rfl

theorem argsIn_congr {ρ₁ ρ₂ : Regs} : ∀ (ps : List (Bits × VReg)) (vs : List C.AbiVal),
    (∀ p ∈ ps, ρ₁ p.2 = ρ₂ p.2) → ArgsIn ps vs ρ₁ → ArgsIn ps vs ρ₂
  | [], [], _, h => h
  | [], _ :: _, _, h => h
  | _ :: _, [], _, h => h
  | (w, r) :: ps, .mk n x :: vs, he, h => by
    obtain ⟨hn, hx, hr⟩ := h
    refine ⟨hn, ?_, argsIn_congr ps vs (fun p hp => he p (List.mem_cons_of_mem _ hp)) hr⟩
    rw [← he (w, r) List.mem_cons_self]; exact hx
  | (w, r) :: ps, .sse n x :: vs, he, h => by
    obtain ⟨hn, hx, hr⟩ := h
    refine ⟨hn, ?_, argsIn_congr ps vs (fun p hp => he p (List.mem_cons_of_mem _ hp)) hr⟩
    rw [← he (w, r) List.mem_cons_self]; exact hx

/-- Registers for the renamed parameters from registers for the original
ones, when the renaming separates the parameters. -/
theorem argsIn_lift (ps : List (Bits × VReg)) (vs : List C.AbiVal) (ρ : Regs)
    (hinj : ∀ p ∈ ps.map (·.2), ∀ v ∈ ps.map (·.2), v ≠ p → σ p ≠ σ v) (h : ArgsIn ps vs ρ) :
    ∃ ρ', ArgsIn (ps.map fun p => (p.1, σ p.2)) vs ρ' := by
  classical
  let ρ' : Regs := fun r => if hr : ∃ p ∈ ps.map (·.2), σ p = r then ρ (Classical.choose hr) else 0
  refine ⟨ρ', (argsIn_rename ps vs).mpr (argsIn_congr ps vs ?_ h)⟩
  intro p hp
  have hp' : p.2 ∈ ps.map (·.2) := List.mem_map.mpr ⟨p, hp, rfl⟩
  have hr : ∃ q ∈ ps.map (·.2), σ q = σ p.2 := ⟨p.2, hp', rfl⟩
  show ρ p.2 = (if hr : ∃ q ∈ ps.map (·.2), σ q = σ p.2 then ρ (Classical.choose hr) else 0)
  split
  case isFalse hn => exact absurd hr hn
  obtain ⟨hm, he⟩ := Classical.choose_spec hr
  have : Classical.choose hr = p.2 :=
    Classical.byContradiction fun hne => hinj p.2 hp' _ hm hne he.symm
  rw [this]

/-! ### Edges -/

theorem assignParams_rename {ρ' ρ : Regs} (v : VReg) :
    ∀ (ps : List VReg) (vs : List (BitVec 64)), ps.length = vs.length →
      (∀ p ∈ ps, σ p = σ v → p = v) → (v ∉ ps → ρ' (σ v) = ρ v) →
      assignParams ρ' (ps.map σ) vs (σ v) = assignParams ρ ps vs v
  | [], [], _, _, h => h (by simp)
  | p :: ps, x :: vs, hl, hi, h => by
    simp only [List.map_cons, assignParams, Regs.set]
    by_cases hv : v = p
    · subst hv; simp
    · have : σ v ≠ σ p := fun he => hv (hi p List.mem_cons_self he.symm).symm
      simp only [this, hv, ↓reduceIte]
      exact assignParams_rename v ps vs (by simpa using hl) (fun q hq => hi q (List.mem_cons_of_mem _ hq))
        (fun hn => h (by simp [hv, hn]))

end VerifiedCC.Proof.Alloc
