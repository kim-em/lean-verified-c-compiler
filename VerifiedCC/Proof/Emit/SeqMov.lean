/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Home
import VerifiedCC.Backend.X64.Seq

/-!
# Emission proof toolkit: addresses, operands and the moves

`SeqWp` theorems for the sequences of `Backend/X64/Seq.lean` that move
values:

* `seq_addr`: `c.addr a` leaves the address of `a` in `rcx`
  (`AddrVal`: base + index * scale + displacement), changing only `rcx`
  and `rdx`.
* `seq_loadAt`, `seq_storeAt`: the `w`-bit access at `[rcx]`.
* `seq_ldOp`: `c.ldOp w R o` leaves the operand's value (`OpVal`) in `R`,
  changing only `R`, `rcx`, `rdx`.
* `seq_zext`, `seq_sextRax`: the extensions, as `Val.zext`/`Val.sext`.
* `seq_mov`, `seq_movx`, `seq_lea`, `seq_store`: the `c.instr` sequences
  of these instructions.

Homes are read through `HomeVal`; a home that a sequence reads after it
has written scratch registers must not be one of them (`HomeOut`,
`AddrOut`); a home written is described by `StoredHome`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/- See `Home.lean`: `fits32 n` must stay folded for the elaborator. -/

variable {I : Image} {F : Fault → Prop}

/-! ### Register effects -/

theorem RegEffect.setReg {s : MachineData} {R : Reg64} {x : BitVec 64} {rs : List Reg64} (h : R ∈ rs) :
    RegEffect s { s with regs := s.regs.set64 R x } rs :=
  ⟨fun r hr => get64_set64_other _ (fun e => hr (by rw [e]; exact h)) _, rfl, rfl, ZKeep.refl _⟩

theorem RegEffect.setRegSt {s : MachineData} {R : Reg64} {x : BitVec 64} {st : StatusFlags} {rs : List Reg64}
    (h : R ∈ rs) : RegEffect s { s with regs := s.regs.set64 R x, status := st } rs :=
  ⟨fun r hr => get64_set64_other _ (fun e => hr (by rw [e]; exact h)) _, rfl, rfl, ZKeep.refl _⟩

theorem RegEffect.rfl' {s : MachineData} {rs : List Reg64} : RegEffect s s rs :=
  ⟨RegsKeep.refl _ _, rfl, rfl, ZKeep.refl _⟩

/-- Compose two register effects into a larger set. -/
theorem RegEffect.comp {s d e : MachineData} {rs₁ rs₂ rs : List Reg64} (h₁ : RegEffect s d rs₁)
    (h₂ : RegEffect d e rs₂) (hs₁ : ∀ r ∈ rs₁, r ∈ rs) (hs₂ : ∀ r ∈ rs₂, r ∈ rs) : RegEffect s e rs :=
  ⟨(h₁.regs.mono hs₁).trans (h₂.regs.mono hs₂), h₂.dmem.trans h₁.dmem, h₂.df.trans h₁.df, h₁.zmms.trans h₂.zmms⟩

theorem RegEffect.widen {s d : MachineData} {rs rs' : List Reg64} (h : RegEffect s d rs)
    (hs : ∀ r ∈ rs, r ∈ rs') : RegEffect s d rs' :=
  ⟨h.regs.mono hs, h.dmem, h.df, h.zmms⟩

/-! ### Homes outside a set of registers -/

/-- `v`'s home does not depend on the registers `rs`. -/
def HomeOut (c : FCtx) (v : Mx.VReg) (rs : List Reg64) : Prop :=
  match c.a.loc v with
  | .reg S => S ∉ rs
  | .spill _ => Reg64.rsp ∉ rs

theorem HomeOut.mono {c : FCtx} {v : Mx.VReg} {rs rs' : List Reg64} (h : HomeOut c v rs)
    (hs : ∀ r ∈ rs', r ∈ rs) : HomeOut c v rs' := by
  unfold HomeOut at h ⊢
  split at h
  · exact fun h' => h (hs _ h')
  · exact fun h' => h (hs _ h')

theorem HomeVal.keep {c : FCtx} {s d : MachineData} {v : Mx.VReg} {x : BitVec 64} {rs : List Reg64}
    (he : RegEffect s d rs) (ho : HomeOut c v rs) (h : HomeVal c s v x) : HomeVal c d v x := by
  unfold HomeVal at h ⊢; unfold HomeOut at ho
  split at h
  · rename_i S hS
    simp only [hS] at ho; rw [he.regs S ho]; exact h
  · rename_i k hk
    simp only [hk] at ho; rw [he.regs .rsp ho, he.dmem]; exact h

/-! ### Splitting sequences -/

theorem Spans.split {pc : Int64} {a b : Code} (h : Spans I pc (sized (a ++ b))) :
    Spans I pc (sized a) ∧ Spans I (pc + .ofNat (codeSize (sized a))) (sized b) := by
  rw [sized_append] at h; exact Spans.append.mp h

/-- Run `a`, then `b` from any state `a` may leave. -/
theorem seq_then {Q P : MachineData → Prop} {pc : Int64} {a b : Code} {s : MachineData}
    (hS : Spans I pc (sized (a ++ b)))
    (ha : ∀ {Q' : MachineData → Prop}, Spans I pc (sized a) → (∀ d, P d → Q' d) → SeqWp I F Q' pc (sized a) s)
    (hb : ∀ d, P d → Spans I (pc + .ofNat (codeSize (sized a))) (sized b) →
      SeqWp I F Q (pc + .ofNat (codeSize (sized a))) (sized b) d) :
    SeqWp I F Q pc (sized (a ++ b)) s :=
  SeqWp.append' (ha hS.split.1 fun d hd => hb d hd hS.split.2)

/-! ### `ldV` with a register effect -/

theorem seq_ldV' {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {R : Reg64}
    {v : Mx.VReg} {x : BitVec 64} (hS : Spans I pc (sized (c.ldV R v))) (hR : R ≠ .rsp)
    (hv : HomeVal c s v x) (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = x → Q d) :
    SeqWp I F Q pc (sized (c.ldV R v)) s :=
  seq_ldV hS hR hv (hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _))

/-! ### Addresses -/

/-- The value of an address base. -/
def BaseVal (c : SCtx) (I : Image) (s : MachineData) : Mx.Base → BitVec 64 → Prop
  | .reg v, b => HomeVal c.toFCtx s v b
  | .slot sl, b => b = s.regs.get64 .rsp + BitVec.ofNat 64 (c.fr.rspOff ((c.fr.slots.lookup sl).getD 0))
  | .sym g, b => ∃ a, I.addr (symLabel c.o g) = some a ∧ b = a.toBitVec

/-- The value of an index times its scale (`0` without an index). -/
def IndexVal (c : SCtx) (s : MachineData) : Option (Mx.VReg × Mx.Scale) → BitVec 64 → Prop
  | none, ix => ix = 0
  | some (v, sc), ix => ∃ y, HomeVal c.toFCtx s v y ∧ ix = y * BitVec.ofNat 64 (scaleW sc).bytes

/-- `a` addresses `A` in `s`. -/
def AddrVal (c : SCtx) (I : Image) (s : MachineData) (a : Mx.Addr) (A : BitVec 64) : Prop :=
  ∃ b ix, BaseVal c I s a.base b ∧ IndexVal c s a.index ix ∧ A = b + ix + BitVec.ofInt 64 a.disp

/-- The index's home does not depend on `rs`. -/
def IndexOut (c : SCtx) : Option (Mx.VReg × Mx.Scale) → List Reg64 → Prop
  | none, _ => True
  | some (v, _), rs => HomeOut c.toFCtx v rs

/-- The homes `a` reads do not depend on `rs`. -/
def AddrOut (c : SCtx) (a : Mx.Addr) (rs : List Reg64) : Prop :=
  (match a.base with
    | .reg v => HomeOut c.toFCtx v rs
    | .slot _ => Reg64.rsp ∉ rs
    | .sym _ => True) ∧
  IndexOut c a.index rs

theorem IndexOut.mono {c : SCtx} {ix : Option (Mx.VReg × Mx.Scale)} {rs rs' : List Reg64}
    (h : IndexOut c ix rs) (hs : ∀ r ∈ rs', r ∈ rs) : IndexOut c ix rs' := by
  cases ix with
  | none => trivial
  | some p => obtain ⟨v, sc⟩ := p; exact HomeOut.mono (c := c.toFCtx) h hs

theorem AddrVal.keep {c : SCtx} {s d : MachineData} {a : Mx.Addr} {A : BitVec 64} {rs : List Reg64}
    (he : RegEffect s d rs) (ho : AddrOut c a rs) (h : AddrVal c I s a A) : AddrVal c I d a A := by
  obtain ⟨b, ix, hb, hix, hA⟩ := h
  obtain ⟨hob, hoi⟩ := ho
  refine ⟨b, ix, ?_, ?_, hA⟩
  · cases hbase : a.base with
    | reg v => rw [hbase] at hb hob; exact HomeVal.keep he hob hb
    | slot sl =>
      rw [hbase] at hb hob; simp only [BaseVal] at hb ⊢; rw [he.regs .rsp hob]; exact hb
    | sym g => rw [hbase] at hb; exact hb
  · cases hidx : a.index with
    | none => rw [hidx] at hix; exact hix
    | some p =>
      obtain ⟨v, sc⟩ := p
      rw [hidx] at hix hoi
      obtain ⟨y, hy, rfl⟩ := hix
      exact ⟨y, hy.keep he hoi, rfl⟩

theorem eaddr_atReg0 [Kraken.Labels] [SymbolResolver] (s : MachineData) (B : Reg64) (p : Std.Rco Int64) :
    eaddr s (atReg B 0) p = s.regs.get64 B := by
  rw [eaddr_atReg]; simp

/-- The base into `rcx`. -/
theorem seq_base {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {bs : Mx.Base}
    {b : BitVec 64}
    (hS : Spans I pc (sized (match (generalizing := false) bs with
      | .reg v => c.ldV .rcx v
      | .slot sl => leaRsp .rcx (c.fr.rspOff ((c.fr.slots.lookup sl).getD 0))
      | .sym g => [leaLabel .rcx (symLabel c.o g)])))
    (hb : BaseVal c I s bs b) (hQ : ∀ d, RegEffect s d [.rcx] → d.regs.get64 .rcx = b → Q d) :
    SeqWp I F Q pc (sized (match (generalizing := false) bs with
      | .reg v => c.ldV .rcx v
      | .slot sl => leaRsp .rcx (c.fr.rspOff ((c.fr.slots.lookup sl).getD 0))
      | .sym g => [leaLabel .rcx (symLabel c.o g)])) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases bs with
  | reg v => exact seq_ldV' hS (by decide) hb hQ
  | slot sl =>
    simp only [BaseVal] at hb
    exact seq_leaRsp hS (by decide) fun st =>
      hQ _ (RegEffect.setRegSt (by simp)) (by rw [get64_set64_same, hb])
  | sym g =>
    obtain ⟨A, hA, rfl⟩ := hb
    refine SeqWp.one (wp_lea hS.head rfl (eaddr_rip _ _ _) ⟨rfl, SeqWp.nil ?_⟩)
    refine hQ _ (RegEffect.setReg (by simp)) ?_
    rw [get64_set64_same, Kraken.Labels.label!_of_label? hA]

/-- The scaled index onto `rcx`. -/
theorem seq_index {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}
    {ix : Option (Mx.VReg × Mx.Scale)} {t i : BitVec 64}
    (hS : Spans I pc (sized (match (generalizing := false) ix with
      | some (v, sc) => c.ldV .rdx v ++
          [i64 (.lea (r64 .rcx) { base := some (.reg .rcx), idx := some ⟨.rdx, scaleW sc⟩, disp := .int64 0 })]
      | none => [])))
    (ht : s.regs.get64 .rcx = t) (hi : IndexVal c s ix i)
    (hQ : ∀ d, RegEffect s d [.rcx, .rdx] → d.regs.get64 .rcx = t + i → Q d) :
    SeqWp I F Q pc (sized (match (generalizing := false) ix with
      | some (v, sc) => c.ldV .rdx v ++
          [i64 (.lea (r64 .rcx) { base := some (.reg .rcx), idx := some ⟨.rdx, scaleW sc⟩, disp := .int64 0 })]
      | none => [])) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases ix with
  | none =>
    simp only [IndexVal] at hi
    exact SeqWp.nil (hQ _ RegEffect.rfl' (by rw [ht, hi]; simp))
  | some p =>
    obtain ⟨v, sc⟩ := p
    obtain ⟨y, hy, rfl⟩ := hi
    refine seq_then (P := fun d => RegEffect s d [.rdx] ∧ d.regs.get64 .rdx = y) hS
      (fun hS1 hk => seq_ldV' hS1 (by decide) hy fun d hd hdy => hk d ⟨hd, hdy⟩) fun d ⟨hd, hdy⟩ hS2 => ?_
    refine SeqWp.one (wp_lea hS2.head rfl (eaddr_idx _ _ _ _ _) ⟨rfl, SeqWp.nil ?_⟩)
    refine hQ _ (RegEffect.comp hd (RegEffect.setReg (R := .rcx) (rs := [.rcx]) (by simp)) (by simp) (by simp)) ?_
    rw [get64_set64_same, hdy, hd.regs .rcx (by simp), ht]

/-- `ldImm R v` leaves `v` in `R`. -/
theorem seq_ldImm {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64} {v : BitVec 64}
    (hS : Spans I pc (sized (ldImm R v)))
    (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = v → Q d) :
    SeqWp I F Q pc (sized (ldImm R v)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold ldImm at hS ⊢
  by_cases hv : v = immSpecial
  · simp only [hv, ite_true] at hS ⊢
    refine SeqWp.head (wp_imm hS.head ⟨rfl, ?_⟩)
    refine SeqWp.one (wp_not64 hS.tail.head ⟨rfl, SeqWp.nil ?_⟩)
    refine hQ _ ⟨fun r hr => ?_, rfl, rfl, fun _ _ => rfl⟩ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [get64_set64_other _ hr]
    · simp only [get64_set64_same, BitVec.not_not]; exact hv.symm
  · simp only [hv, ite_false] at hS ⊢
    exact SeqWp.one (wp_imm hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩)

/-- The displacement onto `rcx`. -/
theorem seq_disp {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {disp : Int} {t : BitVec 64}
    (hS : Spans I pc (sized (if disp = 0 then []
      else if fits32 disp then [i64 (.lea (r64 .rcx) (atReg .rcx disp))]
      else ldImm .rdx (BitVec.ofInt 64 disp) ++ [i64 (.add (.reg (r64 .rcx)) (.reg (r64 .rdx)))])))
    (ht : s.regs.get64 .rcx = t)
    (hQ : ∀ d, RegEffect s d [.rcx, .rdx] → d.regs.get64 .rcx = t + BitVec.ofInt 64 disp → Q d) :
    SeqWp I F Q pc (sized (if disp = 0 then []
      else if fits32 disp then [i64 (.lea (r64 .rcx) (atReg .rcx disp))]
      else ldImm .rdx (BitVec.ofInt 64 disp) ++ [i64 (.add (.reg (r64 .rcx)) (.reg (r64 .rdx)))])) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  by_cases h0 : disp = 0
  · simp only [h0, ite_true] at hS ⊢
    exact SeqWp.nil (hQ _ RegEffect.rfl' (by rw [ht, h0]; simp))
  · simp only [h0, ite_false] at hS ⊢
    by_cases hf : fits32 disp = true
    · simp only [hf, ite_true] at hS ⊢
      refine SeqWp.one (wp_lea hS.head rfl (eaddr_atReg _ _ _ _) ⟨rfl, SeqWp.nil ?_⟩)
      exact hQ _ (RegEffect.setReg (by simp)) (by rw [get64_set64_same, ht])
    · simp only [hf, ite_false, Bool.false_eq_true] at hS ⊢
      refine seq_then (P := fun m => RegEffect s m [.rdx] ∧ m.regs.get64 .rdx = BitVec.ofInt 64 disp) hS
        (fun hS1 hk => seq_ldImm hS1 fun d h1 h2 => hk d ⟨h1, h2⟩) fun m ⟨hm, hmv⟩ hS2 => ?_
      refine SeqWp.one (wp_add64 hS2.head fun st => ⟨rfl, SeqWp.nil ?_⟩)
      refine hQ _ ⟨fun r hr => ?_, hm.dmem, hm.df, hm.zmms⟩ ?_
      · simp only [List.mem_cons, not_or] at hr
        simp only [get64_set64_other _ hr.1]
        exact hm.regs r (by simp [hr.2.1])
      · simp only [get64_set64_same]
        rw [hmv, hm.regs .rcx (by simp), ht]

/-- `c.addr a` leaves `a`'s address in `rcx`. The index's home must not
be `rcx` (the base is computed first). -/
theorem seq_addr {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {a : Mx.Addr}
    {A : BitVec 64} (hS : Spans I pc (sized (c.addr a))) (ha : AddrVal c I s a A)
    (ho : IndexOut c a.index [.rcx])
    (hQ : ∀ d, RegEffect s d [.rcx, .rdx] → d.regs.get64 .rcx = A → Q d) :
    SeqWp I F Q pc (sized (c.addr a)) s := by
  obtain ⟨b, i, hb, hi, rfl⟩ := ha
  have hi' : ∀ d, RegEffect s d [.rcx] → IndexVal c d a.index i := by
    intro d hd
    cases hidx : a.index with
    | none => rw [hidx] at hi; exact hi
    | some p =>
      obtain ⟨v, sc⟩ := p
      rw [hidx] at hi ho
      obtain ⟨y, hy, rfl⟩ := hi
      exact ⟨y, hy.keep hd ho, rfl⟩
  unfold SCtx.addr at hS ⊢
  refine seq_then (P := fun e => RegEffect s e [.rcx, .rdx] ∧ e.regs.get64 .rcx = b + i) hS
    (fun hS1 hk => seq_then (P := fun d => RegEffect s d [.rcx] ∧ d.regs.get64 .rcx = b) hS1
      (fun hS11 hk' => seq_base hS11 hb fun d hd hdb => hk' d ⟨hd, hdb⟩)
      (fun d ⟨hd, hdb⟩ hS12 => seq_index hS12 hdb (hi' d hd)
        (fun e he hei => hk e ⟨RegEffect.comp hd he (by simp) (by simp), hei⟩)))
    (fun e ⟨he, hei⟩ hS2 => seq_disp hS2 hei fun f hf hfv =>
      hQ f (RegEffect.comp he hf (by simp) (by simp)) hfv)

/-! ### Accesses at `[rcx]` -/

/-- The `w`-bit little-endian value of `bs`, zero-extended. -/
def ldVal (w : Bits) (bs : List (BitVec 8)) : BitVec 64 := (leVal (kw w) bs).zeroExtend 64

/-- `R :=` the `w`-bit value at `[rcx]`, zero-extended. -/
theorem seq_loadAt {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits} {R : Reg64}
    {bs : List (BitVec 8)} (hS : Spans I pc (sized (loadAt w R)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some bs)
    (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = ldVal w bs → Q d) :
    SeqWp I F Q pc (sized (loadAt w R)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases w with
  | b8 => exact SeqWp.one (wp_ldzx8 hS.head (eaddr_atReg0 _ _ _) hr
      ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩)
  | b16 => exact SeqWp.one (wp_ldzx16 hS.head (eaddr_atReg0 _ _ _) hr
      ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩)
  | b32 => exact SeqWp.one (wp_ld32 hS.head (eaddr_atReg0 _ _ _) hr
      ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩)
  | b64 =>
    have hl : bs.length = 8 := (mapM_range_some _ _ hr).1
    refine SeqWp.one (wp_ld64 hS.head (eaddr_atReg0 _ _ _) hr ⟨rfl, ?_⟩)
    refine hQ _ (RegEffect.setReg (by simp)) ?_
    rw [get64_set64_same, ldVal, kw, leVal_64 bs hl]
    simp

/-- `[rcx] :=` the low `w` bits of `rax`. -/
theorem seq_storeAt {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits}
    {old : List (BitVec 8)} (hS : Spans I pc (sized (storeAt w)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some old)
    (hW : ∀ x, (s.regs.get64 .rcx).toNat ≤ x → x < (s.regs.get64 .rcx).toNat + (kw w).bytes → ¬ I.ReadOnlyAt x)
    (hQ : Q { s with dmem := Mem.storeInt s.dmem (s.regs.get64 .rcx) (kw w).bytes ((s.regs.get64 .rax).truncate (kw w).bits).toInt }) :
    SeqWp I F Q pc (sized (storeAt w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases w with
  | b8 => exact SeqWp.one (wp_st (w := .W8) hS.head (eaddr_atReg0 _ _ _) hr hW ⟨rfl, hQ⟩)
  | b16 => exact SeqWp.one (wp_st (w := .W16) hS.head (eaddr_atReg0 _ _ _) hr hW ⟨rfl, hQ⟩)
  | b32 => exact SeqWp.one (wp_st (w := .W32) hS.head (eaddr_atReg0 _ _ _) hr hW ⟨rfl, hQ⟩)
  | b64 => exact SeqWp.one (wp_st (w := .W64) hS.head (eaddr_atReg0 _ _ _) hr hW ⟨rfl, hQ⟩)

/-! ### Operands -/

/-- Operand `o`, read at width `w`, has the value `x` in `s` (a memory
operand: the `w` bits at its address, zero-extended). -/
def OpVal (c : SCtx) (I : Image) (s : MachineData) (w : Bits) : Mx.Opnd → BitVec 64 → Prop
  | .reg v, x => HomeVal c.toFCtx s v x
  | .imm v, x => x = v
  | .mem a, x => ∃ A bs, AddrVal c I s a A ∧ readBytes (byte s.dmem) A.toNat (kw w).bytes = some bs ∧
      x = ldVal w bs

/-- The homes an operand reads do not depend on `rs`. -/
def OpOut (c : SCtx) : Mx.Opnd → List Reg64 → Prop
  | .reg v, rs => HomeOut c.toFCtx v rs
  | .imm _, _ => True
  | .mem a, rs => AddrOut c a rs

/-- A memory operand's index is read after `rcx` is written. -/
def OpOK (c : SCtx) : Mx.Opnd → Prop
  | .mem a => IndexOut c a.index [.rcx]
  | _ => True

theorem OpVal.keep {c : SCtx} {s d : MachineData} {w : Bits} {o : Mx.Opnd} {x : BitVec 64} {rs : List Reg64}
    (he : RegEffect s d rs) (ho : OpOut c o rs) (h : OpVal c I s w o x) : OpVal c I d w o x := by
  cases o with
  | reg v => exact HomeVal.keep he ho h
  | imm v => exact h
  | mem a =>
    obtain ⟨A, bs, hA, hr, hx⟩ := h
    exact ⟨A, bs, hA.keep he ho, he.dmem ▸ hr, hx⟩

/-- `R :=` the operand (`R ≠ rsp`; uses `rcx`, `rdx` for memory). -/
theorem seq_ldOp {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits} {R : Reg64}
    {o : Mx.Opnd} {x : BitVec 64} (hS : Spans I pc (sized (c.ldOp w R o))) (hR : R ≠ .rsp)
    (hx : OpVal c I s w o x) (hok : OpOK c o)
    (hQ : ∀ d, RegEffect s d [R, .rcx, .rdx] → d.regs.get64 R = x → Q d) :
    SeqWp I F Q pc (sized (c.ldOp w R o)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases o with
  | reg v => exact seq_ldV' hS hR hx fun d hd => hQ d (hd.widen (by simp))
  | imm v =>
    simp only [OpVal] at hx; subst hx
    exact seq_ldImm hS fun d hd hdv => hQ d (hd.widen (by simp)) hdv
  | mem a =>
    obtain ⟨A, bs, hA, hr, rfl⟩ := hx
    simp only [SCtx.ldOp] at hS ⊢
    refine seq_then (P := fun d => RegEffect s d [.rcx, .rdx] ∧ d.regs.get64 .rcx = A) hS
      (fun hS1 hk => seq_addr hS1 hA hok fun d hd hdA => hk d ⟨hd, hdA⟩) fun d ⟨hd, hdA⟩ hS2 => ?_
    refine seq_loadAt hS2 (by rw [hdA, hd.dmem]; exact hr) fun e he hev =>
      hQ e (RegEffect.comp hd he (by simp) (by simp)) hev

/-! ### Extensions -/

theorem zext_64 (x : BitVec 64) : Val.zext .b64 x = x := by simp [Val.zext, Bits.n]

theorem sext_64 (x : BitVec 64) : Val.sext .b64 x = x := by
  simp [Val.sext, Bits.n, BitVec.signExtend_eq]

/-- `zext w R`: `R := Val.zext w R`. -/
theorem seq_zext {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits} {R : Reg64}
    (hS : Spans I pc (sized (zext w R)))
    (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = Val.zext w (s.regs.get64 R) → Q d) :
    SeqWp I F Q pc (sized (zext w R)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases w with
  | b8 => exact SeqWp.one (wp_movzx8r hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩)
  | b16 => exact SeqWp.one (wp_movzx16r hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩)
  | b32 => exact SeqWp.one (wp_mov32r hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩)
  | b64 => exact SeqWp.nil (hQ _ RegEffect.rfl' (zext_64 _).symm)

/-- `sextRax w`: `rax := Val.sext w rax`. -/
theorem seq_sextRax {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits}
    (hS : Spans I pc (sized (sextRax w)))
    (hQ : ∀ d, RegEffect s d [.rax] → d.regs.get64 .rax = Val.sext w (s.regs.get64 .rax) → Q d) :
    SeqWp I F Q pc (sized (sextRax w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases w with
  | b8 => exact SeqWp.one (wp_movsx8r hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (by rw [get64_set64_same]; rfl)⟩)
  | b16 => exact SeqWp.one (wp_movsx16r hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (by rw [get64_set64_same]; rfl)⟩)
  | b32 => exact SeqWp.one (wp_cdqe hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp)) (by rw [get64_set64_same]; rfl)⟩)
  | b64 => exact SeqWp.nil (hQ _ RegEffect.rfl' (sext_64 _).symm)

/-! ### The moves -/

/-- The bytes of `v`'s spill slot (if it has one) are mapped and writable
in `s`. -/
def HomeWritable (c : FCtx) (I : Image) (s : MachineData) (v : Mx.VReg) : Prop :=
  ∀ k, c.a.loc v = .spill k →
    (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8).isSome ∧
    ∀ x, (s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ x →
      x < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 → ¬ I.ReadOnlyAt x

theorem HomeWritable.keep {c : FCtx} {s d : MachineData} {v : Mx.VReg} {rs : List Reg64}
    (he : RegEffect s d rs) (hr : Reg64.rsp ∉ rs) (h : HomeWritable c I s v) : HomeWritable c I d v := by
  intro k hk
  rw [he.regs .rsp hr, he.dmem]; exact h k hk

/-- `mov w d o`: `d`'s home gets `Val.zext w` of the operand; on the way
`rax`, `rcx`, `rdx` change (and `r11` for a large spill offset). -/
theorem seq_mov {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64} (hS : Spans I pc (sized (c.instr (.mov w dst o))))
    (hx : OpVal c I s w o x) (hok : OpOK c o) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = Val.zext w x ∧
      StoredHome c.toFCtx m e dst (Val.zext w x)) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.mov w dst o))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_then (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = Val.zext w x) hS
    (fun hS1 hk => seq_then (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x) hS1
      (fun hS11 hk' => seq_ldOp hS11 (by decide) hx hok fun d h1 h2 => hk' d ⟨h1, h2⟩)
      fun d ⟨h1, h2⟩ hS12 => seq_zext hS12 fun e he hev =>
        hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [hev, h2]⟩)
    fun m ⟨hm, hmv⟩ hS2 => seq_stV hS2 (by decide) (hd.keep hm (by simp)) fun e he =>
      hQ e ⟨m, hm, hmv, hmv ▸ he⟩

/-- The low `w` bits of `x`, extended as `e` says. -/
def extVal : Mx.Ext → Bits → BitVec 64 → BitVec 64
  | .zero, w, x => Val.zext w x
  | .sign, w, x => Val.sext w x

/-- `movx e w d o`: `d`'s home gets the operand extended from `w` bits. -/
theorem seq_movx {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {ext : Mx.Ext} {w : Bits}
    {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64} (hS : Spans I pc (sized (c.instr (.movx ext w dst o))))
    (hx : OpVal c I s w o x) (hok : OpOK c o) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rax, .rcx, .rdx] ∧
      m.regs.get64 .rax = extVal ext w x ∧
      StoredHome c.toFCtx m e dst (extVal ext w x)) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.movx ext w dst o))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_then (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧
      m.regs.get64 .rax = extVal ext w x) hS
    (fun hS1 hk => seq_then (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x) hS1
      (fun hS11 hk' => seq_ldOp hS11 (by decide) hx hok fun d h1 h2 => hk' d ⟨h1, h2⟩)
      fun d ⟨h1, h2⟩ hS12 => ?_)
    fun m ⟨hm, hmv⟩ hS2 => seq_stV hS2 (by decide) (hd.keep hm (by simp)) fun e he =>
      hQ e ⟨m, hm, hmv, hmv ▸ he⟩
  cases ext with
  | zero =>
    exact seq_zext hS12 fun e he hev =>
      hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [hev, h2]; rfl⟩
  | sign =>
    exact seq_sextRax hS12 fun e he hev =>
      hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [hev, h2]; rfl⟩

/-- `lea d a`: `d`'s home gets the address. -/
theorem seq_lea {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}
    {dst : Mx.VReg} {a : Mx.Addr} {A : BitVec 64} (hS : Spans I pc (sized (c.instr (.lea dst a))))
    (ha : AddrVal c I s a A) (ho : IndexOut c a.index [.rcx]) (hd : HomeWritable c.toFCtx I s dst)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rcx, .rdx] ∧ m.regs.get64 .rcx = A ∧
      StoredHome c.toFCtx m e dst A) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.lea dst a))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_then (P := fun m => RegEffect s m [.rcx, .rdx] ∧ m.regs.get64 .rcx = A) hS
    (fun hS1 hk => seq_addr hS1 ha ho fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun m ⟨hm, hmv⟩ hS2 => seq_stV hS2 (by decide) (hd.keep hm (by simp)) fun e he =>
      hQ e ⟨m, hm, hmv, hmv ▸ he⟩

/-- `store w a o`: the low `w` bits of the operand (read at width `w`) to
`a`'s address. The homes `a` reads must survive loading the operand
(`AddrOut c a [rax, rcx, rdx]`). -/
theorem seq_store {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {a : Mx.Addr} {o : Mx.Opnd} {A x : BitVec 64} {old : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.store w a o))))
    (hx : OpVal c I s w o x) (hok : OpOK c o) (ha : AddrVal c I s a A) (ho : AddrOut c a [.rax, .rcx, .rdx])
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some old)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧ m.regs.get64 .rcx = A ∧
      e = { m with dmem := Mem.storeInt s.dmem A (kw w).bytes (x.truncate (kw w).bits).toInt }) → Q e) :
    SeqWp I F Q pc (sized (c.instr (.store w a o))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_then (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧
      m.regs.get64 .rcx = A) hS
    (fun hS1 hk => seq_then (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x) hS1
      (fun hS11 hk' => seq_ldOp hS11 (by decide) hx hok fun d h1 h2 => hk' d ⟨h1, h2⟩)
      fun d ⟨h1, h2⟩ hS12 => seq_addr hS12 (ha.keep h1 ho) ?_ fun e he heA =>
        hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [he.regs .rax (by simp), h2], heA⟩)
    fun m ⟨hm, hmx, hmA⟩ hS2 => seq_storeAt hS2 (by rw [hmA, hm.dmem]; exact hr)
      (by rw [hmA]; exact hW) (hQ _ ⟨m, hm, hmx, hmA, by rw [hmA, hmx, hm.dmem]⟩)
  exact IndexOut.mono ho.2 (by simp)

/-! ### Granted accesses (issue #998)

The `A` forms of this file's sequences (`SeqWpA`): each home read or
written satisfies `HomeAv`, each address's homes `AddrAv`, and each access
at `[rcx]` `NatAv` of its bytes. -/

section Granted
variable {Av : DataAccess → Prop}

theorem HomeAv.keep {c : FCtx} {s d : MachineData} {v : Mx.VReg} {rs : List Reg64}
    (he : RegEffect s d rs) (hr : Reg64.rsp ∉ rs) (h : HomeAv c Av s v) : HomeAv c Av d v :=
  HomeAv.of_rsp (he.regs .rsp hr) h

/-- Run `a`, then `b` from any state `a` may leave. -/
theorem seq_thenA {Q P : MachineData → Prop} {pc : Int64} {a b : Code} {s : MachineData}
    (hS : Spans I pc (sized (a ++ b)))
    (ha : ∀ {Q' : MachineData → Prop}, Spans I pc (sized a) → (∀ d, P d → Q' d) → SeqWpA I F Av Q' pc (sized a) s)
    (hb : ∀ d, P d → Spans I (pc + .ofNat (codeSize (sized a))) (sized b) →
      SeqWpA I F Av Q (pc + .ofNat (codeSize (sized a))) (sized b) d) :
    SeqWpA I F Av Q pc (sized (a ++ b)) s :=
  SeqWpA.append' (ha hS.split.1 fun d hd => hb d hd hS.split.2)

theorem seq_ldV'A {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {R : Reg64}
    {v : Mx.VReg} {x : BitVec 64} (hS : Spans I pc (sized (c.ldV R v))) (hR : R ≠ .rsp)
    (hv : HomeVal c s v x) (hav : HomeAv c Av s v) (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = x → Q d) :
    SeqWpA I F Av Q pc (sized (c.ldV R v)) s :=
  seq_ldVA hS hR hv hav (hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _))

/-- The home of an address base (if a register) satisfies `HomeAv`. -/
def BaseAv (c : SCtx) (Av : DataAccess → Prop) (s : MachineData) : Mx.Base → Prop
  | .reg v => HomeAv c.toFCtx Av s v
  | _ => True

/-- The home of an address index (if any) satisfies `HomeAv`. -/
def IndexAv (c : SCtx) (Av : DataAccess → Prop) (s : MachineData) : Option (Mx.VReg × Mx.Scale) → Prop
  | some (v, _) => HomeAv c.toFCtx Av s v
  | none => True

/-- The homes an address reads satisfy `HomeAv`. -/
def AddrAv (c : SCtx) (Av : DataAccess → Prop) (s : MachineData) (a : Mx.Addr) : Prop :=
  BaseAv c Av s a.base ∧ IndexAv c Av s a.index

theorem AddrAv.true (c : SCtx) (s : MachineData) (a : Mx.Addr) : AddrAv c (fun _ => True) s a := by
  refine ⟨?_, ?_⟩
  · cases a.base <;> first | exact HomeAv.true _ _ _ | trivial
  · cases a.index with
    | none => trivial
    | some p => exact HomeAv.true _ _ _

theorem IndexAv.keep {c : SCtx} {s d : MachineData} {ix : Option (Mx.VReg × Mx.Scale)} {rs : List Reg64}
    (he : RegEffect s d rs) (hr : Reg64.rsp ∉ rs) (h : IndexAv c Av s ix) : IndexAv c Av d ix := by
  cases ix with
  | none => trivial
  | some p => exact HomeAv.keep (c := c.toFCtx) he hr h

theorem AddrAv.keep {c : SCtx} {s d : MachineData} {a : Mx.Addr} {rs : List Reg64}
    (he : RegEffect s d rs) (hr : Reg64.rsp ∉ rs) (h : AddrAv c Av s a) : AddrAv c Av d a := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2.keep he hr⟩
  cases hb : a.base with
  | reg v => rw [hb] at h1; exact HomeAv.keep (c := c.toFCtx) he hr h1
  | _ => trivial

theorem noAcc_disp (disp : Int) : NoAccCode (if disp = 0 then []
      else if fits32 disp then [i64 (.lea (r64 .rcx) (atReg .rcx disp))]
      else ldImm .rdx (BitVec.ofInt 64 disp) ++ [i64 (.add (.reg (r64 .rcx)) (.reg (r64 .rdx)))]) := by
  split
  · trivial
  · split
    · noacc_code
    · exact NoAccCode.append (noAcc_ldImm _ _) (by noacc_code)

theorem seq_baseA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {bs : Mx.Base}
    {b : BitVec 64}
    (hS : Spans I pc (sized (match (generalizing := false) bs with
      | .reg v => c.ldV .rcx v
      | .slot sl => leaRsp .rcx (c.fr.rspOff ((c.fr.slots.lookup sl).getD 0))
      | .sym g => [leaLabel .rcx (symLabel c.o g)])))
    (hb : BaseVal c I s bs b)
    (hav : BaseAv c Av s bs)
    (hQ : ∀ d, RegEffect s d [.rcx] → d.regs.get64 .rcx = b → Q d) :
    SeqWpA I F Av Q pc (sized (match (generalizing := false) bs with
      | .reg v => c.ldV .rcx v
      | .slot sl => leaRsp .rcx (c.fr.rspOff ((c.fr.slots.lookup sl).getD 0))
      | .sym g => [leaLabel .rcx (symLabel c.o g)])) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases bs with
  | reg v => exact seq_ldV'A hS (by decide) hb hav hQ
  | slot sl =>
    simp only [BaseVal] at hb
    exact seq_leaRspA hS (by decide) fun st =>
      hQ _ (RegEffect.setRegSt (by simp)) (by rw [get64_set64_same, hb])
  | sym g =>
    obtain ⟨A, hA, rfl⟩ := hb
    refine SeqWpA.one (wpA_noAcc (by noacc) (wp_lea hS.head rfl (eaddr_rip _ _ _) ⟨rfl, SeqWpA.nil ?_⟩))
    refine hQ _ (RegEffect.setReg (by simp)) ?_
    rw [get64_set64_same, Kraken.Labels.label!_of_label? hA]

theorem seq_indexA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}
    {ix : Option (Mx.VReg × Mx.Scale)} {t i : BitVec 64}
    (hS : Spans I pc (sized (match (generalizing := false) ix with
      | some (v, sc) => c.ldV .rdx v ++
          [i64 (.lea (r64 .rcx) { base := some (.reg .rcx), idx := some ⟨.rdx, scaleW sc⟩, disp := .int64 0 })]
      | none => [])))
    (ht : s.regs.get64 .rcx = t) (hi : IndexVal c s ix i)
    (hav : IndexAv c Av s ix)
    (hQ : ∀ d, RegEffect s d [.rcx, .rdx] → d.regs.get64 .rcx = t + i → Q d) :
    SeqWpA I F Av Q pc (sized (match (generalizing := false) ix with
      | some (v, sc) => c.ldV .rdx v ++
          [i64 (.lea (r64 .rcx) { base := some (.reg .rcx), idx := some ⟨.rdx, scaleW sc⟩, disp := .int64 0 })]
      | none => [])) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases ix with
  | none =>
    simp only [IndexVal] at hi
    exact SeqWpA.nil (hQ _ RegEffect.rfl' (by rw [ht, hi]; simp))
  | some p =>
    obtain ⟨v, sc⟩ := p
    obtain ⟨y, hy, rfl⟩ := hi
    refine seq_thenA (P := fun d => RegEffect s d [.rdx] ∧ d.regs.get64 .rdx = y) hS
      (fun hS1 hk => seq_ldV'A hS1 (by decide) hy hav fun d hd hdy => hk d ⟨hd, hdy⟩) fun d ⟨hd, hdy⟩ hS2 => ?_
    refine SeqWpA.one (wpA_noAcc (by noacc) (wp_lea hS2.head rfl (eaddr_idx _ _ _ _ _) ⟨rfl, SeqWpA.nil ?_⟩))
    refine hQ _ (RegEffect.comp hd (RegEffect.setReg (R := .rcx) (rs := [.rcx]) (by simp)) (by simp) (by simp)) ?_
    rw [get64_set64_same, hdy, hd.regs .rcx (by simp), ht]

theorem seq_ldImmA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64} {v : BitVec 64}
    (hS : Spans I pc (sized (ldImm R v)))
    (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = v → Q d) :
    SeqWpA I F Av Q pc (sized (ldImm R v)) s :=
  SeqWp.toA_noAcc (noAcc_ldImm R v) (seq_ldImm hS hQ)

theorem seq_addrA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {a : Mx.Addr}
    {A : BitVec 64} (hS : Spans I pc (sized (c.addr a))) (ha : AddrVal c I s a A)
    (ho : IndexOut c a.index [.rcx]) (hav : AddrAv c Av s a)
    (hQ : ∀ d, RegEffect s d [.rcx, .rdx] → d.regs.get64 .rcx = A → Q d) :
    SeqWpA I F Av Q pc (sized (c.addr a)) s := by
  obtain ⟨b, i, hb, hi, rfl⟩ := ha
  obtain ⟨hab, hai⟩ := hav
  have hi' : ∀ d, RegEffect s d [.rcx] → IndexVal c d a.index i ∧ IndexAv c Av d a.index := by
    intro d hd
    refine ⟨?_, hai.keep hd (by simp)⟩
    cases hidx : a.index with
    | none => rw [hidx] at hi; exact hi
    | some p =>
      obtain ⟨v, sc⟩ := p
      rw [hidx] at hi ho
      obtain ⟨y, hy, rfl⟩ := hi
      exact ⟨y, hy.keep hd ho, rfl⟩
  unfold SCtx.addr at hS ⊢
  refine seq_thenA (P := fun e => RegEffect s e [.rcx, .rdx] ∧ e.regs.get64 .rcx = b + i) hS
    (fun hS1 hk => seq_thenA (P := fun d => RegEffect s d [.rcx] ∧ d.regs.get64 .rcx = b) hS1
      (fun hS11 hk' => seq_baseA hS11 hb hab fun d hd hdb => hk' d ⟨hd, hdb⟩)
      (fun d ⟨hd, hdb⟩ hS12 => seq_indexA hS12 hdb (hi' d hd).1 (hi' d hd).2
        (fun e he hei => hk e ⟨RegEffect.comp hd he (by simp) (by simp), hei⟩)))
    (fun e ⟨he, hei⟩ hS2 => SeqWp.toA_noAcc (noAcc_disp _) (seq_disp hS2 hei fun f hf hfv =>
      hQ f (RegEffect.comp he hf (by simp) (by simp)) hfv))

theorem seq_loadAtA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits} {R : Reg64}
    {bs : List (BitVec 8)} (hS : Spans I pc (sized (loadAt w R)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some bs)
    (hav : NatAv Av (s.regs.get64 .rcx).toNat (kw w).bytes)
    (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = ldVal w bs → Q d) :
    SeqWpA I F Av Q pc (sized (loadAt w R)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hlt := add_le_of_readBytes (by rw [hr]; rfl)
  cases w with
  | b8 => exact SeqWpA.one (wpA_ldzx8 hS.head (eaddr_atReg0 _ _ _) hr (hav.read rfl hlt)
      ⟨⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩, trivial⟩)
  | b16 => exact SeqWpA.one (wpA_ldzx16 hS.head (eaddr_atReg0 _ _ _) hr (hav.read rfl hlt)
      ⟨⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩, trivial⟩)
  | b32 => exact SeqWpA.one (wpA_ld32 hS.head (eaddr_atReg0 _ _ _) hr (hav.read rfl hlt)
      ⟨⟨rfl, hQ _ (RegEffect.setReg (by simp)) (get64_set64_same _ _ _)⟩, trivial⟩)
  | b64 =>
    have hl : bs.length = 8 := (mapM_range_some _ _ hr).1
    refine SeqWpA.one (wpA_ld64 hS.head (eaddr_atReg0 _ _ _) hr (hav.read rfl hlt) ⟨⟨rfl, ?_⟩, trivial⟩)
    refine hQ _ (RegEffect.setReg (by simp)) ?_
    rw [get64_set64_same, ldVal, kw, leVal_64 bs hl]
    simp

theorem seq_storeAtA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits}
    {old : List (BitVec 8)} (hS : Spans I pc (sized (storeAt w)))
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rcx).toNat (kw w).bytes = some old)
    (hW : ∀ x, (s.regs.get64 .rcx).toNat ≤ x → x < (s.regs.get64 .rcx).toNat + (kw w).bytes → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rcx).toNat (kw w).bytes)
    (hQ : Q { s with dmem := Mem.storeInt s.dmem (s.regs.get64 .rcx) (kw w).bytes ((s.regs.get64 .rax).truncate (kw w).bits).toInt }) :
    SeqWpA I F Av Q pc (sized (storeAt w)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  have hlt := add_le_of_readBytes (by rw [hr]; rfl)
  cases w with
  | b8 => exact SeqWpA.one (wpA_st (w := .W8) hS.head (eaddr_atReg0 _ _ _) hr hW (hav.write rfl hlt) ⟨⟨rfl, hQ⟩, trivial⟩)
  | b16 => exact SeqWpA.one (wpA_st (w := .W16) hS.head (eaddr_atReg0 _ _ _) hr hW (hav.write rfl hlt) ⟨⟨rfl, hQ⟩, trivial⟩)
  | b32 => exact SeqWpA.one (wpA_st (w := .W32) hS.head (eaddr_atReg0 _ _ _) hr hW (hav.write rfl hlt) ⟨⟨rfl, hQ⟩, trivial⟩)
  | b64 => exact SeqWpA.one (wpA_st (w := .W64) hS.head (eaddr_atReg0 _ _ _) hr hW (hav.write rfl hlt) ⟨⟨rfl, hQ⟩, trivial⟩)

/-- The accesses an operand makes, read at width `w`, satisfy `Av`: its
home, or its address's homes and the `w` bits at the address. -/
def OpAv (c : SCtx) (I : Image) (Av : DataAccess → Prop) (s : MachineData) (w : Bits) : Mx.Opnd → Prop
  | .reg v => HomeAv c.toFCtx Av s v
  | .imm _ => True
  | .mem a => AddrAv c Av s a ∧ ∀ A, AddrVal c I s a A → NatAv Av A.toNat (kw w).bytes

theorem OpAv.true (c : SCtx) (s : MachineData) (w : Bits) (o : Mx.Opnd) : OpAv c I (fun _ => True) s w o := by
  cases o with
  | reg v => exact HomeAv.true _ _ _
  | imm _ => trivial
  | mem a => exact ⟨AddrAv.true _ _ _, fun _ _ => NatAv.true _ _⟩

theorem seq_ldOpA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits} {R : Reg64}
    {o : Mx.Opnd} {x : BitVec 64} (hS : Spans I pc (sized (c.ldOp w R o))) (hR : R ≠ .rsp)
    (hx : OpVal c I s w o x) (hok : OpOK c o) (hav : OpAv c I Av s w o)
    (hQ : ∀ d, RegEffect s d [R, .rcx, .rdx] → d.regs.get64 R = x → Q d) :
    SeqWpA I F Av Q pc (sized (c.ldOp w R o)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  cases o with
  | reg v => exact seq_ldV'A hS hR hx hav fun d hd => hQ d (hd.widen (by simp))
  | imm v =>
    simp only [OpVal] at hx; subst hx
    exact seq_ldImmA hS fun d hd hdv => hQ d (hd.widen (by simp)) hdv
  | mem a =>
    obtain ⟨A, bs, hA, hr, rfl⟩ := hx
    obtain ⟨haa, hab⟩ := hav
    simp only [SCtx.ldOp] at hS ⊢
    refine seq_thenA (P := fun d => RegEffect s d [.rcx, .rdx] ∧ d.regs.get64 .rcx = A) hS
      (fun hS1 hk => seq_addrA hS1 hA hok haa fun d hd hdA => hk d ⟨hd, hdA⟩) fun d ⟨hd, hdA⟩ hS2 => ?_
    refine seq_loadAtA hS2 (by rw [hdA, hd.dmem]; exact hr) (by rw [hdA]; exact hab A hA) fun e he hev =>
      hQ e (RegEffect.comp hd he (by simp) (by simp)) hev

theorem noAcc_zext (w : Bits) (R : Reg64) : NoAccCode (zext w R) := by
  cases w <;> simp only [zext] <;> noacc_code

theorem noAcc_sextRax (w : Bits) : NoAccCode (sextRax w) := by
  cases w <;> simp only [sextRax] <;> noacc_code

theorem seq_zextA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits} {R : Reg64}
    (hS : Spans I pc (sized (zext w R)))
    (hQ : ∀ d, RegEffect s d [R] → d.regs.get64 R = Val.zext w (s.regs.get64 R) → Q d) :
    SeqWpA I F Av Q pc (sized (zext w R)) s :=
  SeqWp.toA_noAcc (noAcc_zext w R) (seq_zext hS hQ)

theorem seq_sextRaxA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {w : Bits}
    (hS : Spans I pc (sized (sextRax w)))
    (hQ : ∀ d, RegEffect s d [.rax] → d.regs.get64 .rax = Val.sext w (s.regs.get64 .rax) → Q d) :
    SeqWpA I F Av Q pc (sized (sextRax w)) s :=
  SeqWp.toA_noAcc (noAcc_sextRax w) (seq_sextRax hS hQ)

theorem seq_movA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64} (hS : Spans I pc (sized (c.instr (.mov w dst o))))
    (hx : OpVal c I s w o x) (hok : OpOK c o) (hd : HomeWritable c.toFCtx I s dst)
    (hav : OpAv c I Av s w o) (hdv : HomeAv c.toFCtx Av s dst)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = Val.zext w x ∧
      StoredHome c.toFCtx m e dst (Val.zext w x)) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.mov w dst o))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = Val.zext w x) hS
    (fun hS1 hk => seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x) hS1
      (fun hS11 hk' => seq_ldOpA hS11 (by decide) hx hok hav fun d h1 h2 => hk' d ⟨h1, h2⟩)
      fun d ⟨h1, h2⟩ hS12 => seq_zextA hS12 fun e he hev =>
        hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [hev, h2]⟩)
    fun m ⟨hm, hmv⟩ hS2 => seq_stVA hS2 (by decide) (hd.keep hm (by simp)) (hdv.keep hm (by simp)) fun e he =>
      hQ e ⟨m, hm, hmv, hmv ▸ he⟩

theorem seq_movxA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {ext : Mx.Ext} {w : Bits}
    {dst : Mx.VReg} {o : Mx.Opnd} {x : BitVec 64} (hS : Spans I pc (sized (c.instr (.movx ext w dst o))))
    (hx : OpVal c I s w o x) (hok : OpOK c o) (hd : HomeWritable c.toFCtx I s dst)
    (hav : OpAv c I Av s w o) (hdv : HomeAv c.toFCtx Av s dst)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rax, .rcx, .rdx] ∧
      m.regs.get64 .rax = extVal ext w x ∧
      StoredHome c.toFCtx m e dst (extVal ext w x)) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.movx ext w dst o))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧
      m.regs.get64 .rax = extVal ext w x) hS
    (fun hS1 hk => seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x) hS1
      (fun hS11 hk' => seq_ldOpA hS11 (by decide) hx hok hav fun d h1 h2 => hk' d ⟨h1, h2⟩)
      fun d ⟨h1, h2⟩ hS12 => ?_)
    fun m ⟨hm, hmv⟩ hS2 => seq_stVA hS2 (by decide) (hd.keep hm (by simp)) (hdv.keep hm (by simp)) fun e he =>
      hQ e ⟨m, hm, hmv, hmv ▸ he⟩
  cases ext with
  | zero =>
    exact seq_zextA hS12 fun e he hev =>
      hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [hev, h2]; rfl⟩
  | sign =>
    exact seq_sextRaxA hS12 fun e he hev =>
      hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [hev, h2]; rfl⟩

theorem seq_leaA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx}
    {dst : Mx.VReg} {a : Mx.Addr} {A : BitVec 64} (hS : Spans I pc (sized (c.instr (.lea dst a))))
    (ha : AddrVal c I s a A) (ho : IndexOut c a.index [.rcx]) (hd : HomeWritable c.toFCtx I s dst)
    (hav : AddrAv c Av s a) (hdv : HomeAv c.toFCtx Av s dst)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rcx, .rdx] ∧ m.regs.get64 .rcx = A ∧
      StoredHome c.toFCtx m e dst A) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.lea dst a))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_thenA (P := fun m => RegEffect s m [.rcx, .rdx] ∧ m.regs.get64 .rcx = A) hS
    (fun hS1 hk => seq_addrA hS1 ha ho hav fun d h1 h2 => hk d ⟨h1, h2⟩)
    fun m ⟨hm, hmv⟩ hS2 => seq_stVA hS2 (by decide) (hd.keep hm (by simp)) (hdv.keep hm (by simp)) fun e he =>
      hQ e ⟨m, hm, hmv, hmv ▸ he⟩

theorem seq_storeA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {a : Mx.Addr} {o : Mx.Opnd} {A x : BitVec 64} {old : List (BitVec 8)}
    (hS : Spans I pc (sized (c.instr (.store w a o))))
    (hx : OpVal c I s w o x) (hok : OpOK c o) (ha : AddrVal c I s a A) (ho : AddrOut c a [.rax, .rcx, .rdx])
    (hr : readBytes (byte s.dmem) A.toNat (kw w).bytes = some old)
    (hW : ∀ y, A.toNat ≤ y → y < A.toNat + (kw w).bytes → ¬ I.ReadOnlyAt y)
    (hav : OpAv c I Av s w o) (haa : AddrAv c Av s a) (hAv : NatAv Av A.toNat (kw w).bytes)
    (hQ : ∀ e, (∃ m, RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧ m.regs.get64 .rcx = A ∧
      e = { m with dmem := Mem.storeInt s.dmem A (kw w).bytes (x.truncate (kw w).bits).toInt }) → Q e) :
    SeqWpA I F Av Q pc (sized (c.instr (.store w a o))) s := by
  simp only [SCtx.instr] at hS ⊢
  refine seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x ∧
      m.regs.get64 .rcx = A) hS
    (fun hS1 hk => seq_thenA (P := fun m => RegEffect s m [.rax, .rcx, .rdx] ∧ m.regs.get64 .rax = x) hS1
      (fun hS11 hk' => seq_ldOpA hS11 (by decide) hx hok hav fun d h1 h2 => hk' d ⟨h1, h2⟩)
      fun d ⟨h1, h2⟩ hS12 => seq_addrA hS12 (ha.keep h1 ho) ?_ (haa.keep h1 (by simp)) fun e he heA =>
        hk e ⟨RegEffect.comp h1 he (by simp) (by simp), by rw [he.regs .rax (by simp), h2], heA⟩)
    fun m ⟨hm, hmx, hmA⟩ hS2 => seq_storeAtA hS2 (by rw [hmA, hm.dmem]; exact hr)
      (by rw [hmA]; exact hW) (by rw [hmA]; exact hAv) (hQ _ ⟨m, hm, hmx, hmA, by rw [hmA, hmx, hm.dmem]⟩)
  exact IndexOut.mono ho.2 (by simp)

/-- The memory an operand reads at width `w`, if a memory operand,
satisfies `Av` at every address it may have. -/
def OpMemAv (c : SCtx) (I : Image) (Av : DataAccess → Prop) (s : MachineData) (w : Bits) : Mx.Opnd → Prop
  | .mem a => ∀ A, AddrVal c I s a A → NatAv Av A.toNat (kw w).bytes
  | _ => True

theorem HomeVal.unique {c : FCtx} {d : MachineData} {v : Mx.VReg} {x y : BitVec 64}
    (h1 : HomeVal c d v x) (h2 : HomeVal c d v y) : x = y := by
  unfold HomeVal at h1 h2
  cases hl : c.a.loc v with
  | reg S => rw [hl] at h1 h2; exact h1.symm.trans h2
  | spill k => rw [hl] at h1 h2; exact Option.some.inj (h1.symm.trans h2)

/-- An address has at most one value. -/
theorem AddrVal.unique {c : SCtx} {I : Image} {s : MachineData} {a : Mx.Addr} {A B : BitVec 64}
    (h1 : AddrVal c I s a A) (h2 : AddrVal c I s a B) : A = B := by
  obtain ⟨b1, i1, hb1, hi1, rfl⟩ := h1
  obtain ⟨b2, i2, hb2, hi2, rfl⟩ := h2
  have hb : b1 = b2 := by
    cases hx : a.base with
    | reg v => rw [hx] at hb1 hb2; exact HomeVal.unique hb1 hb2
    | slot sl => rw [hx] at hb1 hb2; exact hb1.trans hb2.symm
    | sym g =>
      rw [hx] at hb1 hb2
      obtain ⟨x1, e1, rfl⟩ := hb1
      obtain ⟨x2, e2, rfl⟩ := hb2
      rw [e1] at e2; cases e2; rfl
  have hi : i1 = i2 := by
    cases hx : a.index with
    | none => rw [hx] at hi1 hi2; exact hi1.trans hi2.symm
    | some p =>
      obtain ⟨v, sc⟩ := p
      rw [hx] at hi1 hi2
      obtain ⟨y1, e1, rfl⟩ := hi1
      obtain ⟨y2, e2, rfl⟩ := hi2
      rw [HomeVal.unique e1 e2]
  rw [hb, hi]

/-- `OpMemAv` survives a register change the operand's homes do not see. -/
theorem OpMemAv.keep {c : SCtx} {s d : MachineData} {w : Bits} {o : Mx.Opnd} {x : BitVec 64} {rs : List Reg64}
    (h : OpMemAv c I Av s w o) (hx : OpVal c I s w o x) (he : RegEffect s d rs) (ho : OpOut c o rs) :
    OpMemAv c I Av d w o := by
  cases o with
  | mem a =>
    intro A hA
    obtain ⟨A0, -, hA0, -⟩ := hx
    rw [AddrVal.unique hA (hA0.keep he ho)]
    exact h A0 hA0
  | _ => trivial

theorem addrAv_of {c : SCtx} {s : MachineData} {a : Mx.Addr}
    (h : ∀ v ∈ a.vregs, HomeAv c.toFCtx Av s v) : AddrAv c Av s a := by
  refine ⟨?_, ?_⟩
  · cases hb : a.base with
    | reg v => exact h v (by simp [Mx.Addr.vregs, hb])
    | _ => trivial
  · cases hi : a.index with
    | none => trivial
    | some p => exact h p.1 (by simp [Mx.Addr.vregs, hi])

theorem opAv_of {c : SCtx} {s : MachineData} {w : Bits} {o : Mx.Opnd}
    (h : ∀ v ∈ o.vregs, HomeAv c.toFCtx Av s v) (hm : OpMemAv c I Av s w o) : OpAv c I Av s w o := by
  cases o with
  | reg v => exact h v (by simp [Mx.Opnd.vregs])
  | imm _ => trivial
  | mem a => exact ⟨addrAv_of h, hm⟩

end Granted

end VerifiedCC.Proof.Emit
