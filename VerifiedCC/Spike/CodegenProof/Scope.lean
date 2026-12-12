/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Control

/-!
# Codegen proof: scopes at the boundary

`scope x n body`: grow the stack by `alignUp n` (probing the new extent),
point `x` at the new `rsp`, run the body; the slots, addressed relative to
`rsp`, are found through the deeper context `c.grow (alignUp n)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem flat_alignUp (n : Nat) : Flat.alignUp n = Codegen.alignUp n := rfl

theorem alignUp_mod (n : Nat) : Codegen.alignUp n % 8 = 0 := by
  simp [Codegen.alignUp, Codegen.blockAlign, VerifiedCC.Spike.blockAlign]

theorem alignUp_pos {n : Nat} (h : n ≠ 0) : 0 < Codegen.alignUp n := by
  simp only [Codegen.alignUp, Codegen.blockAlign, VerifiedCC.Spike.blockAlign]; omega

theorem SlotsAt.grow {c : Ctx} {env : Flat.FLocals} {sp sz : Nat} {m : DataMem} (h : SlotsAt c env sp m)
    (hsz : sz ≤ sp) : SlotsAt (c.grow sz) env (sp - sz) m := by
  have hov := overhead_eq c.fi
  refine ⟨h.pos, ?_, fun i x hx => ?_, fun j hj => ?_⟩
  · have := h.fit; simp only [Ctx.grow_fi, Ctx.grow_depth]; omega
  · have hil : i < c.fi.slots.length := idxOf_lt hx
    have := h.var i x hx
    have hp := h.pos
    have e : sp - sz + (c.grow sz).slotOff i = sp + c.slotOff i := by
      show sp - sz + (c.fi.overhead + (c.depth + sz) - 16 - 8 * i) = sp + (c.fi.overhead + c.depth - 16 - 8 * i)
      omega
    rw [e]; exact this
  · have := h.temp j hj
    have hj' : j < c.fi.temps := hj
    have e : sp - sz + (c.grow sz).tempOff j = sp + c.tempOff j := by
      show sp - sz + (c.fi.overhead + (c.depth + sz) - 16 - 8 * (c.fi.slots.length + j)) =
        sp + (c.fi.overhead + c.depth - 16 - 8 * (c.fi.slots.length + j))
      omega
    rw [e]; exact this

theorem SlotsAt.shrink {c : Ctx} {env : Flat.FLocals} {sp sz : Nat} {m : DataMem}
    (h : SlotsAt (c.grow sz) env sp m) : SlotsAt c env (sp + sz) m := by
  have hov := overhead_eq c.fi
  refine ⟨h.pos, ?_, fun i x hx => ?_, fun j hj => ?_⟩
  · have := h.fit; simp only [Ctx.grow_fi, Ctx.grow_depth] at this; omega
  · have hil : i < c.fi.slots.length := idxOf_lt hx
    have := h.var i x hx
    have hp : 0 < c.fi.temps := h.pos
    have e : sp + (c.grow sz).slotOff i = sp + sz + c.slotOff i := by
      show sp + (c.fi.overhead + (c.depth + sz) - 16 - 8 * i) = sp + sz + (c.fi.overhead + c.depth - 16 - 8 * i)
      omega
    rw [← e]; exact this
  · have := h.temp j hj
    have hj' : j < c.fi.temps := hj
    have e : sp + (c.grow sz).tempOff j = sp + sz + c.tempOff j := by
      show sp + (c.fi.overhead + (c.depth + sz) - 16 - 8 * (c.fi.slots.length + j)) =
        sp + sz + (c.fi.overhead + c.depth - 16 - 8 * (c.fi.slots.length + j))
      omega
    rw [← e]; exact this

theorem Act.grow {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fmem : Flat.FMem} {d d' : MachineData} {sz : Nat}
    (h : Act c env R fmem d) (hrsp : (d'.regs.get64 .rsp).toNat = (d.regs.get64 .rsp).toNat - sz)
    (hm : d'.dmem = d.dmem) (hsz : sz ≤ (d.regs.get64 .rsp).toNat) : Act (c.grow sz) env R fmem d' := by
  refine ⟨?_, hm ▸ h.mem, fun a h1 h2 => h.frame a (by simp only [Ctx.grow_depth] at h1; omega)
    (by simp only [Ctx.grow_depth, Ctx.grow_fi] at h2; omega), hm ▸ h.top⟩
  rw [slots_iff, hrsp, hm]; exact (slots_iff.mp h.slots).grow hsz

theorem Act.shrink {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fmem : Flat.FMem} {d d' : MachineData} {sz : Nat}
    (h : Act (c.grow sz) env R fmem d) (hrsp : (d'.regs.get64 .rsp).toNat = (d.regs.get64 .rsp).toNat + sz)
    (hm : d'.dmem = d.dmem) : Act c env R fmem d' := by
  refine ⟨?_, hm ▸ h.mem, fun a h1 h2 => h.frame a (by simp only [Ctx.grow_depth]; omega)
    (by simp only [Ctx.grow_depth, Ctx.grow_fi]; omega), hm ▸ h.top⟩
  rw [slots_iff, hrsp, hm]; exact (slots_iff.mp h.slots).shrink

theorem CSave.of_set64 (r : Reg64s) (R : Reg64) (v : BitVec 64) (h1 : R ≠ .rbx) (h2 : R ≠ .rbp) (h3 : R ≠ .r12)
    (h4 : R ≠ .r13) (h5 : R ≠ .r14) (h6 : R ≠ .r15) : CSave.of (r.set64 R v) = CSave.of r := by
  cases R <;> simp_all [Reg64s.set64, CSave.of]

theorem rsp_set64_rsp (r : Reg64s) (v : BitVec 64) : (r.set64 .rsp v).get64 .rsp = v := by
  simp [get64_set64]

theorem rsp_set64_ne (r : Reg64s) (R : Reg64) (v : BitVec 64) (h : R ≠ .rsp) : (r.set64 R v).get64 .rsp = r.get64 .rsp := by
  rw [get64_set64, ite_f (Ne.symm h)]

theorem toNat_add_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat + n < 2 ^ 64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h]

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem bnd_scope (hS : Setup P L I prog exts eret) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {x : Var} {n : Nat} {b : Stmt} {code : Code}
    (hc : Compiles c (.scope x n b) code) (hat : At prog j code) (hj' : j' = j + code.length)
    (ht : stmtTemps (.scope x n b) < c.fi.temps) (hex : ∀ e' ∈ stmtExts (.scope x n b), e' ∈ exts)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.scope x n b) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  have hG := hS.good
  obtain ⟨hn0, hng, cx, cb, hcx, hcb, rfl⟩ := compiles_scope hc
  simp only [stmtTemps] at ht
  simp only [stmtExts] at hex
  generalize hsz : Codegen.alignUp n = sz at *
  have hsz0 : 0 < sz := hsz ▸ alignUp_pos hn0
  have hsz8 : sz % 8 = 0 := hsz ▸ alignUp_mod n
  have hat' := hat
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hat'
  obtain ⟨hgrow, hat'⟩ := At.append.mp hat'
  obtain ⟨hmov, hat'⟩ := At.cons.mp hat'
  obtain ⟨hkx, hat'⟩ := At.append.mp hat'
  obtain ⟨hkb, hat'⟩ := At.append.mp hat'
  obtain ⟨hshr, -⟩ := At.cons.mp hat'
  have hcxl : cx.length = 1 := by
    simp only [assignRax] at hcx
    obtain ⟨off, -, hc'⟩ := bind_ok hcx; cases pure_ok hc'; rfl
  have hgl : (grow sz).length = 2 := rfl
  have hend : j' = j + (grow sz).length + 1 + cx.length + cb.length + 1 := by
    rw [hj']; simp [shrink]; omega
  obtain ⟨hf1, hf2⟩ := hk.frame
  have hov := overhead_eq c.fi
  have hglo := hS.guard
  right
  refine ⟨3, fun d ctl hD => ?_⟩
  have hrsp := hD.rsp
  have hstk : I.stackLo ≤ (d.regs.get64 .rsp).toNat := hrsp ▸ hA.lo
  refine Reach.trans (n := 2) (m := 2) (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (j + 2)⟩ ∧
      I.stackLo + sz ≤ (d.regs.get64 .rsp).toNat ∧
      d₁.regs = d.regs.set64 .rsp (d.regs.get64 .rsp - BitVec.ofNat 64 sz) ∧ d₁.dmem = d.dmem ∧ d₁.df = d.df)
    (grow_reach (s := ⟨d, prog.toExecutable.addrOf j⟩) hG hgrow rfl hsz0 hng hglo hstk
      (fun a h1 h2 => hD.glob.stack a h1 (by dsimp only at h2; have := hA.hi; omega)) hD.glob.guard hD.glob.top
      fun hok d₁ hd1 hd2 hd3 => ⟨d₁, rfl, hok, hd1, hd2, hd3⟩) ?_
  rintro _ ⟨d₁, rfl, hok, hd1, hd2, hd3⟩
  have hd1rsp : (d₁.regs.get64 .rsp).toNat = sp - sz := by
    rw [hd1, rsp_set64_rsp, sub_toNat_of_le (by omega), hrsp]
  refine reach_movReg (R := .rax) (S := .rsp) hG hmov rfl ?_
  have hA₁ : Act (c.grow sz) env (Flat.RunReserved k stk) fmem
      { d₁ with regs := d₁.regs.set64 .rax (d₁.regs.get64 .rsp) } :=
    hD.act.grow (by simp only []; rw [rsp_set64_ne _ _ _ (by decide), hd1rsp, hrsp]) hd2 (by omega)
  refine Reach.mono (fun _ h => h) (Nat.le_of_eq hcxl) <| assign_reach (s := ⟨{ d₁ with regs := d₁.regs.set64 .rax (d₁.regs.get64 .rsp) }, prog.toExecutable.addrOf (j + 2 + 1)⟩) (Q := fun m' => Next fm P L I prog exts eret (.run (.scope x n b) k env stk fmem sp) (.run m' ctl)) hG hcx hkx hA₁.slots rfl fun d₂ hs₂ hr₂ hdf₂ hfk₂ => ?_
  refine ⟨_, Or.inl ⟨plus_one (Flat.Step.scope (Nat.pos_of_ne_zero hn0) (by rw [hS.stackLo, flat_alignUp, hsz]; omega)), ?_⟩⟩
  simp only [Bnd]
  rw [flat_alignUp, hsz]
  have hrax : d₁.regs.get64 .rax = d.regs.get64 .rax := by rw [hd1, get64_set64, ite_f (by decide)]
  have hval : (({ d₁ with regs := d₁.regs.set64 .rax (d₁.regs.get64 .rsp) } : MachineData).regs.get64 .rax) =
      BitVec.ofNat 64 (sp - sz) := by
    rw [get64_set64, ite_t rfl, ← hd1rsp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hval] at hs₂
  have hK : CodeK prog exts (c.grow sz) (.endScope sp k) (sp - sz) (j + (grow sz).length + 1 + cx.length + cb.length) := by
    have := CodeK.endScope (prog := prog) (exts := exts) (c := c) (k := k) (sp := sp - sz) hsz0 hsz8
      (by simpa [shrink] using hshr) (by rw [show sp - sz + sz = sp by omega, ← hend]; exact hk)
    rwa [show sp - sz + sz = sp by omega] at this
  have hrs₂ : (d₂.regs.get64 .rsp).toNat = sp - sz := by
    rw [hr₂]; simp only []; rw [rsp_set64_ne _ _ _ (by decide), hd1rsp]
  refine ⟨c.grow sz, j + (grow sz).length + 1 + cx.length, _, by rw [hcxl],
    sat_of hcb hkb (by simp only [Ctx.grow_fi]; omega) hex, hK, ?_, ?_⟩
  · exact ⟨hA.ga, hA.ar, by simp only [Ctx.grow_depth]; have := hA.depth8; omega, hA.hi16,
      by rw [hrsp] at hok; omega, by rw [hrsp] at hok; unfold guardSize at hglo; omega, hA.hi⟩
  · refine ⟨?_, hrs₂, by rw [hdf₂]; simp only []; rw [hd3]; exact hD.df, ?_, ?_⟩
    · refine hA₁.keep hs₂ ?_ hfk₂
      rw [hr₂]
    · refine hD.glob.keep fun a => ?_
      rw [(hfk₂ a).1]; simp only []; rw [hd2]
    · rw [hr₂]; simp only []
      rw [CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd1,
        CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      refine hD.chain.congr (X := 0) (by have := hA.hi16; omega) (fun a => ?_) fun a _ ha' => ?_
      · rw [(hfk₂ a).1]; simp only []; rw [hd2]
      · rw [(hfk₂ a).2 ?_]
        · simp only []; rw [hd2]
        · simp only [rsp_set64_ne _ _ _ (show Reg64.rax ≠ .rsp by decide), hd1rsp, Ctx.grow_depth, Ctx.grow_fi]
          intro ⟨h1, h2⟩
          rcases ha' with ha' | ha'
          · omega
          · have := hD.chain.above a ha'; omega

end

end VerifiedCC.Spike.CodegenProof
