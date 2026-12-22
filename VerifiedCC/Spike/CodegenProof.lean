/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Bnd
import VerifiedCC.Spike.CodegenProof.Env
import VerifiedCC.Spike.CodegenProof.Compile
import VerifiedCC.Spike.CodegenProof.Example

/-!
# Codegen proof: the backward simulation

The simulation relation `Rel i t s` between a machine state `t` and a flat
state `s`: the source silently reaches undefined behaviour; the machine
faulted in the guard, or failed (`XState.Failed`) while the source is
silently stuck; the machine is in the middle of some code (`Mid`,
with a smaller index); both wait for the environment (`WaitRel`); or the
machine is at an external stub or at `envRet`, related to a silent
successor of the source (`Edge`), about to take the boundary step.

The boundary lemma (`bnd_stmt`) turns a statement boundary into a `Mid`;
the steps of the environment (`extRet`, `callIn`) run the caller's resume
code or the callee's prologue to a statement boundary.

The main theorem, `compile_correct`: the compiled unit, laid out and
loaded in a process image whose boundary matches the unit, refines the flat
program from related initial states. `tiny_correct` instantiates every
hypothesis for a one-function program.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

section
variable (fm : FloatModel) (P : Prog) (L : Flat.Layout) (I : Image) (prog : Program) [l : WellFormedLayout prog]
  (exts : List (String × Nat)) (eret : Int64)

def RetB : XState → Flat.FState → Prop
  | .run m ctl, .ret v stk fmem sp => RetRel P L I prog exts eret v stk fmem sp m ctl
  | _, _ => False

/-- At an external stub or at `envRet`, related to a silent successor of the source. -/
def Edge (t : XState) (s : Flat.FState) : Prop :=
  ∃ s', Star (Flat.lts fm P L) s [] s' ∧ (ExtB P L I prog exts eret t s' ∨ RetB P L I prog exts eret t s')

/-- The simulation relation. -/
def Rel (i : Nat) (t : XState) (s : Flat.FState) : Prop :=
  SilentBad (Flat.lts fm P L) s ∨ (t = .fault ∨ (t.Failed ∧ SilentStuck fm P L s)) ∨ (∃ i₀ < i, Mid fm P L I prog exts eret i₀ t s) ∨
    WaitRel P L I prog exts eret t s ∨ Edge fm P L I prog exts eret t s

end

/-! ### Small facts -/

theorem u64_add8 {x : UInt64} (h : x.toNat + 8 < 2 ^ 64) : (x + 8).toNat = x.toNat + 8 := by
  rw [UInt64.toNat_add]; show (x.toNat + 8) % 2 ^ 64 = _; omega

theorem bytesOf_ofBytes8 {bs : List (BitVec 8)} (h : bs.length = 8) : Mem.bytesOf (Mem.ofBytes bs) = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => rw [ofBytes_eq, bytesOf_cat8]

theorem load_of_retAddr {m : DataMem} {a : Nat} {v : Int64} (h : RetAddr m a v) : load64 m a = some v.toBitVec := by
  unfold RetAddr at h; rw [load64_cat8, h]; simp [ofBytes_bytesOf]

theorem retAddr_of_load {m : DataMem} {a : Nat} {v : BitVec 64} (h : load64 m a = some v) :
    RetAddr m a (Int64.ofBitVec v) := by
  rw [load64_cat8] at h
  cases hr : Flat.readBytes (byte m) a 8 with
  | none => rw [hr] at h; cases h
  | some bs =>
    rw [hr] at h; cases h
    unfold RetAddr
    rw [hr, Int64.toBitVec_ofBitVec, bytesOf_ofBytes8 (mapM_range_some 8 bs hr).1]

theorem csave_of_holds {r : Reg64s} {sv : Saved} {x : UInt64} (h : sv.Holds { r with rsp := x }) :
    CSave.of r = CSave.ofSaved sv := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  simp only [CSave.of, CSave.ofSaved] at *
  rw [h1, h2, h3, h4, h5, h6]

theorem plus_ev {fm : FloatModel} {P : Prog} {L : Flat.Layout} {s s' : Flat.FState} {e : Event}
    (h : Flat.Step fm P L s (some e) s') : Plus (Flat.lts fm P L) s [e] s' := by
  simpa using Plus.step (L := Flat.lts fm P L) h (Star.refl _)

theorem reach_false {I : Image} {ctl : List Ctl} {stk : Prop} {n : Nat} {s : MachineState}
    (h : Reach I ctl stk (fun _ => False) n s) : ∃ n', Reach1 I ctl stk (fun _ => False) n' s := by
  cases h with
  | done hq => exact hq.elim
  | step h1 h2 h3 => exact ⟨_, h1, h2, h3⟩

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem wait_not_internal {stk : List Flat.FFrame} {sp : Nat} {ctl : List Ctl} {m : DataMem}
    (h : Wait P L I prog exts eret stk sp ctl m) : ∀ x k env stk', stk ≠ .internal x k env :: stk' := by
  rintro x k env stk' rfl; exact False.elim h

/-- The return slot of a waiting call stack's pending call lies in the
flat machine's free stack. -/
theorem waitSlot_free {stk : List Flat.FFrame} {sp a : Nat} (h : WaitSlot I stk sp a) :
    I.stackLo ≤ a ∧ a < sp := by
  match stk, h with
  | .pending .. :: _, h =>
    have := frameBase_le sp
    exact ⟨h.1, by have := h.2.2; omega⟩

/-- The bytes the flat memory need not agree on at a wait state are, outside
the flat free stack, reserved. -/
theorem waitRes_sub {stk : List Flat.FFrame} {sp : Nat} :
    ∀ a, (Flat.StackReserved stk sp a ∨ WaitSlot I stk sp a) → ¬ (I.stackLo ≤ a ∧ a < sp) →
      Flat.StackReserved stk sp a := by
  rintro a (h | h) hout
  · exact h
  · exact absurd (waitSlot_free h) hout

/-- What a waiting call stack says about the stack the environment may use. -/
theorem Wait.facts {stk : List Flat.FFrame} {sp : Nat} {ctl : List Ctl} {m : DataMem}
    (h : Wait P L I prog exts eret stk sp ctl m) :
    sp ≤ I.top ∧ bound I ctl ≤ sp ∧ (∀ sv ctl', ctl ≠ .env sv :: ctl') ∧
      ∀ sp', sp' % 16 = 0 → sp' ≤ bound I ctl → sp' ≤ Flat.envTop stk sp ∧ (stk ≠ [] → sp' ≤ Flat.frameBase sp) := by
  cases stk with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, by simp [bound], fun _ _ h => (by cases h), fun sp' _ h => ⟨?_, fun h => absurd rfl h⟩⟩
    simp only [bound] at h; simp only [Flat.envTop]; omega
  | cons fr stk =>
    cases fr with
    | internal => exact False.elim h
    | pending x k env =>
      obtain ⟨c, jr, sv, ctl', rfl, ⟨hsr, hres, hsl⟩, hch⟩ := h
      obtain ⟨h1, h2, h8, h16, h16'⟩ := Resume.frame hres
      obtain ⟨cx, -, -, -, hA⟩ := hres
      have hhi := hA.hi
      have hov := overhead_eq c.fi
      have hfb := frameBase_le sp
      have hfb' := frameBase_ge sp h8
      have hfb16 : Flat.frameBase sp % 16 = 0 := by unfold Flat.frameBase; omega
      refine ⟨by omega, by simp only [bound]; omega, fun _ _ h => (by cases h), fun sp' h1 h2 => ?_⟩
      simp only [bound] at h2; simp only [Flat.envTop]
      refine ⟨by omega, fun _ => by omega⟩

/-- The chain of an activation the environment called. -/
theorem Wait.chain {stk : List Flat.FFrame} {sp : Nat} {ctl : List Ctl} {m : DataMem} {hi : Nat} {sv : Saved}
    (h : Wait P L I prog exts eret stk sp ctl m) (hra : RetAddr m (hi - 8) eret) (hsv : sv.rsp.toNat = hi)
    (hle : stk ≠ [] → hi ≤ Flat.frameBase sp) :
    Chain P L I prog exts eret hi sp stk (.env sv :: ctl) m (CSave.ofSaved sv) := by
  cases stk with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact .top hra hsv rfl rfl
  | cons fr stk =>
    cases fr with
    | internal => exact False.elim h
    | pending x k env =>
      obtain ⟨c, jr, sv', ctl', rfl, hp, hch⟩ := h
      exact .pending hra hsv rfl (hle (by simp)) hp hch

omit l in
theorem skip_sat {c : Ctx} {j : Nat} (hpos : 0 < c.fi.temps) : SAt prog exts c .skip j j :=
  ⟨[], ⟨0, 0, rfl⟩, At.nil, rfl, by simpa [stmtTemps] using hpos, by simp [stmtExts]⟩

/-! ### From boundaries to the relation -/

theorem rel_bnd (hS : Setup P L I prog exts eret) {t : XState} {s : Flat.FState}
    (h : Bnd P L I prog exts eret t s) : ∃ i, Rel fm P L I prog exts eret i t s := by
  cases t with
  | run m ctl =>
    cases s with
    | run st k env stk fmem sp =>
      obtain ⟨d, pc⟩ := m
      obtain ⟨c, j, j', hpc, hsat, hk, hA, hD⟩ := h
      simp only [] at hpc; subst hpc
      rcases bnd_stmt (fm := fm) (env := env) (stk := stk) (fmem := fmem) hS hsat hk hA with hu | ⟨n, hn⟩
      · exact ⟨0, Or.inl hu⟩
      · exact ⟨n + 1, Or.inr (Or.inr (Or.inl ⟨n, Nat.lt_succ_self _, _, ctl, rfl, _, _, hn d ctl hD, id,
          fun _ h => h⟩))⟩
    | ret v stk fmem sp => exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, .refl _, Or.inr h⟩)))⟩
    | _ => exact False.elim h
  | _ => exact False.elim h

/-! ### Steps -/

theorem step_mid (hS : Setup P L I prog exts eret) {i i₀ : Nat} (hi : i₀ < i) {t t' : XState} {s : Flat.FState}
    {l : Option Event} (h : Mid fm P L I prog exts eret i₀ t s) (hst : X64.Step I t l t') :
    ∃ i' s', Rel fm P L I prog exts eret i' t' s' ∧
      (Plus (Flat.lts fm P L) s l.toList s' ∨ (Star (Flat.lts fm P L) s l.toList s' ∧ i' < i)) := by
  obtain ⟨m, ctl, rfl, Q, stk, hr, hstk, hQ⟩ := h
  obtain ⟨rfl, ht'⟩ := hr.1 l t' hst
  rcases ht' with rfl | ⟨hf, hs⟩ | ⟨m', rfl⟩
  · exact ⟨0, s, Or.inr (Or.inl (Or.inl rfl)), Or.inr ⟨.refl _, by omega⟩⟩
  · exact ⟨0, s, Or.inr (Or.inl (Or.inr ⟨hf, hstk hs⟩)), Or.inr ⟨.refl _, by omega⟩⟩
  · have hr' := hr.2.1 m' hst
    cases hr' with
    | done hq =>
      obtain ⟨s'', ⟨hp, hb⟩ | ⟨hs, he⟩⟩ := hQ m' hq
      · obtain ⟨i', hrel⟩ := rel_bnd hS hb
        exact ⟨i', s'', hrel, Or.inl hp⟩
      · exact ⟨0, s, Or.inr (Or.inr (Or.inr (Or.inr ⟨s'', hs, Or.inl he⟩))), Or.inr ⟨.refl _, by omega⟩⟩
    | step h1 h2 h3 =>
      rename_i n
      exact ⟨n + 1, s, Or.inr (Or.inr (Or.inl ⟨n, by omega, m', ctl, rfl, Q, stk, ⟨h1, h2, h3⟩, hstk, hQ⟩)),
        Or.inr ⟨.refl _, by omega⟩⟩

theorem step_edge (hS : Setup P L I prog exts eret) {t t' : XState} {s : Flat.FState} {l : Option Event}
    (h : Edge fm P L I prog exts eret t s) (hst : X64.Step I t l t') :
    ∃ s', Rel fm P L I prog exts eret 0 t' s' ∧ Plus (Flat.lts fm P L) s l.toList s' := by
  obtain ⟨s', hs, he | he⟩ := h
  · cases t with
    | run m ctl =>
      cases s' with
      | run st k env stk fmem sp =>
        cases st with
        | ext x f args =>
          obtain ⟨c, jr, haddr, har, h6, hargs, hrsp, hpend, hra, hmem, hdf, hglob, hch⟩ := he
          have hint : Intercepted I m.pc := Or.inr ⟨f, _, har, haddr⟩
          cases hst with
          | exec hni _ _ => exact absurd hint hni
          | guard hni _ _ _ | hwFault hni _ _ _ | unimpl hni _ _ => exact absurd hint hni
          | @extCall _ _ g n _ hg hn hga h16 hdf' hld =>
            have hra' : load64 m.data.dmem m.data.regs.rsp.toNat =
                some (prog.toExecutable.addrOf jr).toBitVec := by
              rw [show m.data.regs.rsp.toNat = _ from hrsp]; exact load_of_retAddr hra
            rw [hra'] at hld
            cases hld
            have hgf := hS.stub_inj g f n args.length hg har (hga.trans haddr.symm)
            subst hgf
            rw [har] at hg; cases hg
            refine ⟨.wait (.pending x k env :: stk) fmem sp,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, jr, _, ctl, rfl, hpend, hch⟩, hmem, hglob⟩))), ?_⟩
            have := hs.trans_plus (plus_ev (Flat.Step.ext (fm := fm) (P := P) (L := L) (x := x) (f := g)
              (args := args) (k := k) (env := env) (stk := stk) (m := fmem) (sp := sp)))
            rw [hargs]; simpa using this
          | retOut hpc _ _ =>
            have e := Option.some.inj (hS.envRet.symm.trans hpc)
            rw [← e] at haddr
            exact absurd haddr (hS.eret_ne f _ har)
        | _ => exact False.elim he
      | _ => exact False.elim he
    | _ => exact False.elim he
  · cases t with
    | run m ctl =>
      cases s' with
      | ret v stk fmem sp =>
        obtain ⟨sv, ctl', rfl, hpc, hrax, hhold, hdf, hglob, hmem, hwait⟩ := he
        have hint : Intercepted I m.pc := Or.inl (by rw [hpc]; exact hS.envRet)
        cases hst with
        | exec hni _ _ => exact absurd hint hni
        | guard hni _ _ _ | hwFault hni _ _ _ | unimpl hni _ _ => exact absurd hint hni
        | extCall hg _ hga _ _ => rw [hpc] at hga; exact absurd hga (hS.eret_ne _ _ hg)
        | retOut _ _ _ =>
          refine ⟨.wait stk fmem sp, Or.inr (Or.inr (Or.inr (Or.inl ⟨hwait,
            fun a => ⟨(hmem a).1, fun h => (hmem a).2 fun hr => h (Or.inl hr)⟩, hglob⟩))), ?_⟩
          have := hs.trans_plus (plus_ev (Flat.Step.retOut (fm := fm) (P := P) (L := L) (v := v) (m := fmem)
            (sp := sp) (wait_not_internal hwait)))
          have e : m.data.regs.rax.toBitVec = v := hrax
          rw [e]; simpa using this
      | _ => exact False.elim he
    | _ => exact False.elim he

/-- The environment returns from an external call. -/
theorem step_extRet (hS : Setup P L I prog exts eret) {m : MachineState} {sv : Saved} {ctl : List Ctl}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp : Nat} {v : BitVec 64} {acc : List Access}
    {m' : DataMem} {d' : MachineData} {ra : BitVec 64}
    (hw : WaitRel P L I prog exts eret (.wait m (.ext sv ra :: ctl)) (.wait stk fmem sp))
    (hEnv : X64.EnvMem I (sv.rsp.toNat + 8) m.data.dmem acc m')
    (hdm : d'.dmem = m') (hhold : sv.Holds { d'.regs with rsp := sv.rsp })
    (hrsp' : d'.regs.rsp = sv.rsp + 8) (hrax : d'.regs.rax = UInt64.ofBitVec v) (hdf' : d'.df = false) :
    ∃ i' s', Rel fm P L I prog exts eret i' (.run ⟨d', Int64.ofBitVec ra⟩ ctl) s' ∧
      Plus (Flat.lts fm P L) (.wait stk fmem sp) [.extRet v acc] s' := by
  have hG := hS.good
  obtain ⟨hwt, hmem, hglob⟩ := hw
  cases stk with
  | nil => cases hwt.2
  | cons fr stk' =>
  cases fr with
  | internal => exact False.elim hwt
  | pending x k env =>
  obtain ⟨c, jr, sv₀, ctl₀, hctl, hpend, hch⟩ := hwt
  cases hctl
  obtain ⟨hsr, hres, hsl⟩ := hpend
  obtain ⟨h1, h2, h8, h16, h16'⟩ := Resume.frame hres
  obtain ⟨hpad, hpad8⟩ := padOf_eq h1 h2 h16 h8
  obtain ⟨cx, hcx, hat, hk, hA⟩ := hres
  have hhi := hA.hi
  have hlo := hA.lo
  have htop := hS.top
  have hgl := hS.guard
  have hgs : guardSize = 4096 := rfl
  have hov := overhead_eq c.fi
  have hfb := frameBase_le sp
  have hfb' := frameBase_ge sp h8
  have hfb16 : Flat.frameBase sp % 16 = 0 := by unfold Flat.frameBase; omega
  by_cases hT : Flat.EnvTouches (Flat.StackReserved (.pending x k env :: stk') sp) acc
  · exact ⟨0, .envWrong, Or.inl ⟨.envWrong, .refl _, Or.inr trivial⟩,
      plus_ev (Flat.Step.envWrong (e := .extRet v acc)
        ⟨⟨_, _, _, _, rfl⟩, by show ∃ _, _; rw [hS.stackLo]; exact env_flat_bad hmem hEnv (by omega) waitRes_sub hT⟩)⟩
  have hR : ∀ a, (Flat.StackReserved (.pending x k env :: stk') sp a ∨ WaitSlot I (.pending x k env :: stk') sp a) →
      ¬ Flat.RunReserved k stk' a → ¬ (I.stackLo ≤ a ∧ a < sp) → byte m.data.dmem a = none := by
    intro a hRa hR'a hout
    have hRa := waitRes_sub a hRa hout
    simp only [Flat.StackReserved, Flat.RunReserved] at hRa hR'a
    rcases hRa with ha | ha | ha
    · exact hglob.guard a (by omega) (by omega)
    · exact absurd (Or.inl ha) hR'a
    · exact absurd (Or.inr ha) hR'a
  obtain ⟨hmap, hkeep, fh, fe, hEM, hAcc, hrel'⟩ := env_flat (R' := Flat.RunReserved k stk') hmem waitRes_sub hT hEnv
    (sp := sp) (by omega) hR
  have hfstep : Flat.Step fm P L (.wait (.pending x k env :: stk') fmem sp) (some (.extRet v acc))
      (.run .skip k (env.set x v) stk' fe sp) :=
    Flat.Step.extRet hT (by rw [hS.stackLo]; exact hEM) hAcc
  have hkeepR : ∀ a, sv.rsp.toNat + 8 ≤ a → Flat.StackReserved (.pending x k env :: stk') sp a →
      byte m' a = byte m.data.dmem a :=
    fun a h1 h2 => hkeep a (by omega) (fun x hx e => hT ⟨x, hx, e ▸ h2⟩)
  rw [Int64.ofBitVec_toBitVec]
  have hrsp1 : (d'.regs.get64 .rsp).toNat = Flat.frameBase sp := by
    show d'.regs.rsp.toNat = _
    rw [hrsp', u64_add8 (by omega)]; omega
  have hsl' : SlotsAt c env sp d'.dmem := by
    rw [hdm]
    exact hsl.congr (fun a ha1 ha2 => hkeepR a (by omega) (Or.inr (Or.inl ⟨by omega, by omega⟩))) hmap
  have hrax1 : d'.regs.get64 .rax = v := by show d'.regs.rax.toBitVec = v; rw [hrax]
  have hcs : CSave.of d'.regs = CSave.ofSaved sv := csave_of_holds hhold
  generalize hJ : jr + (padAdd c ++ cx).length = J at hk
  have hres := resume_reach (ctl := ctl) (stk := SilentStuck fm P L (.run .skip k (env.set x v) stk'
      (fe) sp)) (s := ⟨d', prog.toExecutable.addrOf jr⟩) hG hcx hat rfl hpad hpad8
    hrsp1 hsl' (by omega) (Q := fun t => ∃ d, t = ⟨d, prog.toExecutable.addrOf J⟩ ∧
      Dyn P L I prog exts eret c k (env.set x v) stk' (fe) sp d ctl)
    fun d hs3 hrsp3 hcs3 hdf3 hfk3 hrax3 => by
      refine ⟨d, by rw [hJ], ?_⟩
      simp only [] at hs3 hcs3 hdf3 hfk3
      rw [hrax1] at hs3
      rw [hdm] at hfk3
      have hm3 : ∀ a, (byte d.dmem a).isSome = (byte m.data.dmem a).isSome := fun a => (hfk3 a).1.trans (hmap a)
      refine ⟨⟨hs3, hrel'.keep hfk3 fun a h1' h2' => Or.inl ⟨by omega, by omega⟩, fun a h1' h2' => ?_,
        (hglob.keep hm3).top⟩, hrsp3, by rw [hdf3, hdf'], hglob.keep hm3, ?_⟩
      · rw [hrsp3] at h1' h2'; exact Or.inl ⟨by omega, by omega⟩
      · rw [hcs3, hcs]
        refine hch.congr (X := k.frame.2 - 8) (by omega) hm3 fun a ha ha' => ?_
        rw [(hfk3 a).2 (by omega)]
        refine hkeepR a (by omega) ?_
        rcases ha' with ha' | ha'
        · exact Or.inr (Or.inl ⟨by omega, ha'.2⟩)
        · exact Or.inr (Or.inr ha')
  rcases bnd_stmt (fm := fm) (env := env.set x v) (stk := stk') (fmem := fe) hS
      (skip_sat (j := J) hsl.pos) hk hA with hu | ⟨n, hn⟩
  · exact ⟨0, _, Or.inl hu, plus_ev hfstep⟩
  · have hr1 := Reach.then1 hres fun t ⟨d, e, hD⟩ => e ▸ hn d ctl hD
    exact ⟨2 + n + 1, _, Or.inr (Or.inr (Or.inl ⟨2 + n, by omega, _, ctl, rfl, _, _, hr1, id, fun _ h => h⟩)),
      plus_ev hfstep⟩


/-- The environment calls an exported function. -/
theorem step_callIn (hS : Setup P L I prog exts eret) {m : MachineState} {ctl : List Ctl}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp : Nat} {f : String} {args : List (BitVec 64)}
    {acc : List Access} {m' : DataMem} {d' : MachineData} {pc ret : Int64}
    (hw : WaitRel P L I prog exts eret (.wait m ctl) (.wait stk fmem sp))
    (hexp : I.exported f) (haddr : I.addr f = some pc) (hret : I.addr I.envRet = some ret)
    (hEnv : X64.EnvMem I (bound I ctl) m.data.dmem acc m')
    (h16 : (d'.regs.rsp.toNat + 8) % 16 = 0) (hlo : I.stackLo ≤ d'.regs.rsp.toNat)
    (hbd : d'.regs.rsp.toNat + 8 ≤ bound I ctl) (hload : load64 m' d'.regs.rsp.toNat = some ret.toBitVec)
    (hargs : (X64.argRegs d'.regs).take args.length = args) (hdm : d'.dmem = m') (hdf' : d'.df = false) :
    ∃ i' s', Rel fm P L I prog exts eret i'
        (.run ⟨d', pc⟩ (.env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } :: ctl)) s' ∧
      Plus (Flat.lts fm P L) (.wait stk fmem sp) [.callIn f args acc] s' := by
  have hG := hS.good
  obtain ⟨hwt, hmem, hglob⟩ := hw
  have hni := wait_not_internal hwt
  obtain ⟨hsptop, hbsp, hnenv, henvt⟩ := hwt.facts
  have hret' : ret = eret := Option.some.inj (hret.symm.trans hS.envRet)
  rw [hret'] at hload
  by_cases hT : Flat.EnvTouches (Flat.StackReserved stk sp) acc
  · exact ⟨0, .envWrong, Or.inl ⟨.envWrong, .refl _, Or.inr trivial⟩,
      plus_ev (Flat.Step.envWrong (e := .callIn f args acc)
        ⟨hni, Or.inl (by rw [hS.stackLo]; exact env_flat_bad hmem hEnv hbsp waitRes_sub hT)⟩)⟩
  obtain ⟨fn, hfn, hfex⟩ := (hS.exported f).mp hexp
  by_cases hlen' : args.length ≠ fn.params.length
  · refine ⟨0, .envWrong, Or.inl ⟨.envWrong, .refl _, Or.inr trivial⟩,
      plus_ev (Flat.Step.envWrong (e := .callIn f args acc) ⟨hni, Or.inr fun fn' hf' ⟨_, hl⟩ => hlen' ?_⟩)⟩
    have : some fn = some fn' := hfn.symm.trans hf'
    cases this; exact hl
  have hlen : args.length = fn.params.length := by omega
  have hLov := hS.overhead f fn hfn
  obtain ⟨jf, hlab, hovg, hp6, cp, je, hcp, hpro, hsat, hepi⟩ := hS.funcs f fn hfn
  have hpc : pc = prog.toExecutable.addrOf jf := Option.some.inj (haddr.symm.trans (image_addr hG hlab))
  subst hpc
  obtain ⟨R, hR⟩ : ∃ R, d'.regs.rsp.toNat = R := ⟨_, rfl⟩
  rw [hR] at h16 hlo hbd hload
  have hR' : (d'.regs.get64 .rsp).toNat = R := hR
  have htop := hS.top
  have hgl := hS.guard
  have hgs : guardSize = 4096 := rfl
  have hov := overhead_eq (FrameInfo.of fn)
  have hovc : (fctx L.globalAddr (arityOf P) fn).fi.overhead = (FrameInfo.of fn).overhead := rfl
  have hd0 : (fctx L.globalAddr (arityOf P) fn).depth = 0 := rfl
  obtain ⟨hesp, hesp16⟩ := henvt (R + 8) h16 hbd
  have hEnvSP : Flat.EnvSP L stk sp (R + 8) := ⟨h16, by rw [hS.stackLo]; omega, hesp⟩
  obtain ⟨hmap, hkeep, fh, fe, hEM, hAcc, hrel'⟩ := env_flat
    (R' := Flat.RunReserved (.stop sp (R + 8 - (FrameInfo.of fn).overhead) (R + 8)) stk) hmem waitRes_sub hT hEnv
    (sp := sp) hbsp (fun a hRa hR'a hout => (hR'a (Or.inr (waitRes_sub a hRa hout))).elim)
  have hglob' : Glob I m' := hglob.keep hmap
  have hkeepR : ∀ a, bound I ctl ≤ a → Flat.StackReserved stk sp a → byte m' a = byte m.data.dmem a :=
    fun a h1 h2 => hkeep a (by omega) (fun x hx e => hT ⟨x, hx, e ▸ h2⟩)
  have hraM : RetAddr m' R eret := by
    have := retAddr_of_load hload; rwa [Int64.ofBitVec_toBitVec] at this
  by_cases hfit' : R + 8 < L.stackLo + L.overhead f
  · have hfstep := Flat.Step.callInFault (fm := fm) hni hfn hfex hlen hT (by rw [hS.stackLo]; exact hEM) hAcc
      hEnvSP hfit'
    rw [hLov, hS.stackLo] at hfit'
    have hnok : ¬ (I.stackLo + ((fctx L.globalAddr (arityOf P) fn).fi.overhead - 8) ≤ (d'.regs.get64 .rsp).toNat) := by
      rw [hR', hovc]; omega
    have hpr := prologue_reach (ctl := .env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } :: ctl)
      (stk := SilentStuck fm P L .fault) (Q := fun _ => False) (c := fctx L.globalAddr (arityOf P) fn)
      (s := ⟨d', prog.toExecutable.addrOf jf⟩) hG hgl hlab (Nat.succ_pos _) rfl hovg hcp hpro rfl
      (by rw [hR']; omega) htop (by rw [hR']; omega) (by rw [hdm]; exact hglob')
      fun hok => absurd hok hnok
    obtain ⟨n', hr1⟩ := reach_false hpr
    exact ⟨n' + 1, .fault, Or.inr (Or.inr (Or.inl ⟨n', by omega, _, _, rfl, _, _, hr1, id, fun _ h => h.elim⟩)),
      plus_ev hfstep⟩
  have hfit : L.stackLo + L.overhead f ≤ R + 8 := by omega
  have hfstep := Flat.Step.callIn (fm := fm) (mh := fh) (m' := fe) hni hfn hfex hlen hT
    (by rw [hS.stackLo]; exact hEM) hAcc hEnvSP hfit
  rw [hLov] at hfstep hfit
  rw [hS.stackLo] at hfit
  have hpr := prologue_reach (ctl := .env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } :: ctl)
    (stk := SilentStuck fm P L (.run fn.body (.stop sp (R + 8 - (FrameInfo.of fn).overhead) (R + 8))
      (Flat.bindParams fn.params args) stk (fe) (R + 8 - (FrameInfo.of fn).overhead)))
    (Q := fun t => ∃ d, t = ⟨d, prog.toExecutable.addrOf (jf + 1 + (grow ((FrameInfo.of fn).overhead - 8) ++
        zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp).length)⟩ ∧
      Dyn P L I prog exts eret (fctx L.globalAddr (arityOf P) fn)
        (.stop sp (R + 8 - (FrameInfo.of fn).overhead) (R + 8)) (Flat.bindParams fn.params args) stk
        (fe) (R + 8 - (FrameInfo.of fn).overhead) d
        (.env { Saved.of d'.regs with rsp := d'.regs.rsp + 8 } :: ctl))
    (c := fctx L.globalAddr (arityOf P) fn)
    (s := ⟨d', prog.toExecutable.addrOf jf⟩) hG hgl hlab (Nat.succ_pos _) rfl hovg hcp hpro rfl
    (by rw [hR']; omega) htop (by rw [hR']; omega) (by rw [hdm]; exact hglob') fun hok d₂ p1 p2 p3 p4 p5 => by
      refine ⟨d₂, rfl, ?_⟩
      simp only [] at p1 p2 p3 p4 p5
      rw [← hlen, hargs] at p1
      rw [hR', hovc] at p2 p5
      rw [hdm] at p5
      have hm2 : ∀ a, (byte d₂.dmem a).isSome = (byte m.data.dmem a).isSome := fun a => (p5 a).1.trans (hmap a)
      refine ⟨⟨p1, hrel'.keep p5 fun a h1 h2 => Or.inl (by dsimp only [Flat.FCont.frame]; omega),
        fun a h1 h2 => Or.inl ?_, (hglob'.keep fun a => (p5 a).1).top⟩, by rw [p2]; omega, by rw [p4, hdf'],
        hglob.keep hm2, ?_⟩
      · simp only [hd0, hovc, p2] at h1 h2; dsimp only [Flat.FCont.frame]; omega
      · rw [p3]
        refine (hwt.congr (X := bound I ctl) (fun sv _ ctl' e => by rw [e]; exact Nat.le_refl _) hm2
          fun a ha hr => by rw [(p5 a).2 (by omega), hkeepR a ha hr]).chain ?_ ?_ hesp16
        · dsimp only [Flat.FCont.frame]
          rw [Nat.add_sub_cancel]; exact hraM.congr fun b h1 h2 => (p5 b).2 (by omega)
        · show (d'.regs.rsp + 8).toNat = _
          rw [u64_add8 (by omega), hR]; rfl
  have hstop : Flat.FCont.stop sp (R + 8 - (FrameInfo.of fn).overhead) (R + 8) =
      .stop sp (R + 8 - (FrameInfo.of fn).overhead)
        (R + 8 - (FrameInfo.of fn).overhead + (fctx L.globalAddr (arityOf P) fn).fi.overhead) := by
    rw [hovc]; congr 1; omega
  have hK : CodeK prog exts (fctx L.globalAddr (arityOf P) fn)
      (.stop sp (R + 8 - (FrameInfo.of fn).overhead) (R + 8)) (R + 8 - (FrameInfo.of fn).overhead) je := by
    rw [hstop]; exact .stop rfl hepi
  have hAK : ActOK P L I (fctx L.globalAddr (arityOf P) fn)
      (.stop sp (R + 8 - (FrameInfo.of fn).overhead) (R + 8)) (R + 8 - (FrameInfo.of fn).overhead) :=
    ⟨rfl, rfl, rfl, by dsimp only [Flat.FCont.frame]; omega, by omega, by omega,
      by dsimp only [Flat.FCont.frame]; omega⟩
  rcases bnd_stmt (fm := fm) (env := Flat.bindParams fn.params args) (stk := stk)
      (fmem := fe) hS hsat hK hAK with hu | ⟨n, hn⟩
  · exact ⟨0, _, Or.inl hu, plus_ev hfstep⟩
  · have hr1 := Reach.then1 hpr fun t ⟨d, e, hD⟩ => e ▸ hn d _ hD
    exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨_, Nat.lt_succ_self _, _, _, rfl, _, _, hr1, id, fun _ h => h⟩)),
      plus_ev hfstep⟩

theorem step_wait (hS : Setup P L I prog exts eret) {t t' : XState} {s : Flat.FState} {l : Option Event}
    (h : WaitRel P L I prog exts eret t s) (hst : X64.Step I t l t') :
    ∃ i' s', Rel fm P L I prog exts eret i' t' s' ∧ Plus (Flat.lts fm P L) s l.toList s' := by
  cases t with
  | wait m ctl =>
    cases s with
    | wait stk fmem sp =>
      cases hst with
      | extRet hEnv hdm hhold hrsp hrax hdf => exact step_extRet hS h hEnv hdm hhold hrsp hrax hdf
      | callIn _ hexp haddr hret _ hEnv h16 hlo hbd hload hargs hdm hdf =>
        exact step_callIn hS h hexp haddr hret hEnv h16 hlo hbd hload hargs hdm hdf
    | _ => exact False.elim h
  | _ => exact False.elim h

/-! ### Progress -/

theorem progress_wait {m : MachineState} {ctl : List Ctl} {s : Flat.FState}
    (h : WaitRel P L I prog exts eret (.wait m ctl) s) (hnf : ctl ≠ []) :
    ∃ l t', X64.Step I (.wait m ctl) l t' := by
  cases s with
  | wait stk fmem sp =>
    obtain ⟨hwt, -, -⟩ := h
    cases stk with
    | nil => exact absurd hwt.2 hnf
    | cons fr stk =>
      cases fr with
      | internal => exact False.elim hwt
      | pending x k env =>
        obtain ⟨c, jr, sv, ctl', rfl, ⟨hsr, -, -⟩, -⟩ := hwt
        exact ⟨_, _, X64.Step.extRet (v := 0) (acc := []) (m' := m.data.dmem)
          (d' := { m.data with regs := { m.data.regs with rbx := sv.rbx, rbp := sv.rbp, r12 := sv.r12, r13 := sv.r13, r14 := sv.r14, r15 := sv.r15, rsp := sv.rsp + 8, rax := UInt64.ofBitVec 0 }, df := false })
          ⟨_, fun a => ⟨fun _ => rfl, fun _ => rfl⟩, .nil⟩ rfl
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl⟩
  | _ => exact False.elim h

theorem progress_edge (hS : Setup P L I prog exts eret) {t : XState} {s : Flat.FState}
    (h : Edge fm P L I prog exts eret t s) : ∃ l t', X64.Step I t l t' := by
  obtain ⟨s', -, he | he⟩ := h
  · cases t with
    | run m ctl =>
      cases s' with
      | run st k env stk fmem sp =>
        cases st with
        | ext x f args =>
          obtain ⟨c, jr, haddr, har, h6, hargs, hrsp, ⟨hsr, hres, hsl⟩, hra, hmem, hdf, hglob, hch⟩ := he
          obtain ⟨h1, h2, h8, -, h16'⟩ := Resume.frame hres
          have hfb' := frameBase_ge sp h8
          have hfb := frameBase_le sp
          have hfb16 : Flat.frameBase sp % 16 = 0 := by unfold Flat.frameBase; omega
          have hr : m.data.regs.rsp.toNat = Flat.frameBase sp - 8 := hrsp
          obtain ⟨-, -, -, -, hA⟩ := hres
          have hlo := hA.lo
          have hhi := hA.hi
          have hgs := hS.guard
          have hld : load64 m.data.dmem m.data.regs.rsp.toNat =
              some (prog.toExecutable.addrOf jr).toBitVec := by rw [hr]; exact load_of_retAddr hra
          -- the slot is mapped, so it is not in the guard just below `stackLo`
          have hslo : I.stackLo ≤ m.data.regs.rsp.toNat := by
            refine Nat.le_of_not_lt fun hc => ?_
            have hn := hglob.guard m.data.regs.rsp.toNat (by unfold guardSize at hgs; omega) (by omega)
            rw [hr] at hn hld
            unfold load64 at hld; rw [hn] at hld; cases hld
          exact ⟨_, _, X64.Step.extCall har h6 haddr (by rw [hr]; omega) hdf hld hslo
            (by rw [hr]; omega)⟩
        | _ => exact False.elim he
      | _ => exact False.elim he
    | _ => exact False.elim he
  · cases t with
    | run m ctl =>
      cases s' with
      | ret v stk fmem sp =>
        obtain ⟨sv, ctl', rfl, hpc, -, hhold, hdf, -⟩ := he
        exact ⟨_, _, X64.Step.retOut (by rw [hpc]; exact hS.envRet) hhold hdf⟩
      | _ => exact False.elim he
    | _ => exact False.elim he

/-! ### The simulation -/

/-- The backward simulation, given the static facts. -/
def sim (hS : Setup P L I prog exts eret) : BSim (X64.lts I) (Flat.lts fm P L) where
  R := Rel fm P L I prog exts eret
  final := by
    intro i t s h hf
    rcases h with hu | (rfl | ⟨hft, -⟩) | ⟨i₀, -, m, ctl, rfl, -⟩ | hw | ⟨s', -, he | he⟩
    · exact Or.inl hu
    · exact False.elim hf
    · cases t <;> first | exact False.elim hft | exact False.elim hf
    · exact False.elim hf
    · cases t with
      | wait m ctl =>
        cases s with
        | wait stk fmem sp =>
          cases ctl with
          | cons => exact False.elim hf
          | nil =>
            obtain ⟨hwt, -, -⟩ := hw
            cases stk with
            | nil => exact Or.inr ⟨_, .refl _, trivial⟩
            | cons fr stk =>
              cases fr with
              | internal => exact False.elim hwt
              | pending => obtain ⟨_, _, _, _, h, -⟩ := hwt; cases h
        | _ => exact False.elim hw
      | _ => exact False.elim hw
    · cases t with
      | run => cases s' <;> first | exact False.elim hf | exact False.elim he
      | _ => exact False.elim he
    · cases t with
      | run => exact False.elim hf
      | _ => cases s' <;> exact False.elim he
  ub := fun _ h => h.elim
  envBad := fun _ h => h.elim
  trap := fun _ h => h.elim
  progress := by
    intro i t s h hnf
    rcases h with hu | (rfl | ⟨-, hs⟩) | ⟨i₀, -, m, ctl, rfl, Q, stk, hr, hstk, -⟩ | hw | he
    · exact Or.inl hu
    · exact Or.inr (Or.inr (Or.inl trivial))
    · exact Or.inr (Or.inl hs)
    · rcases hr.2.2 with ⟨t', ht⟩ | hs
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨none, t', ht⟩)))
      · exact Or.inr (Or.inl (hstk hs))
    · cases t with
      | wait m ctl =>
        refine Or.inr (Or.inr (Or.inr (Or.inr (progress_wait hw fun h => hnf ?_))))
        subst h; trivial
      | _ => cases s <;> exact False.elim hw
    · exact Or.inr (Or.inr (Or.inr (Or.inr (progress_edge hS he))))
  step := by
    intro i t s l t' h hst
    rcases h with hu | (rfl | ⟨hft, -⟩) | ⟨i₀, hi, hm⟩ | hw | he
    · exact Or.inl hu
    · cases hst
    · cases t <;> first | exact False.elim hft | cases (show X64.Step I _ _ _ from hst)
    · exact Or.inr (step_mid hS hi hm hst)
    · obtain ⟨i', s', h1, h2⟩ := step_wait hS hw hst
      exact Or.inr ⟨i', s', h1, Or.inl h2⟩
    · obtain ⟨s', h1, h2⟩ := step_edge hS he hst
      exact Or.inr ⟨0, s', h1, Or.inl h2⟩

/-- Refinement from related initial waiting states, given the static facts. -/
theorem refines_of_setup (hS : Setup P L I prog exts eret) {s₀ : MachineState} {f₀ : Flat.FMem}
    (hmem : ∀ a, byte s₀.data.dmem a = f₀ a) (hglob : Glob I s₀.data.dmem) :
    Refines (X64.lts I) (.wait s₀ []) (Flat.lts fm P L) (.wait [] f₀ I.top) :=
  (sim (fm := fm) hS).refines (i := 0)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, fun a => ⟨by rw [hmem], fun _ => hmem a⟩, hglob⟩))))

end

/-! ### The main theorem -/

/-- **Code generation is correct.** If `compile P globalAddr` succeeds, then
for every layout of its code and every process image that loads it, whose
externals and their argument counts, exported functions and environment
return label are the unit's, whose code range covers the code, and whose
guard is at least `guardSize` bytes: the machine started waiting in a state
the loader set up (`Loaded`: code unmapped, stack mapped, guard and last
byte unmapped) refines the flat semantics (with the frame overheads and
globals of the unit and the same stack bottom) started waiting with the
same bytes and the stack pointer at the top of the stack. -/
theorem compile_correct (fm : FloatModel) {P : Prog} {globalAddr : String → Option Nat} {out : Output}
    (hc : compile P globalAddr = .ok out) [l : WellFormedLayout out.code] (I : Image)
    (hexe : I.exe = out.code.toExecutable) (hext : ∀ g, I.extArity g = out.externs.lookup g)
    (hexp : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true)
    (henv : I.envRet = Codegen.envRet)
    (hcode : ∃ r ∈ I.code, r.1 ≤ l.start.toBitVec.toNat ∧ l.start.toBitVec.toNat + Kraken.Program.size out.code ≤ r.2)
    (hguard : I.guardLo + guardSize ≤ I.stackLo) (hro : I.readOnly = [])
    (L : Flat.Layout) (hov : L.overhead = out.frame) (hsl : L.stackLo = I.stackLo)
    (hga : L.globalAddr = globalAddr)
    (s₀ : MachineState) (hload : Loaded I s₀) (f₀ : Flat.FMem) (hmem : ∀ a, byte s₀.data.dmem a = f₀ a) :
    Refines (X64.lts I) (.wait s₀ []) (Flat.lts fm P L) (.wait [] f₀ I.top) := by
  obtain ⟨r, hr, h1, h2⟩ := hcode
  obtain ⟨eret, hS⟩ := setup_of_compile hc hexe hext hexp henv ⟨r, hr, h1, h2, hload.codeHi r hr⟩ hguard hload.top
    (fun f => by rw [hov]) hsl hga hro
  exact refines_of_setup hS hmem ⟨hload.stack, hload.guard, hload.last⟩

/-! ### The hypotheses are satisfiable -/

/-- Memory with `[lo, lo + n)` mapped (to zero). -/
@[irreducible] def stackMem (lo n : Nat) : DataMem :=
  (List.range n).foldl (fun m i => m.insert (BitVec.ofNat 64 (lo + i)) (UInt8.ofBitVec 0)) ∅

theorem byte_stackMem {lo n : Nat} (h : lo + n ≤ 2 ^ 64) (a : Nat) :
    (byte (stackMem lo n) a).isSome = decide (lo ≤ a ∧ a < lo + n) := by
  induction n with
  | zero =>
    simp only [stackMem, List.range_zero, List.foldl_nil, byte]
    split <;> simp
  | succ n ih =>
    have e : stackMem lo (n + 1) = (stackMem lo n).insert (BitVec.ofNat 64 (lo + n)) (UInt8.ofBitVec 0) := by
      simp only [stackMem, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlt : lo + n < 2 ^ 64 := by omega
    rw [e, byte_insert _ hlt]
    by_cases ha : a = lo + n
    · subst ha; simp
    · rw [ite_f ha, ih (by omega)]
      by_cases h1 : lo ≤ a ∧ a < lo + n
      · rw [decide_eq_true h1, decide_eq_true (by omega)]
      · rw [decide_eq_false h1, decide_eq_false (by omega)]

theorem tinyLayout_start : tinyLayout.start.toBitVec.toNat = 0x1000 := by decide

/-- The flat layout of `tinyProg` in `tinyImage`. -/
def tinyFlat : Flat.Layout where
  stackLo := 0x11000
  globalAddr := fun _ => none
  overhead := tinyOut.frame

/-- The initial machine state: the stack `[0x11000, 0x20000)` mapped. -/
def tinyState : MachineState := ⟨{ dmem := stackMem 0x11000 0xF000 }, 0⟩

theorem tiny_ext : ∀ g, tinyImage.extArity g = tinyOut.externs.lookup g := fun g => by
  have : tinyOut.externs = [] := by decide +kernel
  rw [this]; rfl

theorem tiny_exp : ∀ f, tinyImage.exported f ↔ ∃ fn, tinyProg.funcs.lookup f = some fn ∧ fn.exported = true := by
  intro f
  simp only [tinyImage, tinyProg]
  constructor
  · rintro rfl; exact ⟨_, rfl, rfl⟩
  · rintro ⟨fn, h, -⟩
    refine Classical.byContradiction fun hf => ?_
    simp only [List.lookup_cons, List.lookup_nil] at h
    have : (f == "main") = false := by simpa using hf
    rw [this] at h; cases h

theorem tiny_code : ∃ r ∈ tinyImage.code, r.1 ≤ tinyLayout.start.toBitVec.toNat ∧
    tinyLayout.start.toBitVec.toNat + Kraken.Program.size tinyOut.code ≤ r.2 := by
  have hsize : Kraken.Program.size tinyOut.code ≤ 0x1000 := by decide +kernel
  refine ⟨(0x1000, 0x2000), by simp [tinyImage], ?_⟩
  rw [tinyLayout_start]; omega

/-- The loader assumption holds for `tinyState`. -/
theorem tiny_loaded : Loaded tinyImage tinyState := by
  have hb := byte_stackMem (lo := 0x11000) (n := 0xF000) (by decide)
  have hnone : ∀ a, ¬ (0x11000 ≤ a ∧ a < 0x11000 + 0xF000) → byte tinyState.data.dmem a = none := fun a ha => by
    have := hb a; rw [decide_eq_false ha] at this
    show byte (stackMem 0x11000 0xF000) a = none
    cases h : byte (stackMem 0x11000 0xF000) a with
    | none => rfl
    | some => rw [h] at this; cases this
  have hcode : ∀ r ∈ tinyImage.code, r = (0x1000, 0x2000) := fun r hr => by simpa [tinyImage] using hr
  refine ⟨fun r hr a h1 h2 => hnone a ?_, fun r hr => by rw [hcode r hr]; decide,
    by simp only [tinyImage]; exact List.pairwise_singleton _ _, fun a h1 h2 => hnone a ?_, fun a h1 h2 => ?_, ?_,
    hnone _ (by omega), fun r hr => by rw [hcode r hr]; decide, by decide,
    boundary_of_compile (l := tinyLayout) tiny_ok rfl tiny_ext tiny_exp rfl
      (by obtain ⟨r, hr, h1, h2⟩ := tiny_code; exact ⟨r, hr, h1, h2, by rw [hcode r hr]; decide⟩),
    extent_of_compile (l := tinyLayout) rfl tiny_code (fun r hr => by rw [hcode r hr]; decide),
    labels_of_compile (l := tinyLayout) tiny_ok rfl,
    ⟨by decide, by decide, fun a h => hnone a (by omega)⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩
  · rw [hcode r hr] at h1 h2; omega
  all_goals simp only [tinyImage] at *
  · omega
  · have := hb a; rw [decide_eq_true (by omega)] at this; exact this
  · omega

theorem tiny_guard : tinyImage.guardLo + guardSize ≤ tinyImage.stackLo := by
  simp only [tinyImage, guardSize]; omega

/-- Every hypothesis of `compile_correct` holds for `tinyProg`. -/
theorem tiny_correct (fm : FloatModel) :
    Refines (X64.lts tinyImage) (.wait tinyState []) (Flat.lts fm tinyProg tinyFlat)
      (.wait [] (byte tinyState.data.dmem) tinyImage.top) :=
  compile_correct (l := tinyLayout) fm tiny_ok tinyImage rfl tiny_ext tiny_exp rfl tiny_code tiny_guard rfl tinyFlat
    rfl rfl rfl tinyState tiny_loaded _ (fun _ => rfl)

end VerifiedCC.Spike.CodegenProof
