/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Alloc.Exec

/-!
# The relation of the renaming's simulation

docs/design/SSA.md, section 5.5 (A3). A running activation of the renamed
function is related to one of the original at the same point of the same
block (`RunRel`) when every field but the registers is equal and
`a'.regs (σ v) = a.regs v` for every `v` live at that point; a suspended
one (`SuspRel`) likewise at the point after its call, for every register
live there other than the call's result. States are related when they
have the same shape, memory and environment fields, and related frames.

Also here: the liveness facts the steps use (`after_exec`, `edge_regs`),
inversions of `rename`, and the stack-level lookups (`stkReserved`,
`envTop`, `EnvResp`, `EnvWrong`) on related stacks.
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

variable (S : Func → VReg → VReg)

/-- A running activation of the renamed function and one of the original,
at the same point of the same block. -/
structure RunRel (a' : Act) (code' : List Mx.Instr) (term' : Mx.Term) (a : Act) (code : List Mx.Instr)
    (term : Mx.Term) : Prop where
  same : Same a' a
  fn : a'.fn = renF S a.fn
  pos : ∃ l b pre, a.fn.block l = some b ∧ b.body = pre ++ code ∧ b.term = term
  ecode : code' = code.map (Mx.Instr.rename (S a.fn))
  eterm : term' = term.rename (S a.fn)
  regs : ∀ v ∈ liveBefore a.fn (liveIn a.fn) code term, a'.regs (S a.fn v) = a.regs v

/-- Suspended activations, after a call instruction whose definitions are
the result register. -/
structure SuspRel (a' : Act) (ret' : Option (Bits × Bool × Option VReg)) (rest' : List Mx.Instr) (term' : Mx.Term)
    (a : Act) (ret : Option (Bits × Bool × Option VReg)) (rest : List Mx.Instr) (term : Mx.Term) : Prop where
  same : Same a' a
  fn : a'.fn = renF S a.fn
  eret : ret' = ret.map fun p => (p.1, p.2.1, p.2.2.map (S a.fn))
  ecode : rest' = rest.map (Mx.Instr.rename (S a.fn))
  eterm : term' = term.rename (S a.fn)
  pos : ∃ l b pre i, a.fn.block l = some b ∧ b.body = pre ++ i :: rest ∧ b.term = term ∧
    i.defs = (ret.bind (·.2.2)).toList ∧ i.copy = none
  regs : ∀ v ∈ liveBefore a.fn (liveIn a.fn) rest term, v ∉ (ret.bind (·.2.2)).toList →
    a'.regs (S a.fn v) = a.regs v

inductive FrRel : Frame → Frame → Prop
  | internal {a' ret' rest' term' a ret rest term} : SuspRel S a' ret' rest' term' a ret rest term →
      FrRel (.internal a' ret' rest' term') (.internal a ret rest term)
  | pending {a' ret' rest' term' a ret rest term} : SuspRel S a' ret' rest' term' a ret rest term →
      FrRel (.pending a' ret' rest' term') (.pending a ret rest term)

inductive StkRel : List Frame → List Frame → Prop
  | nil : StkRel [] []
  | cons {f' f s' s} : FrRel S f' f → StkRel s' s → StkRel (f' :: s') (f :: s)

inductive SR : State → State → Prop
  | run {a' code' term' stk' a code term stk m} : RunRel S a' code' term' a code term → StkRel S stk' stk →
      SR (.run a' code' term' stk' m) (.run a code term stk m)
  | wait {stk' stk m sp h} : StkRel S stk' stk → SR (.wait stk' m sp h) (.wait stk m sp h)
  | fault : SR .fault .fault
  | wrong : SR .wrong .wrong
  | envWrong : SR .envWrong .envWrong
  | halted : SR .halted .halted
  | trapped : SR .trapped .trapped

/-! ### Stacks -/

variable {S}

theorem Same.with {a' a : Act} (h : Same a' a) (ρ' ρ : Regs) : Same { a' with regs := ρ' } { a with regs := ρ } :=
  ⟨h.unit, h.base, h.frame, h.outSP, h.heap, h.slots, h.sig, h.va, h.vaOut, h.sp, h.dyn, h.tables⟩

theorem Same.withVa {a' a : Act} (h : Same a' a) (n : Nat) : Same { a' with vaOut := n } { a with vaOut := n } :=
  ⟨h.unit, h.base, h.frame, h.outSP, h.heap, h.slots, h.sig, h.va, rfl, h.sp, h.dyn, h.tables⟩

theorem RunRel.withVa {a' a : Act} {code' code : List Mx.Instr} {term' term : Mx.Term}
    (h : RunRel S a' code' term' a code term) (n : Nat) :
    RunRel S { a' with vaOut := n } code' term' { a with vaOut := n } code term :=
  ⟨h.same.withVa n, h.fn, h.pos, h.ecode, h.eterm, h.regs⟩

theorem Same.ofFn {a' a : Act} (hfn : a'.fn = renF S a.fn) (hu : a'.unit = a.unit) (hb : a'.base = a.base)
    (hf : a'.frame = a.frame) (ho : a'.outSP = a.outSP) (hh : a'.heap = a.heap) (hv : a'.vaOut = a.vaOut)
    (hsp : a'.sp = a.sp) (hd : a'.dyn = a.dyn) : Same a' a :=
  ⟨hu, hb, hf, ho, hh, by rw [hfn]; rfl, by rw [hfn]; rfl, by rw [hfn]; rfl, hv, hsp, hd, by rw [hfn]; rfl⟩

theorem stkReserved_rel {stk' stk : List Frame} (h : StkRel S stk' stk) : stkReserved stk' = stkReserved stk := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    cases hf with
    | internal h => funext x; simp only [stkReserved]; rw [h.same.reserved, ih]
    | pending h => funext x; simp only [stkReserved]; rw [h.same.reserved, h.same.sp, ih]

theorem pendSps_rel {stk' stk : List Frame} (h : StkRel S stk' stk) : pendSps stk' = pendSps stk := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    cases hf with
    | internal h => exact ih
    | pending h => simp only [pendSps]; rw [h.same.sp, ih]

theorem chainBase_rel {stk' stk : List Frame} (h : StkRel S stk' stk) :
    ∀ {a' a : Act}, a'.base = a.base → chainBase a' stk' = chainBase a stk := by
  induction h with
  | nil => intro a' a hb; exact hb
  | cons hf _ ih =>
    intro a' a hb
    cases hf with
    | internal h => exact ih h.same.base
    | pending h => exact hb

theorem envReserved_rel {FL : Bridge.FlatLayout} {stk' stk : List Frame} (h : StkRel S stk' stk) :
    envReserved FL stk' = envReserved FL stk := by
  funext x; simp only [envReserved, stkReserved_rel h, pendSps_rel h]

theorem accReserved_rel {FL : Bridge.FlatLayout} {a' a : Act} {stk' stk : List Frame} (hs : Same a' a)
    (h : StkRel S stk' stk) : accReserved FL a' stk' = accReserved FL a stk := by
  funext x; simp only [accReserved, hs.reserved, stkReserved_rel h, pendSps_rel h, hs.heap]

theorem stkVolB_rel {stk' stk : List Frame} (h : StkRel S stk' stk) : stkVolB stk' = stkVolB stk := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    cases hf with
    | internal h => funext x; simp only [stkVolB]; rw [h.same.volSlotB, ih]
    | pending h => funext x; simp only [stkVolB]; rw [h.same.volSlotB, ih]

theorem volByte_rel {FL : Bridge.FlatLayout} {a' a : Act} {stk' stk : List Frame} (hs : Same a' a)
    (h : StkRel S stk' stk) : volByte FL a' stk' = volByte FL a stk := by
  funext x; simp only [volByte, hs.volSlotB, stkVolB_rel h]

theorem ordReserved_rel {FL : Bridge.FlatLayout} {a' a : Act} {stk' stk : List Frame} (hs : Same a' a)
    (h : StkRel S stk' stk) : ordReserved FL a' stk' = ordReserved FL a stk := by
  funext x; simp only [ordReserved, accReserved_rel hs h]

theorem snapAt_rel {FL : Bridge.FlatLayout} {stk' stk : List Frame} (h : StkRel S stk' stk) (sp : Nat) (hp : Bridge.Flat.Heap)
    (m : FMem) (sn : C.Snapshot) : SnapAt FL (.windows FL) stk' sp hp m sn = SnapAt FL (.windows FL) stk sp hp m sn := by
  unfold SnapAt; simp only [stkReserved_rel h, pendSps_rel h, EnvStack.windows_free_fn]

theorem envTop_rel {stk' stk : List Frame} (h : StkRel S stk' stk) (sp : Nat) : envTop stk' sp = envTop stk sp := by
  cases h with
  | nil => rfl
  | cons hf _ => cases hf <;> rfl

theorem EnvSP_rel {FL : Bridge.FlatLayout} {stk' stk : List Frame} (h : StkRel S stk' stk) :
    EnvSP FL (.windows FL) stk' = EnvSP FL (.windows FL) stk := by
  funext sp hp sp'; unfold EnvSP; simp only [EnvStack.windows_top]; rw [envTop_rel h]

theorem notInternal_rel {stk' stk : List Frame} (h : StkRel S stk' stk) :
    (∀ c ret is t stk'', stk' ≠ .internal c ret is t :: stk'') ↔ (∀ c ret is t stk'', stk ≠ .internal c ret is t :: stk'') := by
  cases h with
  | nil => simp
  | cons hf _ =>
    cases hf with
    | internal _ => exact ⟨fun h => (h _ _ _ _ _ rfl).elim, fun h => (h _ _ _ _ _ rfl).elim⟩
    | pending _ => simp

variable (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem envResp_rel {stk' stk : List Frame} (h : StkRel S stk' stk) :
    EnvResp (P.map (renU S)) FL (.windows FL) stk' = EnvResp P FL (.windows FL) stk := by
  rw [EnvResp_renU]; funext sp m hp ops m'; unfold EnvResp; simp only [envReserved_rel h, EnvStack.windows_free_fn, pendSps_rel h]

theorem envRespBad_rel {stk' stk : List Frame} (h : StkRel S stk' stk) :
    EnvRespBad (P.map (renU S)) FL (.windows FL) stk' = EnvRespBad P FL (.windows FL) stk := by
  rw [EnvRespBad_renU]; funext sp m hp ops; unfold EnvRespBad; simp only [envReserved_rel h, EnvStack.windows_free_fn, pendSps_rel h]

theorem resultFits_rename (σ : VReg → VReg) (ret : Option (Bits × Bool × Option VReg)) (v : Option C.AbiVal) :
    resultFits (ret.map fun p => (p.1, p.2.1, p.2.2.map σ)) v = resultFits ret v := by
  rcases ret with _ | ⟨w, _ | _, r⟩ <;> rcases v with _ | ⟨n, x⟩ | ⟨_, _⟩ | _ | _ <;> rfl

theorem argsShape_rename (σ : VReg → VReg) (ps : List (Bits × VReg)) (fl : List Bool) (args : List C.AbiVal) :
    ArgsShape (ps.map fun p => (p.1, σ p.2)) fl args ↔ ArgsShape ps fl args := by
  unfold ArgsShape
  rw [List.zipWith_map_left]

theorem envWrong_rel {stk' stk : List Frame} (h : StkRel S stk' stk) (m : FMem) (sp : Nat) (hp : Bridge.Flat.Heap)
    (ev : C.Event) : EnvWrong (P.map (renU S)) FL (.windows FL) stk' m sp hp ev ↔ EnvWrong P FL (.windows FL) stk m sp hp ev := by
  cases ev with
  | extRet v ops =>
    simp only [EnvWrong]
    rw [envRespBad_rel P FL h]
    constructor
    · rintro ⟨a', r', rest', t', stk'', rfl, hfit, hb⟩
      cases h with
      | cons hf _ =>
        cases hf with
        | pending hs =>
          refine ⟨_, _, _, _, _, rfl, ?_, hb⟩
          rw [hs.eret, resultFits_rename] at hfit; exact hfit
    · rintro ⟨a, r, rest, t, stk'', rfl, hfit, hb⟩
      cases h with
      | cons hf _ =>
        cases hf with
        | pending hs =>
          refine ⟨_, _, _, _, _, rfl, ?_, hb⟩
          rw [hs.eret, resultFits_rename]; exact hfit
  | callIn fa args ops =>
    simp only [EnvWrong, CallInShape]
    rw [envResp_rel P FL h, envRespBad_rel P FL h, findByAddr_renU]
    cases findByAddr P FL fa with
    | none => simp
    | some p =>
      rcases p with ⟨u, fn⟩
      have hf : argsFit (renF S fn).params (renF S fn).pflt args = argsFit fn.params fn.pflt args := by
        rw [renF, Func.rename_params, argsFit_rename]; rfl
      have hs : ArgsShape (renF S fn).params (renF S fn).pflt args ↔ ArgsShape fn.params fn.pflt args := by
        rw [renF, Func.rename_params, argsShape_rename]; rfl
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false,
        false_or]
      have hv : (renF S fn).va = fn.va := rfl
      refine and_congr ?_ ?_
      · constructor
        · rintro (⟨u', fn', ⟨rfl, rfl⟩, h2⟩ | ⟨u', fn', ⟨rfl, rfl⟩, h1, h2⟩)
          · exact .inl ⟨_, _, ⟨rfl, rfl⟩, hv ▸ h2⟩
          · exact .inr ⟨_, _, ⟨rfl, rfl⟩, hv ▸ h1, hs.1 h2⟩
        · rintro (⟨u', fn', ⟨rfl, rfl⟩, h2⟩ | ⟨u', fn', ⟨rfl, rfl⟩, h1, h2⟩)
          · exact .inl ⟨_, _, ⟨rfl, rfl⟩, hv.symm ▸ h2⟩
          · exact .inr ⟨_, _, ⟨rfl, rfl⟩, hv.symm ▸ h1, hs.2 h2⟩
      constructor
      · rintro (h1 | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩ | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩)
        · exact .inl h1
        · exact .inr (.inl ⟨u, fn, m', ⟨rfl, rfl⟩, hr, hv ▸ hb⟩)
        · exact .inr (.inr ⟨u, fn, m', ⟨rfl, rfl⟩, hr, hf ▸ hb⟩)
      · rintro (h1 | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩ | ⟨u', fn', m', ⟨rfl, rfl⟩, hr, hb⟩)
        · exact .inl h1
        · exact .inr (.inl ⟨u, renF S fn, m', ⟨rfl, rfl⟩, hr, hv.symm ▸ hb⟩)
        · exact .inr (.inr ⟨u, renF S fn, m', ⟨rfl, rfl⟩, hr, hf ▸ hb⟩)
  | exit s ops => simp only [EnvWrong]; rw [envRespBad_rel P FL h]
  | abort ops => simp only [EnvWrong]; rw [envRespBad_rel P FL h]
  | envStep ops =>
    simp only [EnvWrong]
    rw [envRespBad_rel P FL h]
    constructor
    · rintro ⟨a', r', rest', t', stk'', rfl, hb⟩
      cases h with
      | cons hf _ => cases hf with | pending hs => exact ⟨_, _, _, _, _, rfl, hb⟩
    · rintro ⟨a, r, rest, t, stk'', rfl, hb⟩
      cases h with
      | cons hf _ => cases hf with | pending hs => exact ⟨_, _, _, _, _, rfl, hb⟩
  | extCall f args => simp [EnvWrong]
  | retOut v => simp [EnvWrong]
  | vol w x v => simp [EnvWrong]
  | volRMW x o v => simp [EnvWrong]
  | asm info ins => simp [EnvWrong]
  | asmRet outs ops l => simp [EnvWrong]
  | asmStep ops => simp [EnvWrong]
  | callInUncovered fa ops => simp [EnvWrong]
  | forbidden => simp [EnvWrong]

/-! ### Inversions of `rename` -/

theorem Instr.rename_call {σ : VReg → VReg} {i : Mx.Instr} {f : SymRef} {args : List Arg}
    {ret : Option (Bits × Bool × Option VReg)} (h : i.rename σ = .call f args ret) :
    ∃ args₀ ret₀, i = .call f args₀ ret₀ ∧ args = args₀.map (Arg.rename σ) ∧
      ret = ret₀.map fun p => (p.1, p.2.1, p.2.2.map σ) := by
  cases i <;> simp only [Mx.Instr.rename, Mx.Instr.call.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem Instr.rename_callInd {σ : VReg → VReg} {i : Mx.Instr} {g : VReg} {args : List Arg}
    {ret : Option (Bits × Bool × Option VReg)} (h : i.rename σ = .callInd g args ret) :
    ∃ g₀ args₀ ret₀, i = .callInd g₀ args₀ ret₀ ∧ g = σ g₀ ∧ args = args₀.map (Arg.rename σ) ∧
      ret = ret₀.map fun p => (p.1, p.2.1, p.2.2.map σ) := by
  cases i <;> simp only [Mx.Instr.rename, Mx.Instr.callInd.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem Term.rename_jmp {σ : VReg → VReg} {t : Mx.Term} {e : Edge} (h : t.rename σ = .jmp e) :
    ∃ e₀, t = .jmp e₀ ∧ e = e₀.rename σ := by
  cases t <;> simp only [Mx.Term.rename, Mx.Term.jmp.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h.symm⟩

theorem Term.rename_br {σ : VReg → VReg} {t : Mx.Term} {w : Bits} {c : Cond} {x : VReg} {y : Opnd} {e₁ e₂ : Edge}
    (h : t.rename σ = .br w c x y e₁ e₂) :
    ∃ x₀ y₀ e₁₀ e₂₀, t = .br w c x₀ y₀ e₁₀ e₂₀ ∧ x = σ x₀ ∧ y = y₀.rename σ ∧ e₁ = e₁₀.rename σ ∧
      e₂ = e₂₀.rename σ := by
  cases t <;> simp only [Mx.Term.rename, Mx.Term.br.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem Term.rename_ret {σ : VReg → VReg} {t : Mx.Term} {v : Option (Bits × VReg)} (h : t.rename σ = .ret v) :
    ∃ v₀, t = .ret v₀ ∧ v = v₀.map fun p => (p.1, σ p.2) := by
  cases t <;> simp only [Mx.Term.rename, Mx.Term.ret.injEq, reduceCtorEq] at h
  exact ⟨_, rfl, h.symm⟩

theorem Term.rename_trap {σ : VReg → VReg} {t : Mx.Term} (h : t.rename σ = .trap) : t = .trap := by
  cases t <;> simp only [Mx.Term.rename, reduceCtorEq] at h
  rfl

theorem Instr.copy_some {i : Mx.Instr} {d s : VReg} (h : i.copy = some (d, s)) : i = .mov .b64 d (.reg s) := by
  cases i with
  | mov w d' s' =>
    cases w <;> cases s' <;> simp [Mx.Instr.copy] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | _ => simp [Mx.Instr.copy] at h

/-! ### Liveness facts -/

theorem mem_liveBefore_uses {f : Func} {L : IR.Label → List VReg} {i : Mx.Instr} {is : List Mx.Instr} {t : Mx.Term}
    {v : VReg} (h : v ∈ i.uses) : v ∈ liveBefore f L (i :: is) t := by
  rw [liveBefore_cons]; exact mem_insAll.mpr (.inl h)

theorem mem_liveBefore_after {f : Func} {L : IR.Label → List VReg} {i : Mx.Instr} {is : List Mx.Instr} {t : Mx.Term}
    {v : VReg} (h : v ∈ liveBefore f L is t) (hd : v ∉ i.defs) : v ∈ liveBefore f L (i :: is) t := by
  rw [liveBefore_cons]; exact mem_insAll.mpr (.inr (List.mem_filter.mpr ⟨h, by simpa using hd⟩))

theorem mem_liveOut_uses {f : Func} {L : IR.Label → List VReg} {t : Mx.Term} {v : VReg} (h : v ∈ t.uses) :
    v ∈ liveBefore f L [] t := by
  rw [liveBefore_nil]; exact mem_liveOut.mpr (.inl h)

theorem paramsOf_eq {f : Func} {l : IR.Label} {b : Block} (h : f.block l = some b) : f.paramsOf l = b.params := by
  rw [Func.paramsOf_def, h]; rfl

theorem mem_liveOut_edge {f : Func} {L : IR.Label → List VReg} {t : Mx.Term} {e : Edge} (he : e ∈ t.edges)
    {v : VReg} (h : v ∈ L e.target) (hp : v ∉ f.paramsOf e.target) : v ∈ liveBefore f L [] t := by
  rw [liveBefore_nil]
  exact mem_liveOut.mpr (.inr (List.mem_flatMap.mpr ⟨e, he, List.mem_filter.mpr ⟨h, by simpa using hp⟩⟩))

theorem defs_inj {f : Func} {σ : VReg → VReg} (hR : Regalloc.Respects f (liveIn f) σ) {l : IR.Label} {b : Block}
    (hb : f.block l = some b) {pre post : List Mx.Instr} {i : Mx.Instr} (hbody : b.body = pre ++ i :: post) :
    ∀ d ∈ i.defs, ∀ v ∈ i.defs, v ≠ d → σ d ≠ σ v := by
  intro d hd v hv hne
  refine hR.defs l b hb pre i post hbody d hd v (.inr hv) hne ?_
  intro hc
  rw [Instr.copy_some hc] at hv
  simp [Mx.Instr.defs] at hv
  exact hne hv

/-- After an instruction, every register live after it agrees. -/
theorem after_exec {f : Func} {σ : VReg → VReg} (hR : Regalloc.Respects f (liveIn f) σ) {l : IR.Label} {b : Block}
    (hb : f.block l = some b) {pre post : List Mx.Instr} {i : Mx.Instr} (hbody : b.body = pre ++ i :: post)
    {ρ₀' ρ₀ ρ' ρ : Regs} (hold : ∀ v ∈ liveBefore f (liveIn f) (i :: post) b.term, ρ₀' (σ v) = ρ₀ v)
    (hup : Upd σ i.defs ρ₀' ρ₀ ρ' ρ) (hcopy : ∀ d s, i.copy = some (d, s) → ρ d = ρ₀ s) :
    ∀ v ∈ liveBefore f (liveIn f) post b.term, ρ' (σ v) = ρ v := by
  intro v hv
  by_cases hd : v ∈ i.defs
  · exact hup.defs v hd
  have h0 := hold v (mem_liveBefore_after hv hd)
  by_cases hc : ∃ d ∈ i.defs, σ d = σ v
  · obtain ⟨d, hdm, he⟩ := hc
    have hne : v ≠ d := fun h => hd (h ▸ hdm)
    have hcp : i.copy = some (d, v) :=
      Classical.byContradiction fun hn => hR.defs l b hb pre i post hbody d hdm v (.inl hv) hne hn he
    rw [← he, hup.defs d hdm, hcopy d v hcp, hup.keep v hd]
  · rw [hup.keep' (σ v) (fun d hdm he => hc ⟨d, hdm, he⟩), h0, hup.keep v hd]

/-- The copy fact of `exec`: a 64-bit register copy writes the source's value. -/
theorem exec_copy {P : List Mx.Unit} {FL : Bridge.FlatLayout} {R : Nat → Bool} {a : Act} {m m' : FMem}
    {i : Mx.Instr} {ρ : Regs} (h : exec P FL R a m i = .ok (ρ, m')) : ∀ d s, i.copy = some (d, s) → ρ d = a.regs s := by
  intro d s hc
  rw [Instr.copy_some hc] at h
  simp only [exec, readOp, res_ok_bind] at h
  cases h
  simp [Regs.setW, Regs.set, low, Bits.n]

/-- After an edge, every register live at the start of the target's body
agrees. -/
theorem edge_regs {f : Func} {σ : VReg → VReg} (hR : Regalloc.Respects f (liveIn f) σ) {l : IR.Label} {b : Block}
    (hb : f.block l = some b) {ρ' ρ : Regs} (vs : List (BitVec 64)) (hlen : b.params.length = vs.length)
    (hu : ∀ v ∈ liveIn f l, v ∉ b.params → ρ' (σ v) = ρ v) :
    ∀ v ∈ liveIn f l, assignParams ρ' (b.params.map σ).reverse vs.reverse (σ v) = assignParams ρ b.params.reverse vs.reverse v := by
  intro v hv
  rw [← List.map_reverse]
  refine assignParams_rename v _ _ (by simpa using hlen) ?_ (fun hn => hu v hv (by simpa using hn))
  intro p hp he
  exact Classical.byContradiction fun hne =>
    hR.params l b hb p (by simpa using hp) v (List.mem_append_right _ hv) (Ne.symm hne) he

theorem takeEdge_rename {σ : VReg → VReg} {a' a : Act} (hfn : a'.fn = a.fn.rename σ) (e : Edge)
    (hu : ∀ v ∈ e.args, a'.regs (σ v) = a.regs v) :
    takeEdge a' (e.rename σ) = (takeEdge a e).map fun p =>
      (assignParams a'.regs (p.2.params.map σ).reverse (e.args.map a.regs).reverse, p.2.rename σ) := by
  unfold takeEdge
  rw [hfn, Func.block_rename, Edge.rename_target]
  cases a.fn.block e.target with
  | none => rfl
  | some b =>
    have hm : (e.rename σ).args.map a'.regs = e.args.map a.regs := by
      simp only [Edge.rename, List.map_map]
      exact List.map_congr_left fun v hv => hu v hv
    simp only [Option.map_some, Option.bind_some, Block.rename, List.length_map, Edge.rename_args_length, hm]
    split <;> rfl

end VerifiedCC.Proof.Alloc
