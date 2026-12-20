/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimBr
import VerifiedCC.Target.AbiClassify

/-!
# Returns

* **The epilogue** (`ret_code`): the result into `rax`, the frame popped
  (`shrink`), `ret` through the return address at `B - 8`.
* **To the caller of the units** (`retInt`): the return address is the
  caller's continuation (`Rest.internal`), so the code lands just after
  the caller's `call` (`ContAt`), with the result in `rax`; the source
  chooses the result's upper bits as the code will zero-extend them and
  the dead frame's bytes as the machine's.
* **To the environment** (`retOut`): the return address is the call in's
  (`Rest.env`), where the open process returns (`Open.Step.retOut`, the
  only step at the call in's return address, `Open.InnerRet`). Its
  machine event `.retOut d` matches the source's `retOut` (`RetAt`): the
  result's low bits in `rax` (`retAt_of_rax`), or, for a `ret none` of a
  non-`void` function, the bits the source chooses (`retOutMissing`).

The source's memory is mapped on a running activation's frame where the
machine's is (`retMapped`: both map the whole stack).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Big steps through more steps -/

section Generic

variable {τ σ α ε : Type} {EM : α → List ε → Prop} {T : LTS τ α} {S : LTS σ ε} {M : τ → σ → Prop}

theorem Ev.mono {s : σ} : ∀ {n m : Nat} {t : τ}, n ≤ m → Ev EM T S M s n t → Ev EM T S M s m t
  | 0, _, _, _, h => h.elim
  | n + 1, m, t, hnm, ⟨h1, h2, h3⟩ => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨h1, h2, fun l t' hs => ?_⟩
    rcases h3 l t' hs with h | ⟨hl, h | h⟩
    · exact .inl h
    · exact .inr ⟨hl, .inl h⟩
    · exact .inr ⟨hl, .inr (Ev.mono (by omega) h)⟩

end Generic

/-- A run to states that are `Ev` (of a later source step) is `Ev`. -/
theorem ev_of_oreach' {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}
    {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop}
    {s₀ : σ} {Q : MachineState → Prop} {k : Nat} (hq : ∀ {l}, Quiet l → LblBy EM l [])
    (hQ : ∀ t, Q t → Ev EM (Open.lts I) S M s₀ k (.run t ctl h)) :
    ∀ {n : Nat} {t : MachineState}, OReach I ctl h Q n t → Ev EM (Open.lts I) S M s₀ (n + k) (.run t ctl h)
  | _, _, .done hq' => (hQ _ hq').mono (by omega)
  | _, t, .step (n := n) h₁ h₂ h₃ => by
    rw [show n + 1 + k = (n + k) + 1 by omega]
    refine ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ?_, fun l t' hs => ?_⟩
    · obtain ⟨l, t', ht'⟩ := h₃; exact ⟨l, t', ht'⟩
    · obtain ⟨hl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨hq hl, .inl trivial⟩
      · exact .inr ⟨hq hl, .inr (ev_of_oreach' hq hQ (h₂ l s' hs))⟩

/-! ## The epilogue's code -/

theorem allI_shrink : ∀ n, AllI (shrink n)
  | n => by
    rw [shrink]
    split
    · split
      · exact AllI.nil
      · exact AllI.one _
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_, rfl⟩
      · exact allI_shrink (n - shrinkMax) d hd
termination_by n => n
decreasing_by unfold shrinkMax at *; omega

theorem shrink_ne_nil {n : Nat} (h : 0 < n) : shrink n ≠ [] := by
  rw [shrink]; split
  · split
    · omega
    · simp
  · simp

theorem size_ge16 (f : Mx.Func) (al : Assignment) : 16 ≤ (Frame.ofFunc f al).size := by
  have := size_mod16 f al; have := size_ge8 f al; omega

/-! ## The obligations' hypotheses -/

/-- The source's memory is mapped on a running activation's frame
exactly where the machine's is (`retMapped`). -/
def RetMapped (E : ECtx) : Prop :=
  ∀ s ctl h a code term stk m, OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a code term stk m) →
    ∀ x, a.sp ≤ x → x < a.base → (m x).isSome = (byte s.data.dmem x).isSome

/-- **`RetMapped`**: the frame lies in the stack, which both memories map
(`StackMapped`, `MemShape`). -/
theorem retMapped (E : ECtx) : RetMapped E := by
  intro s ctl h a code term stk m hi hm x h1 h2
  obtain ⟨-, -, hMA, l, b, k, -, -, -, -, hpos⟩ := hm
  have hok : FrameOK E a := by
    rcases hpos with hp | hp | hp
    · exact hp.2.2.2.frameOK
    · exact hp.2.2.2.2.2.2.2.frameOK
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr⟩ := hp; exact hr.frameOK
  have hin := hok.frameIn
  have hlo : E.I.base.stackLo ≤ x := by have := hin.1; omega
  have htop : x < E.I.base.top := by have := hin.2.2.1; omega
  rw [hMA.mapped x hlo htop, hi.1.2.1 x hlo htop]

/-! ## `ret` -/

/-- An `Mx` width is a width of an INTEGER value (`retAt_of_rax`). -/
theorem bits_n_abi (w : Bits) : w.n = 8 ∨ w.n = 16 ∨ w.n = 32 ∨ w.n = 64 := by
  cases w <;> simp [Bits.n]

theorem bits_n_inj {w w' : Bits} (h : w.n = w'.n) : w = w' := by
  cases w <;> cases w' <;> first | rfl | (simp [Bits.n] at h)

/-- The caller's registers after a return: the result zero-extended
into its register. -/
def retRegs (ρ : Mx.Regs) (rax : BitVec 64) : Option (Bits × Mx.VReg) → Mx.Regs
  | some (w, r) => ρ.set r (Val.zext w rax)
  | none => ρ

/-- The caller's result, from the value `val fl'` of the caller's class
`fl'` (`Mx.Instr.retFlt`): when it is the callee's class `fl`, `val fl`
holds the returned register's bits (`hrax`); a result of the other class
gives the source any bits (`Mx.ResultIn`). -/
theorem resultIn_ret (ρ : Mx.Regs) (aregs : Mx.Regs) (fl : Bool) (v : Option (Bits × Mx.VReg))
    (val : Bool → BitVec 64) (hrax : ∀ w r, v = some (w, r) → val fl = aregs r) :
    ∀ ret : Option (Bits × Bool × Option Mx.VReg),
      Mx.ResultIn ρ (retRegs ρ (val (Mx.Instr.retFlt ret)) (Mx.Instr.retReg ret)) ret
        (v.map fun (w, r) => Mx.abiOf fl w (Mx.low w (aregs r)))
  | none => rfl
  | some (_, _, none) => rfl
  | some (w, fl', some r) => by
    refine ⟨Val.zext w (val fl'), rfl, fun xx hxx => ?_⟩
    cases v with
    | none => cases hxx
    | some p =>
      obtain ⟨w', r'⟩ := p
      have hr := hrax w' r' rfl
      cases fl <;> cases fl' <;>
        simp only [Mx.abiOf, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
          C.AbiVal.mk.injEq, C.AbiVal.sse.injEq, reduceCtorEq] at hxx <;>
      · obtain ⟨hn, hx⟩ := hxx
        have := bits_n_inj hn; subst this
        rw [low_zext, hr]; exact (eq_of_heq hx)

/-- A floating type's values are 32 or 64 bits. -/
theorem flt_width {t : Sty} (h : t.isFlt = true) : (Mx.width t).n = 32 ∨ (Mx.width t).n = 64 := by
  cases t with
  | flt k => cases k <;> simp [Mx.width, Bits.n]
  | _ => simp [Sty.isFlt] at h

/-- An SSE result's width, from `retWidthOk`. -/
theorem sse_ret_width {f : Mx.Func} {w : Bits} {r : Mx.VReg} (hf : f.rflt = true)
    (h : retWidthOk f (.ret (some (w, r))) = true) : w.n = 32 ∨ w.n = 64 := by
  cases ht : f.sig.ret with
  | none => simp [Mx.Func.rflt, ht] at hf
  | some t =>
    simp only [retWidthOk, ht, Option.map_some, beq_iff_eq, Option.some.injEq] at h
    have := flt_width (t := t) (by simpa [Mx.Func.rflt, ht] using hf)
    omega

/-- The low `w` bits of `%xmm0` (`xmmVal`) are those of `xlo`. -/
theorem xmmVal_xlo (d : MachineData) (w : Nat) (hw : w = 32 ∨ w = 64) :
    AbiClassify.xmmVal d 0 % 2 ^ w = ((xlo d .mm0).setWidth w).toNat :=
  xmmVal_xlo_at d rfl w (by omega)

/-- The byte map a return leaves: the machine's bytes on the dead frame. -/
def retMem (a : Mx.Act) (M : DataMem) (m : Mx.FMem) : Mx.FMem := fun x =>
  if a.sp ≤ x ∧ x < a.base then byte M x else m x

theorem frameMem_retMem {a : Mx.Act} {M : DataMem} {m : Mx.FMem}
    (hmap : ∀ x, a.sp ≤ x → x < a.base → (m x).isSome = (byte M x).isSome) :
    Bridge.Flat.FrameMem a.sp a.base m (retMem a M m) := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · simp only [retMem, hx, ↓reduceIte]; exact (hmap x hx.1 hx.2).symm
  · simp only [retMem, hx, ↓reduceIte]

theorem not_reserved_out {a : Mx.Act} {x : Nat} (hx : ¬ (a.sp ≤ x ∧ x < a.base)) : a.reserved x = false := by
  unfold Mx.Act.reserved
  by_cases h1 : a.sp ≤ x
  · have : ¬ x < a.base := fun h2 => hx ⟨h1, h2⟩
    simp [this]
  · simp [h1]

theorem memAgree_retMem {E : ECtx} {h h' : Open.Heap} {a : Mx.Act} {R : Nat → Bool} {M : DataMem} {m : Mx.FMem}
    (hMA : MemAgree E h (fun x => a.reserved x || R x) M m)
    (hmap : ∀ x, a.sp ≤ x → x < a.base → (m x).isSome = (byte M x).isSome) :
    MemAgree E h' R M (retMem a M m) := by
  refine ⟨fun x hx => ?_, fun x h1 h2 => ?_⟩
  · unfold retMem
    split
    · rfl
    · next hx' => exact hMA x (by simp [not_reserved_out hx', hx])
  · show (if a.sp ≤ x ∧ x < a.base then byte M x else m x).isSome
    split
    · next hx => rw [← hmap x hx.1 hx.2]; exact hMA.mapped x h1 h2
    · exact hMA.mapped x h1 h2

theorem memAgree_retMem' {E : ECtx} {h h' : Open.Heap} {a : Mx.Act} {R R' : Nat → Bool} {M : DataMem} {m : Mx.FMem}
    (hMA : MemAgree E h R M m) (hR : ∀ x, ¬ (a.sp ≤ x ∧ x < a.base) → R' x = false → R x = false)
    (hmap : ∀ x, a.sp ≤ x → x < a.base → (m x).isSome = (byte M x).isSome) :
    MemAgree E h' R' M (retMem a M m) := by
  refine ⟨fun x hx => ?_, fun x h1 h2 => ?_⟩
  · unfold retMem
    split
    · rfl
    · next hx' => exact hMA x (hR x hx' hx)
  · show (if a.sp ≤ x ∧ x < a.base then byte M x else m x).isSome
    split
    · next hx => rw [← hmap x hx.1 hx.2]; exact hMA.mapped x h1 h2
    · exact hMA.mapped x h1 h2

/-- **A return to the environment leaves the wait relation**: outside the
returning frame, the bytes the running activation's accesses may not
touch that the environment's may are bytes of a pending call's argument
window outside the source's live allocations, the environment's share
of the stack, where only the mapping need agree. -/
theorem waitAgree_retMem {E : ECtx} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {M : DataMem} {m : Mx.FMem}
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) M m)
    (hmap : ∀ x, a.sp ≤ x → x < a.base → (m x).isSome = (byte M x).isSome)
    (hT : ∀ x, Mx.stkReserved stk x = true → E.I.base.stackLo ≤ x ∧ x < E.I.base.top)
    (hM : ∀ x, E.I.base.stackLo ≤ x → x < E.I.base.top → (byte M x).isSome) :
    WaitAgree E (Mx.envReserved E.FL stk) (E.O.free stk a.outSP a.heap) M (retMem a M m) := by
  refine ⟨fun x hx => ?_, (memAgree_retMem' (h' := h) hMA (fun _ _ h => h) hmap).mapped⟩
  by_cases hfr : a.sp ≤ x ∧ x < a.base
  · simp only [retMem, hfr, and_self, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ => trivial⟩
  · simp only [retMem, hfr, ↓reduceIte]
    cases hA : Mx.accReserved E.FL a stk x
    · exact ⟨fun _ => by rw [hMA x hA], fun _ => hMA x hA⟩
    · have hres := not_reserved_out hfr
      simp only [Mx.accReserved, hres, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff] at hA
      simp only [Mx.envReserved, hA.1, Bool.true_and, Bool.not_eq_false'] at hx
      have hF : E.O.free stk a.outSP a.heap x := by
        simp only [ECtx.O, Mx.EnvStack.windows_free, Bridge.Flat.EnvFree]
        refine ⟨.inr hx, ?_⟩
        rcases hA.2 with h1 | h1
        · exact h1
        · rw [hx] at h1; cases h1
      have hb := hT x hA.1
      exact ⟨fun _ => by rw [hM x hb.1 hb.2]; exact (hMA.mapped x hb.1 hb.2).symm, fun h => absurd hF h⟩

/-- The activation's frame lies in the stack its chain holds. -/
theorem Rest.base_le {E : ECtx} {M : DataMem} :
    ∀ {stk : List Mx.Frame} {a : Mx.Act} {ρ : Reg64 → BitVec 64} {ctl : List Open.Ctl},
      Rest E M a ρ stk ctl → a.base ≤ chainTop a.base stk
  | [], _, _, _, _ => Nat.le_refl _
  | .pending .. :: _, _, _, _, _ => Nat.le_refl _
  | .internal c .. :: stk, a, _, _, h => by
    cases h with
    | @internal _ _ c _ _ _ _ _ _ _ _ hok hra hcs hra' hb hh hr =>
      have := Rest.base_le hr
      have hca : a.base ≤ c.sp := hb ▸ frameBase_le c.sp
      have : c.sp ≤ c.base := Nat.sub_le _ _
      show a.base ≤ chainTop c.base stk
      omega
    | env _ _ hni => exact absurd rfl (hni _ _ _ _ _)

/-- **`ret` at the terminator's body position.** -/
theorem simAt_ret_body {E : ECtx} (hP : Placed E) (hlo : E.FL.stackLo = E.I.base.stackLo)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {v : Option (Bits × Mx.VReg)}
    {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hi : OInv E.I (.run s ctl h)) (hb : a.fn.block l = some b) (hterm : b.term = .ret v)
    (hbody : BodyAt E s a l b.body.length stk ctl) :
    SimAt E (.run s ctl h) (.run a [] (.ret v) stk m) := by
  have hmatch : Match E (.run s ctl h) (.run a [] (.ret v) stk m) :=
    ⟨hhp, hdf, hMA, l, b, b.body.length, hb, by simp, hterm.symm, Nat.le_refl _, .inl hbody⟩
  have hmap := retMapped E _ _ _ _ _ _ _ _ hi hmatch
  obtain ⟨hpc0, hsp, hhomes, hrest⟩ := hbody
  have hok := hrest.frameOK
  have hin := hok.frameIn
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hrw : retWidthOk a.fn (.ret v) = true := by
    rw [← hterm]; exact hP.retsOk _ _ _ hu hfm _ (block_mem hb)
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  have hbm := block_mem hb
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hrest.frameOK)
  have hsz : a.frame.size = (Frame.ofFunc a.fn (E.al a.fn)).size := by rw [hfr]; rfl
  have h16 := size_ge16 a.fn (E.al a.fn)
  -- the return address
  obtain ⟨ra, hra⟩ : ∃ ra, load64 s.data.dmem (a.base - 8) = some ra := by
    cases hrest with
    | internal _ hra => exact ⟨_, hra⟩
    | env _ hra => exact ⟨_, hra⟩
  rw [load64_cat8] at hra
  obtain ⟨bs, hbs, hbsra⟩ := Option.map_eq_some_iff.mp hra
  -- the code
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv b.body.length
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcfr : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  have hcfr' : c.fr = Frame.ofFunc a.fn (E.al a.fn) := by rw [← hcdef]; rfl
  have hcrf : c.rflt = a.fn.rflt := by rw [← hcdef]; rfl
  rw [List.drop_length, List.flatMap_nil, List.nil_append, hterm, term_ret] at hpl hrun
  rw [sized_append, sized_append] at hpl hrun
  have hplj := hpl.append.1
  have hrunj := hrun.append.1
  generalize hXdef : (retLd c.toFCtx c.rflt v ++
      (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8))) = X at hplj hrunj
  generalize hj : E.pl.body a.unit (fidx E a) l b.body.length = j at hplj hrunj
  have hpc : s.pc = E.I.base.exe.addrOf j := by rw [hpc0, ← hj]; rfl
  have hXI : AllI X := by
    rw [← hXdef]
    refine AllI.append ?_ (AllI.append ?_ (allI_shrink _))
    · cases v with
      | none => exact AllI.nil
      | some p => exact (allI_ldV _ _ _).append (AllI.ite _ _)
    · intro d hd
      obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp hd
      exact allI_ldRsp _ _ d hq
  have hS : Spans E.I.base (E.I.base.exe.addrOf j) (sized X) :=
    spans_of_allI hP.good hXI hplj.append.1 hrunj.append.1
  obtain ⟨c0, rest, hX⟩ : ∃ c0 rest, sized X = c0 :: rest := by
    cases hx : sized X with
    | nil =>
      rw [← hXdef] at hx
      simp only [sized, List.map_eq_nil_iff, List.append_eq_nil_iff] at hx
      exact absurd hx.2.2 (shrink_ne_nil (by rw [hcfr']; omega))
    | cons c0 rest => exact ⟨c0, rest, rfl⟩
  have hi0 : ∃ i0, c0.directive = .instr i0 := by
    have : c0 ∈ sized X := by rw [hX]; exact List.mem_cons_self ..
    simp only [sized, List.mem_map] at this
    obtain ⟨d, hd, rfl⟩ := this
    exact hXI d hd
  obtain ⟨i0, hi0⟩ := hi0
  have hretc : (sized [i64 (w := .W64) .ret]) = [⟨i64 (w := .W64) .ret, dirSize (i64 (w := .W64) .ret)⟩] := rfl
  rw [hretc] at hplj hrunj
  obtain ⟨hkj, hcj⟩ := jump_at (i := _) hP.good rfl hplj hrunj
  rw [hX] at hplj hrunj hS hkj hcj
  have hlenX : j + (c0 :: rest).length = j + 1 + rest.length := by simp; omega
  rw [hlenX] at hkj hcj
  have hjex : E.I.base.canExec ⟨E.I.base.exe.addrOf (j + 1 + rest.length),
      E.I.base.exe.addrOf (j + 1 + rest.length) + .ofNat (dirSize (i64 (w := .W64) .ret))⟩ := by
    have := hkj.at_.exec
    rwa [← addrOf_succ_eq hcj] at this
  -- the result's value
  let x : BitVec 64 := match v with | some (_, r) => a.regs r | none => 0
  have hxv : ∀ w r, v = some (w, r) → x = a.regs r := by intro w r hv; subst hv; rfl
  have hvv : ∀ w r, v = some (w, r) → r ∈ a.fn.vregs := by
    intro w r hv; exact vreg_of_term hbm (by rw [hterm, hv]; simp [Mx.Term.vregs])
  have hbase8 : 8 ≤ a.base := by have := hin.2.1; omega
  have hspb : a.sp + a.frame.size = a.base := by unfold Mx.Act.sp; have := hin.2.1; omega
  let J : MachineState → Prop := fun t => ∃ d, d.dmem = s.data.dmem ∧ d.df = s.data.df ∧
    (∀ r ∈ allocatable, d.regs.get64 r = callerView E a s.data.regs.get64 s.data.dmem r) ∧
    d.regs.get64 .rsp = s.data.regs.get64 .rsp + BitVec.ofNat 64 c.fr.size ∧
    (v.isSome → d.regs.get64 .rax = x) ∧ (v.isSome → a.fn.rflt → xlo d .mm0 = x) ∧
    t = ⟨d, Int64.ofBitVec (ofBytes bs)⟩
  have hw : SeqWp E.I.base (fun _ => False)
      (JumpWp E.I.base (fun _ => False) (E.I.base.exe.addrOf (j + 1 + rest.length))
        ⟨i64 (w := .W64) .ret, dirSize (i64 (w := .W64) .ret)⟩ J)
      (E.I.base.exe.addrOf j) (c0 :: rest) s.data := by
    rw [← hX, ← hXdef]
    rw [← hX, ← hXdef] at hS
    refine seq_ret (callerView E a s.data.regs.get64 s.data.dmem) hS hjex (x := x) (fun w r hv => ?_)
      (fun q hq => ?_) (fun q hq => ?_)
      (by rw [hcfr']; omega) ?_ ?_ fun d h1 h2 h3 h4 h5 h6 h7 =>
        ⟨d, h1, h2, fun r hr => ?_, h5, h6, fun hv hf => h7 hv (by rw [hcrf]; exact hf), rfl⟩
    · rw [hxv w r hv, hcfr]; exact homeVal_of_body ⟨hpc0, hsp, hhomes, hrest⟩ (hvv w r hv)
    · have := allocatable_not_scratch (saves_allocatable (f := a.fn) (al := E.al a.fn) (by rw [← hcfr']; exact hq))
      exact ⟨fun e' => this (by rw [e']; simp [scratch]), fun e' => this (by rw [e']; simp [scratch])⟩
    · obtain ⟨r, o⟩ := q
      have hq' : (r, o) ∈ (fctx E a).fr.saves := by rw [← hcfr, show c.toFCtx.fr = c.fr from rfl]; exact hq
      rw [callerView_saved hq']
      have hb := save_at hq'
      have hb8 := save_below_ret hq'
      have L := ofFunc_layout a.fn (E.al a.fn)
      have := L.edgeEnd; rw [L.edgeBase] at this
      have haddr : (s.data.regs.get64 .rsp).toNat + c.fr.rspOff o = a.base - o := by
        rw [hsp, hcfr']; unfold Frame.rspOff; rw [← hsz]; unfold Mx.Act.sp; have := hin.2.1; omega
      rw [haddr]
      have hlo : E.I.base.stackLo ≤ a.base - o := by
        have := hin.1; have := hin.2.1; unfold Mx.Act.sp at *; omega
      have hhi : a.base - o + 8 ≤ E.I.base.top := by have := hin.2.2.1; omega
      have hsome : (load64 s.data.dmem (a.base - o)).isSome := by
        rw [load64_cat8]
        simp only [Option.isSome_map]
        exact readBytes_isSome fun i hi' => hi.1.2.1 _ (by omega) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      rw [hy]; rfl
    · rw [hsp, hcfr', ← hsz, hspb]; exact Nat.le_trans hin.2.2.1 hin.2.2.2
    · rw [hsp, hcfr', ← hsz]
      rw [show a.sp + (a.frame.size - 8) = a.base - 8 by omega]; exact hbs
    · have hcf : c.fr = (fctx E a).fr := by rw [hcfr']; rfl
      cases hlk : (fctx E a).fr.saves.lookup r with
      | some o =>
        have hm := saves_lookup_mem hlk
        exact h4 (r, o) (by rw [hcf]; exact hm)
      | none =>
        unfold callerView; rw [hlk]
        refine h3 r ?_
        have := allocatable_not_scratch hr
        simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        refine ⟨fun e' => this (by rw [e']; simp [scratch]), fun e' => this (by rw [e']; simp [scratch]),
          fun q hq e' => ?_⟩
        subst e'
        have := saves_lookup_isSome (y := q.2) (show (q.1, q.2) ∈ (fctx E a).fr.saves by rw [← hcf]; exact hq)
        rw [hlk] at this; cases this
  have hrsp' : ∀ d : MachineData, d.regs.get64 .rsp = s.data.regs.get64 .rsp + BitVec.ofNat 64 c.fr.size →
      a.base < 2 ^ 64 → (d.regs.get64 .rsp).toNat = a.base := by
    intro d hd hlt
    rw [hd, BitVec.toNat_add, hsp, BitVec.toNat_ofNat, hcfr', ← hsz, Nat.add_mod_mod, hspb, Nat.mod_eq_of_lt hlt]
  have hraEq : ∀ ra', load64 s.data.dmem (a.base - 8) = some ra' → ra' = ofBytes bs := by
    intro ra' h'
    rw [load64_cat8, hbs] at h'; exact (Option.some.inj h').symm
  have hrax : ∀ d : MachineData, (v.isSome → d.regs.get64 .rax = x) → ∀ w r, v = some (w, r) →
      d.regs.get64 .rax = a.regs r := by
    intro d hd w r hv; rw [hd (by rw [hv]; rfl), hxv w r hv]
  have hrv : ∀ d : MachineData, (v.isSome → d.regs.get64 .rax = x) → (v.isSome → a.fn.rflt → xlo d .mm0 = x) →
      ∀ w r, v = some (w, r) → retVal a.fn.rflt d = a.regs r := by
    intro d hd hz w r hv
    unfold retVal
    split
    · next hf => rw [hz (by rw [hv]; rfl) hf, hxv w r hv]
    · exact hrax d hd w r hv
  cases hrest with
  | @internal _ _ c' ret is t stk' _ l' k' ra' hok' hra' hcs hra'' hbase hh hr =>
    have hcok := hr.frameOK
    have hcin := hcok.frameIn
    have hc16 : c'.base % 16 = 0 := hcok.2.2.1
    have hcsz : c'.frame.size % 16 = 0 := by rw [hcok.2.1, frameOf_size]; exact size_mod16 _ _
    have hc8 := hcok.size8
    have hcsp : Bridge.Flat.frameBase c'.sp = c'.sp := by
      unfold Bridge.Flat.frameBase Mx.Act.sp; have := hcin.2.1; omega
    have hlt : a.base < 2 ^ 64 := by
      rw [hbase, hcsp]; unfold Mx.Act.sp; have := hcin.2.1; have := hcin.2.2.1; have := hcin.2.2.2; omega
    refine Or.inr (ev_of_seqJump (fun h => ECtx.quiet h) hP.good c0 hi0 rest _ rfl j s hplj hrunj hpc hw ?_)
    rintro t' ⟨d, hd1, hd2, hd3, hd4, hd5, hd6, rfl⟩
    obtain ⟨bb, hbb, his, htt, hcall⟩ := hcs
    have hk' : k' < bb.body.length := by
      rcases hcall with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;>
      · rcases Nat.lt_or_ge k' bb.body.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at h'; cases h'
    refine ⟨.run { c' with
          regs := retRegs c'.regs (retVal (Mx.Instr.retFlt ret) d) (Mx.Instr.retReg ret)
          heap := a.heap } is t stk' (retMem a s.data.dmem m),
      plus_one (L := E.src) (Mx.Step.retInt (frameMem_retMem fun y h1 h2 => hmap y h1 h2)
        (resultIn_ret c'.regs a.regs a.fn.rflt v (fun b => retVal b d) (hrv d hd5 hd6) ret)), ?_⟩
    refine ⟨⟨hhp.sub, hhp.clear, (Rest.base_le hr : c'.base ≤ chainTop c'.base stk'), by rw [hlo]; exact hcin.1⟩, hd2.trans hdf, ?_, l', bb, k' + 1,
      hbb, his, htt, hk', .inr (.inr ?_)⟩
    · rw [hd1]
      refine memAgree_retMem' hMA (fun x hx h' => ?_) hmap
      have := not_reserved_out hx
      simp only [Mx.accReserved, Mx.stkReserved, Mx.pendSps, this, Bool.false_or] at h' ⊢
      exact h'
    refine ⟨k', ret, is, t, rfl, ⟨bb, hbb, his, htt, hcall⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show (Int64.ofBitVec (ofBytes bs)).toBitVec = _
      rw [Int64.toBitVec_ofBitVec, ← hraEq ra' hra', hra'']; rfl
    · show (d.regs.get64 .rsp).toNat = c'.sp
      rw [hrsp' d hd4 hlt, hbase, hcsp]
    · intro w r hret; rw [hret]; simp [retRegs, Mx.Regs.set]
    · intro v' hv' hne
      refine homeIn_congr (ρ := callerView E a s.data.regs.get64 s.data.dmem) (M := s.data.dmem)
        (fun S hS => hd3 S ((hP.valid.of hcok).regs v' hv' S hS)) (fun _ _ _ _ => by rw [hd1]) ?_
      have hrv : retRegs c'.regs (retVal (Mx.Instr.retFlt ret) d) (Mx.Instr.retReg ret) v' = c'.regs v' := by
        cases hq : Mx.Instr.retReg ret with
        | none => rfl
        | some p => obtain ⟨w, r⟩ := p; simp [retRegs, Mx.Regs.set, (hne (w, r) (by rw [hq]; rfl)).symm]
      show HomeIn (fctx E c') _ _ c'.sp v' (retRegs c'.regs (retVal (Mx.Instr.retFlt ret) d) (Mx.Instr.retReg ret) v')
      rw [hrv]; exact hh v' hv'
    · apply Rest.withRegsHeap
      exact hr.congr hP.valid (fun y _ => by rw [hd1])
        (callerView_congr (fun y _ => by rw [hd1]) fun r hr' _ => hd3 r hr')
  | @env _ _ stk0 ctl' sv ra' hok' hra' hni hsv hsp' hout hfr hbo hp =>
    have hra0 := hraEq ra' hra'
    have hlt : a.base < 2 ^ 64 := by rw [← hsp']; exact sv.rsp.toNat_lt_size
    refine Or.inr ⟨_, ev_of_oreach' (k := 1) (Q := J) (fun h => ECtx.quiet h) ?_
      (oreach_of_seqJump hP.good (c0 :: rest) _ rfl j s hplj hrunj hpc (by rw [hlenX]; exact hw))⟩
    rintro t' ⟨d, hd1, hd2, hd3, hd4, hd5, hd6, rfl⟩
    have hdrsp : (d.regs.get64 .rsp).toNat = a.base := hrsp' d hd4 hlt
    have hkeep : ∀ r ∈ allocatable, d.regs.get64 r = savedView sv r := by
      intro r hr'
      rw [hd3 r hr']
      exact hsv r hr'
    have hHolds : sv.Holds d.regs := by
      refine ⟨UInt64.toBitVec_inj.mp (hkeep .rbx (by simp [allocatable])),
        UInt64.toBitVec_inj.mp (hkeep .rbp (by simp [allocatable])),
        UInt64.toBitVec_inj.mp (hkeep .r12 (by simp [allocatable])),
        UInt64.toBitVec_inj.mp (hkeep .r13 (by simp [allocatable])),
        UInt64.toBitVec_inj.mp (hkeep .r14 (by simp [allocatable])),
        UInt64.toBitVec_inj.mp (hkeep .r15 (by simp [allocatable])),
        UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ?_)⟩
      show (d.regs.get64 .rsp).toNat = _
      rw [hdrsp, ← hsp']; rfl
    have hpcra : (Int64.ofBitVec (ofBytes bs)).toBitVec = ra' := by rw [Int64.toBitVec_ofBitVec, hra0]
    have hdfd : d.df = false := hd2.trans hdf
    have hwa : WaitAgree E (Mx.envReserved E.FL stk) (E.O.free stk a.outSP a.heap) d.dmem
        (retMem a s.data.dmem m) := by
      rw [hd1]
      exact waitAgree_retMem hMA hmap (fun x hx => by have := Pend.reserved_above hp x hx; omega)
        (fun x h1 h2 => hi.1.2.1 x h1 h2)
    have hsn := hwa.snapAt
    -- the source's return, whose value `rax` holds (`RetAt`)
    obtain ⟨v', hsrc, hret⟩ : ∃ v', Plus E.src (.run a [] (.ret v) stk m) [.retOut v' (byte d.dmem)]
        (.wait stk (retMem a s.data.dmem m) a.outSP a.heap) ∧ Abi.RetAt v' d := by
      cases hv : v with
      | some p =>
        obtain ⟨w', r'⟩ := p
        refine ⟨_, plus_one (L := E.src) (l := some _)
          (Mx.Step.retOut hni (fun h => by cases h) (frameMem_retMem fun y h1 h2 => hmap y h1 h2) hsn), ?_⟩
        cases hf : a.fn.rflt
        · refine AbiClassify.retAt_of_rax (bits_n_abi w') ?_
          show d.regs.rax.toBitVec.toNat % 2 ^ w'.n = (Mx.low w' (a.regs r')).toNat
          rw [show d.regs.rax.toBitVec = d.regs.get64 .rax from rfl, hrax d hd5 w' r' hv]
          simp [Mx.low, BitVec.toNat_setWidth]
        · refine AbiClassify.retAt_of_xmm0 (sse_ret_width hf (by rw [← hv]; exact hrw)) ?_
          rw [← hxv w' r' hv, ← hd6 (by rw [hv]; rfl) hf]
          exact xmmVal_xlo d w'.n (sse_ret_width hf (by rw [← hv]; exact hrw))
      | none =>
        cases hsig : a.fn.sig.ret with
        | none =>
          exact ⟨none, plus_one (L := E.src) (l := some (.retOut none _))
            (Mx.Step.retOut (v := none) hni (fun _ => hsig) (frameMem_retMem fun y h1 h2 => hmap y h1 h2) hsn),
            trivial⟩
        | some t0 =>
          cases ht0 : t0.isFlt
          · have hst := Mx.Step.retOutMissing (P := E.P) (FL := E.FL)
              (y := d.regs.rax.toBitVec.setWidth (Mx.width t0).n) hni hsig
              (frameMem_retMem fun y h1 h2 => hmap y h1 h2) hsn
            simp only [Mx.abiOf, ht0, Bool.false_eq_true, ↓reduceIte] at hst
            refine ⟨some (.mk (Mx.width t0).n (d.regs.rax.toBitVec.setWidth _)), plus_one (L := E.src) (l := some _)
              hst, ?_⟩
            refine AbiClassify.retAt_of_rax (bits_n_abi _) ?_
            simp [BitVec.toNat_setWidth]
          · have hw := flt_width ht0
            have hst := Mx.Step.retOutMissing (P := E.P) (FL := E.FL)
              (y := (xlo d .mm0).setWidth (Mx.width t0).n) hni hsig
              (frameMem_retMem fun y h1 h2 => hmap y h1 h2) hsn
            simp only [Mx.abiOf, ht0, ↓reduceIte] at hst
            refine ⟨some (.sse (Mx.width t0).n ((xlo d .mm0).setWidth _)), plus_one (L := E.src) (l := some _)
              hst, ?_⟩
            exact AbiClassify.retAt_of_xmm0 hw (xmmVal_xlo d _ hw)
    have hwm : Match E (.wait ⟨d, Int64.ofBitVec (ofBytes bs)⟩ ctl' h)
        (.wait stk (retMem a s.data.dmem m) a.outSP a.heap) :=
      ⟨by rw [hd1]; exact hp, hwa, hout, hhp.sub⟩
    refine ⟨fun hf => by simp [ECtx.tgt, Open.lts] at hf, fun _ => .inl ⟨_, _, Open.Step.retOut hpcra hHolds hdfd⟩,
      fun l t'' hst => ?_⟩
    have hin : Open.InnerRet (.env sv ra' :: ctl') (Int64.ofBitVec (ofBytes bs)) := ⟨sv, ra', ctl', rfl, hpcra⟩
    cases hst with
    | exec _ hn => exact absurd hin hn
    | guard _ hn => exact absurd hin hn
    | trap _ hn => exact absurd hin hn
    | hwFault _ hn => exact absurd hin hn
    | unimpl _ hn => exact absurd hin hn
    | callOut _ hn => exact absurd hin hn
    | retOut => exact .inl ⟨[.retOut v' (byte d.dmem)], _, Abi.EvMatch.one ⟨hret, rfl⟩, hsrc, hwm⟩


/-- **The `ret` field of `EmitSim`**, with the positions after a call in
or a call (`EntryContSim`) as for `jmp`. -/
theorem emitSim_ret {E : ECtx} (hP : Placed E) (hlo : E.FL.stackLo = E.I.base.stackLo)
    (hEC : ∀ v, EntryContSim E (.ret v)) :
    ∀ s ctl h a v stk m,
      OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a [] (.ret v) stk m) →
      SimAtI E (.run s ctl h) (.run a [] (.ret v) stk m) := by
  intro s ctl h a v stk m hi hm
  obtain ⟨hhp, hdf, hMA, l, b, k, hb, hcode, hterm, hk, hpos⟩ := hm
  rcases hpos with hbody | hec
  · have hkl := drop_eq_nil_len hcode.symm hk
    subst hkl
    exact (simAt_ret_body hP hlo hhp hdf hMA hi hb hterm.symm hbody).toI
  · exact hEC v s ctl h a stk m l b k hb hterm.symm hcode.symm hk hhp hdf hMA hi hec

end VerifiedCC.Proof.Emit
