/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Env

/-!
# The entry block

The flat semantics enters a function with its temporaries zero, but a
temp entry parameter (`Cfg.Func.resParam`) holding the first argument
(`FTemps.start`), and the other arguments stored into their parameter
slots (`Cfg.bindParams`); the `Mx` callee's registers hold anything but
the arguments (`Mx.ArgsIn`). The selected entry block zeroes the
registers of the other temporaries live at the entry (`zeroTemps_ok`),
moves the first argument into the temp entry parameter's (`resMov`), and
stores the other arguments (`paramStores_ok`): to the same memory as
`bindParams`, since the parameter slots lie in the new frame, outside
every reserved and read-only byte.

The arguments' widths: `ofAbiList_fit`, `argsFit_of_types`,
`argsIn_exists`.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (touches writeBytes)
open Rules (bytesOf_low width_bytes)

variable {opt : List Rules.Rule} {cb : Bool}

/-- The classes of parameters of types `ts` (`true`: SSE). -/
def pflts (ts : List Sty) : List Bool := ts.map Sty.isFlt

theorem selFunc_params (f : Cfg.Func) : (selFunc opt cb f).params = pparams f.paramTys 0 := rfl

theorem selFunc_pflt (f : Cfg.Func) (h : f.paramTys = f.sig.params) :
    (selFunc opt cb f).pflt = pflts f.paramTys := by
  simp [Mx.Func.pflt, selFunc, pflts, ← h]

/-- The slot parameters' arguments have the slot parameters' types. -/
theorem slotArgs_tys {f : Cfg.Func} {vs : List FVal} (h : vs.map (·.1) = f.paramTys) :
    (f.slotArgs vs).map (·.1) = f.params.map (·.2) := by
  rw [Cfg.Func.slotArgs, ← slotArgs_map, h, Cfg.Func.paramTys]
  cases f.resParam <;> simp [slotArgs]

theorem pparams_cons (t : Sty) (ts : List Sty) (k : Nat) :
    pparams (t :: ts) k = (Mx.width t, paramReg k) :: pparams ts (k + 1) := rfl

theorem argsIn_head {t : Sty} {r : VReg} {ρ : Regs} {x : BitVec t.width} :
    (∃ h : t.width = (Mx.width t).n, low (Mx.width t) (ρ r) = h ▸ x) ↔ low (Mx.width t) (ρ r) = toW x := by
  cases t with
  | flt f => cases f <;> exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
  | _ => exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

theorem ofAbi_eq {t : Sty} {a : C.AbiVal} {v : BitVec t.width} (h : Cfg.ofAbi t a = some v) :
    a = Cfg.FVal.abi ⟨t, v⟩ := by
  cases t <;> cases a <;> simp only [Cfg.ofAbi, reduceCtorEq] at h <;>
  · split at h
    · rename_i hw; subst hw; simp only [Option.some.injEq] at h; subst h; rfl
    · cases h

/-- A flat value's ABI value (`Cfg.FVal.abi`) has its type's `Mx` width
and class, of either class. -/
theorem argsFit_cons (t : Sty) (v : BitVec t.width) (r : VReg) (ps : List (Bits × VReg)) (fl : List Bool)
    (vs : List C.AbiVal) :
    argsFit ((Mx.width t, r) :: ps) (t.isFlt :: fl) (Cfg.FVal.abi ⟨t, v⟩ :: vs) = argsFit ps fl vs := by
  cases t with
  | flt f => cases f <;> rfl
  | ptr => rfl
  | int w sg => simp [Cfg.FVal.abi, argsFit, Sty.isFlt, Mx.width]

/-- An ABI value that fits a parameter of type `t`'s width and class is
a flat value of type `t`. -/
theorem ofAbi_of_fit (t : Sty) (r : VReg) (ps : List (Bits × VReg)) (fl : List Bool) (a : C.AbiVal)
    (vs : List C.AbiVal) (h : argsFit ((Mx.width t, r) :: ps) (t.isFlt :: fl) (a :: vs) = true) :
    (∃ x, Cfg.ofAbi t a = some x) ∧ argsFit ps fl vs = true := by
  cases t with
  | flt f =>
    cases f <;> cases a <;> simp [argsFit, Sty.isFlt, Mx.width] at h <;>
      · obtain ⟨rfl, h⟩ := h; exact ⟨⟨_, by simp [Cfg.ofAbi] <;> first | exact ⟨rfl, rfl⟩ | rfl⟩, h⟩
  | int w sg =>
    cases a <;> simp [argsFit, Sty.isFlt, Mx.width] at h
    obtain ⟨rfl, h⟩ := h; exact ⟨⟨_, by simp [Cfg.ofAbi] <;> first | exact ⟨rfl, rfl⟩ | rfl⟩, h⟩
  | ptr =>
    cases a <;> simp [argsFit, Sty.isFlt, Mx.width] at h
    obtain ⟨rfl, h⟩ := h; exact ⟨⟨_, by simp [Cfg.ofAbi] <;> first | exact ⟨rfl, rfl⟩ | rfl⟩, h⟩

/-- Registers hold a flat value's ABI value when they hold the value at
its type's `Mx` width, of either class. -/
theorem argsIn_cons (t : Sty) (v : BitVec t.width) (r : VReg) (ps : List (Bits × VReg)) (vs : List C.AbiVal)
    (ρ : Regs) :
    ArgsIn ((Mx.width t, r) :: ps) (Cfg.FVal.abi ⟨t, v⟩ :: vs) ρ ↔ low (Mx.width t) (ρ r) = toW v ∧ ArgsIn ps vs ρ := by
  cases t with
  | flt f => cases f <;> exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨rfl, h1, h2⟩⟩
  | _ => exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨rfl, h1, h2⟩⟩

/-- The shape of a value of type `t` at its `Mx` width and class. -/
theorem shapeOf_width (t : Sty) : shapeOf t.isFlt (Mx.width t) = Cfg.shapeOf t := by
  cases t with
  | flt f => cases f <;> rfl
  | _ => rfl

theorem ofAbiList_fit : ∀ (ps : List Sty) (k : Nat) {args : List C.AbiVal} {vs : List FVal},
    Cfg.ofAbiList ps args = some vs →
      argsFit (pparams ps k) (pflts ps) args = true ∧ args = vs.map Cfg.FVal.abi ∧ vs.map (·.1) = ps
  | [], _, [], vs, h => by simp only [Cfg.ofAbiList, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  | [], _, _ :: _, _, h => by simp [Cfg.ofAbiList] at h
  | _ :: _, _, [], _, h => by simp [Cfg.ofAbiList] at h
  | t :: ps, k, a :: args, vs, h => by
      simp only [Cfg.ofAbiList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, vs', hvs, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := ofAbiList_fit ps (k + 1) hvs
      have ha := ofAbi_eq hv
      subst ha
      exact ⟨(argsFit_cons t v (paramReg k) (pparams ps (k + 1)) (pflts ps) _).trans h1, by simp [h2],
        by simp [h3]⟩

theorem argsFit_of_types : ∀ (ps : List Sty) (k : Nat) {vs : List FVal},
    vs.map (·.1) = ps → argsFit (pparams ps k) (pflts ps) (vs.map Cfg.FVal.abi) = true
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | t :: ps, k, ⟨t', v⟩ :: vs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact (argsFit_cons t' v (paramReg k) (pparams ps (k + 1)) (pflts ps) _).trans
        (argsFit_of_types ps (k + 1) h)

/-- The shapes of the selected parameters are the flat ones'. -/
theorem pparams_shapes : ∀ (ps : List Sty) (k : Nat),
    List.zipWith (fun p f => shapeOf f p.1) (pparams ps k) (pflts ps) = ps.map Cfg.shapeOf
  | [], _ => rfl
  | t :: ps, k => by
    have ih := pparams_shapes ps (k + 1)
    simp only [pparams, pflts, List.zipIdx_cons, List.map_cons, List.zipWith_cons_cons] at ih ⊢
    rw [ih, shapeOf_width]

/-- Arguments of the selected parameters' shapes (`Mx.ArgsShape`) are of
the flat parameters' (`Cfg.ArgsFit`). -/
theorem argsFit_of_argsShape {ps : List Sty} {args : List C.AbiVal}
    (h : ArgsShape (pparams ps 0) (pflts ps) args) : Cfg.ArgsFit ps args := by
  unfold ArgsShape at h; unfold Cfg.ArgsFit; rw [← pparams_shapes ps 0]; exact h

theorem argsFit_ofAbiList : ∀ (ps : List Sty) (k : Nat) {args : List C.AbiVal},
    argsFit (pparams ps k) (pflts ps) args = true → ∃ vs, Cfg.ofAbiList ps args = some vs
  | [], _, [], _ => ⟨[], rfl⟩
  | [], _, _ :: _, h => by simp [pparams, pflts, argsFit] at h
  | _ :: _, _, [], h => by simp [pparams, pflts, argsFit] at h
  | t :: ps, k, a :: args, h => by
      obtain ⟨⟨x, hx⟩, h⟩ := ofAbi_of_fit t (paramReg k) (pparams ps (k + 1)) (pflts ps) a args h
      obtain ⟨vs, hvs⟩ := argsFit_ofAbiList ps (k + 1) h
      exact ⟨⟨t, x⟩ :: vs, by simp [Cfg.ofAbiList, hx, hvs]⟩

theorem ArgsIn.congr : ∀ {ps : List (Bits × VReg)} {vs : List C.AbiVal} {ρ ρ' : Regs},
    (∀ p ∈ ps, ρ' p.2 = ρ p.2) → ArgsIn ps vs ρ → ArgsIn ps vs ρ'
  | [], [], _, _, _, h => h
  | (w, r) :: ps, .sse n x :: vs, ρ, ρ', he, ⟨h1, h2, h3⟩ => by
      refine ⟨h1, ?_, ArgsIn.congr (fun p hp => he p (List.mem_cons_of_mem _ hp)) h3⟩
      rw [he (w, r) (List.mem_cons_self ..)]; exact h2
  | _ :: _, .agg _ :: _, _, _, _, h => h.elim
  | (w, r) :: ps, .mk n x :: vs, ρ, ρ', he, ⟨h1, h2, h3⟩ => by
      refine ⟨h1, ?_, ArgsIn.congr (fun p hp => he p (List.mem_cons_of_mem _ hp)) h3⟩
      rw [he (w, r) (List.mem_cons_self ..)]; exact h2
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => h.elim

theorem mem_pparams {ps : List Sty} {k : Nat} {p : Bits × VReg} (h : p ∈ pparams ps k) :
    ∃ i, k ≤ i ∧ p.2 = paramReg i := by
  simp only [pparams, List.mem_map] at h
  obtain ⟨⟨q, i⟩, hq, rfl⟩ := h
  exact ⟨i, (List.mem_zipIdx hq).1, rfl⟩

theorem paramReg_inj {i j : Nat} (h : paramReg i = paramReg j) : i = j := by
  have := congrArg VReg.id h; simp only [paramReg] at this; omega

theorem argsIn_exists : ∀ (ps : List Sty) (k : Nat) {vs : List FVal},
    vs.map (·.1) = ps → ∃ ρ, ArgsIn (pparams ps k) (vs.map Cfg.FVal.abi) ρ
  | [], _, [], _ => ⟨fun _ => 0, trivial⟩
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | t :: ps, k, ⟨t', v⟩ :: vs, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨ρ, hρ⟩ := argsIn_exists ps (k + 1) h
      refine ⟨ρ.set (paramReg k) ((toW v).setWidth 64), (argsIn_cons t' v (paramReg k) _ _ _).2 ⟨?_, ?_⟩⟩
      · simp [Regs.set_same, low_setWidth]
      · refine ArgsIn.congr (fun p hp => ?_) hρ
        obtain ⟨i, hi, he⟩ := mem_pparams hp
        rw [he, Regs.set_other _ _ (fun e => by have := paramReg_inj e; omega)]

/-! ### Zeroing the temporaries -/

theorem tempReg_ne_paramReg {t : Sty} (x : Temp t) (i : Nat) : tempReg x ≠ paramReg i := by
  intro h; have := congrArg VReg.id h; simp only [tempReg, paramReg] at this
  have := tempId_mod t x.idx; omega

theorem setW_zero (ρ : Regs) (w : Bits) (r : VReg) : ρ.setW w r (low w 0) = ρ.set r 0 := by
  simp [Regs.setW, low]

section

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem}

theorem zeroList_ok : ∀ (L : List (Nat × Sty)) (a : Act),
    ∃ ρ', execs P FL R a m (L.map fun p => .mov (Mx.width p.2) (tempReg (⟨p.1⟩ : Temp p.2)) (.imm 0)) = .ok (ρ', m) ∧
      (∀ p ∈ L, ρ' (tempReg (⟨p.1⟩ : Temp p.2)) = 0) ∧
      ∀ r, (∀ p ∈ L, r ≠ tempReg (⟨p.1⟩ : Temp p.2)) → ρ' r = a.regs r
  | [], a => ⟨a.regs, rfl, by simp, fun _ _ => rfl⟩
  | (i, t) :: L, a => by
      obtain ⟨ρ', he, h0, hu⟩ := zeroList_ok L { a with regs := a.regs.set (tempReg (⟨i⟩ : Temp t)) 0 }
      refine ⟨ρ', ?_, ?_, ?_⟩
      · simp only [List.map_cons, execs, exec, readOp, Res.ok_bind, Res.pure_eq, setW_zero]
        exact he
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · by_cases hin : ∃ q ∈ L, tempReg (⟨i⟩ : Temp t) = tempReg (⟨q.1⟩ : Temp q.2)
          · obtain ⟨q, hq, he⟩ := hin; rw [he]; exact h0 q hq
          · rw [hu _ (fun q hq he => hin ⟨q, hq, he⟩)]; exact Regs.set_same _ _ _
        · exact h0 p hp
      · intro r hr
        rw [hu r (fun p hp => hr p (List.mem_cons_of_mem _ hp))]
        exact Regs.set_other _ _ (hr (i, t) (List.mem_cons_self ..))

theorem ofFTemps_zero (t : Sty) (x : Temp t) : ofFTemps FTemps.zero t x = 0 := by
  cases t with
  | flt f => cases f <;> rfl
  | _ => rfl

/-- The temporaries at the entry (`FTemps.start`) are zero but the temp
entry parameter. -/
theorem ofFTemps_start_ne {r : Option ATemp} {vs : List FVal} {t : Sty} (x : Temp t) (h : r ≠ some ⟨t, x⟩) :
    ofFTemps (FTemps.start r vs) t x = 0 := by
  rcases r with _ | ⟨t₀, x₀⟩
  · exact ofFTemps_zero t x
  · rcases vs with _ | ⟨⟨t', v⟩, vs⟩
    · exact ofFTemps_zero t x
    · simp only [FTemps.start]
      split
      · rename_i he; subst he
        simp only [ofFTemps]
        rw [FTemps.get_set_other _ _ _ _ (fun e => h (congrArg some e.symm))]
        exact ofFTemps_zero t x
      · exact ofFTemps_zero t x

theorem zeroTemps_ok (f : Cfg.Func) (a : Act) :
    ∃ ρ', execs P FL R a m (zeroTemps f) = .ok (ρ', m) ∧
      (∀ t (x : Temp t), (x.idx, t) ∈ entryTemps f → f.resParam ≠ some ⟨t, x⟩ → low (width t) (ρ' (tempReg x)) = 0) ∧
      ∀ i, ρ' (paramReg i) = a.regs (paramReg i) := by
  obtain ⟨ρ', he, h0, hu⟩ := zeroList_ok (P := P) (FL := FL) (R := R) (m := m)
    ((entryTemps f).filter fun p => decide (f.resParam ≠ some ⟨p.2, ⟨p.1⟩⟩)) a
  refine ⟨ρ', he, fun t x hx hr => ?_, fun i => hu _ fun p _ e => tempReg_ne_paramReg _ i e.symm⟩
  have := h0 (x.idx, t) (List.mem_filter.mpr ⟨hx, decide_eq_true hr⟩)
  simp only at this
  rw [show (⟨x.idx⟩ : Temp t) = x from rfl] at this
  rw [this]; simp [low]

end

/-! ### Storing the arguments -/

theorem addrOf_slot {FL : FlatLayout} {a : Act} {s : SlotId} {o : Nat} (ho : a.frame.slotOff s = some o)
    (hB : a.base < 2 ^ 64) : addrOf FL a { base := .slot s } = some (a.base - o) := by
  simp only [addrOf, baseVal, ho, Option.map_some, Option.some.injEq]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hB)]

theorem touches_false {R : Nat → Bool} {a n : Nat} (h : ∀ i, i < n → R (a + i) = false) : touches R a n = false := by
  unfold touches
  rw [Bool.eq_false_iff]
  intro h'
  obtain ⟨i, hi, hr⟩ := List.any_eq_true.mp h'
  rw [h i (List.mem_range.mp hi)] at hr
  cases hr

theorem length_mxBytesOf (w : Bits) (v : BitVec 64) : (Mx.bytesOf w v).length = w.bytes := by
  simp [Mx.bytesOf]

/-- A store of an argument into its parameter slot does what
`bindParams`'s write does: the slot lies in the frame, outside every
reserved byte, and the frame's bytes writable (`hro`). -/
theorem paramStores_ok {P : List Mx.Unit} {FL : FlatLayout} {fn : Cfg.Func} {a : Act} {R : Nat → Bool}
    {fl : FrameLayout} (hslots : a.fn.slots = fn.slots) (hfr : a.frame = fl) {pr : FlatProfile} (hfl : fl.WF pr fn)
    (hB : a.base < 2 ^ 64) (hsize : fl.size ≤ a.base) (hstk : ∀ x, R x = true → a.base - fl.size ≤ x → x < a.base → a.reserved x = true)
    (hro : ∀ x, a.base - fl.size ≤ x → x < a.base → writable P FL a.heap x = true) :
    ∀ (ps : List (SlotId × Sty)) (k : Nat) {m m' : FMem} {vs : List FVal}, (∀ p ∈ ps, paramOkB fn p = true) →
      ArgsIn (pparams (ps.map (·.2)) k) (vs.map Cfg.FVal.abi) a.regs →
      Cfg.bindParams (Cfg.slotAddrAt fl a.base) m ps vs = some m' →
      execs P FL R a m
        ((ps.zipIdx k).map fun p => .store (Mx.width p.1.2) { base := .slot p.1.1 } (.reg (paramReg p.2))) =
        .ok (a.regs, m')
  | [], _, m, m', vs, _, _, hb => by
      cases vs with
      | nil => simp only [Cfg.bindParams, Option.some.injEq] at hb; subst hb; rfl
      | cons => simp [Cfg.bindParams] at hb
  | (s, t) :: ps, k, m, m', vs, hp, hin, hb => by
      cases vs with
      | nil => simp [Cfg.bindParams] at hb
      | cons v vs =>
      obtain ⟨t', x⟩ := v
      simp only [Cfg.bindParams] at hb
      split at hb
      · rename_i htt
        subst htt
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Cfg.slotAddrAt, Option.map_eq_some_iff] at hb
        obtain ⟨_, ⟨o, ho, rfl⟩, m₁, hw, hb⟩ := hb
        obtain ⟨hh, hl, hin'⟩ : ∃ h : t'.width = (width t').n, low (width t') (a.regs (paramReg k)) = h ▸ x ∧
            ArgsIn (pparams (ps.map (·.2)) (k + 1)) (vs.map Cfg.FVal.abi) a.regs := by
          simp only [pparams, List.zipIdx_cons, List.map_cons] at hin
          cases t' with
          | flt f => exact hin
          | int w sg => exact hin
          | ptr => exact hin
        have hl' := (argsIn_head (t := t') (r := paramReg k) (ρ := a.regs) (x := x)).1 ⟨hh, hl⟩
        obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp (hp (s, t') (List.mem_cons_self ..))
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdp
        obtain ⟨hid, hsz⟩ := hdp
        subst hid
        obtain ⟨o', ho', hdo, hof, -⟩ := hfl.slotRet d hd
        rw [ho] at ho'
        obtain rfl : o = o' := Option.some.inj ho'
        have hoB : o ≤ a.base := by omega
        have hbytes := bytesOf_low t' (a.regs (paramReg k)) x hl'
        have hlen : (Mx.bytesOf (width t') (a.regs (paramReg k))).length = (width t').bytes := length_mxBytesOf _ _
        have hin_slot : ∀ i, i < (width t').bytes → a.inSlot (a.base - o + i) = true := by
          intro i hi
          refine List.any_eq_true.mpr ⟨d, hslots ▸ hd, ?_⟩
          rw [hfr, ho]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          omega
        have hR : touches R (a.base - o) (Mx.bytesOf (width t') (a.regs (paramReg k))).length
            = false := by
          rw [hlen]
          refine touches_false fun i hi => ?_
          rw [Bool.eq_false_iff]
          intro h'
          have h'' := hstk _ h' (by omega) (by omega)
          simp [Act.reserved, hin_slot i hi] at h''
        have hW : touches (fun x => !writable P FL a.heap x) (a.base - o)
            (Mx.bytesOf (width t') (a.regs (paramReg k))).length = false := by
          rw [hlen]
          refine touches_false fun i hi => ?_
          rw [hro _ (by omega) (by omega)]; rfl
        have hst : Mx.storeBytes R (fun x => !writable P FL a.heap x) m (a.base - o)
            (Mx.bytesOf (width t') (a.regs (paramReg k))) = .ok m₁ := by
          unfold Mx.storeBytes
          rw [hR, hW, hbytes]
          simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, hw]
        have hao : addrOf FL a { base := .slot d.id } = some (a.base - o) := addrOf_slot (hfr ▸ ho) hB
        simp only [List.zipIdx_cons, List.map_cons, execs, exec, readOp, Res.ok_bind, hao, Res.ofOption_some, hst,
          Res.pure_eq]
        exact paramStores_ok hslots hfr hfl hB hsize hstk hro ps (k + 1) (fun q hq => hp q (List.mem_cons_of_mem _ hq))
          hin' hb
      · cases hb

/-- The entry block's code: the registers of the temporaries live at the
entry zero, but the temp entry parameter's (`Cfg.Func.resParam`), which
holds the first argument (`resMov`); the other arguments in their
parameter slots, as `bindParams` stores them. -/
theorem entry_ok {P : List Mx.Unit} {FL : FlatLayout} {fn : Cfg.Func} {a : Act} {R : Nat → Bool}
    {fl : FrameLayout} {m m' : FMem} {vs : List FVal} (hfn : a.fn = selFunc opt cb fn) (hfr : a.frame = fl)
    {pr : FlatProfile} (hfl : fl.WF pr fn) (hB : a.base < 2 ^ 64) (hsize : fl.size ≤ a.base)
    (hstk : ∀ x, R x = true → a.base - fl.size ≤ x → x < a.base → a.reserved x = true)
    (hro : ∀ x, a.base - fl.size ≤ x → x < a.base → writable P FL a.heap x = true)
    (hpar : ∀ p ∈ fn.params, paramOkB fn p = true) (hty : vs.map (·.1) = fn.paramTys)
    (hin : ArgsIn (selFunc opt cb fn).params (vs.map Cfg.FVal.abi) a.regs)
    (hb : Cfg.bindParams (Cfg.slotAddrAt fl a.base) m fn.params (fn.slotArgs vs) = some m') :
    ∃ ρ', execs P FL R a m (entryBlock fn).body = .ok (ρ', m') ∧
      RegsOn (entryTemps fn) (ofFTemps (FTemps.start fn.resParam vs)) ρ' := by
  obtain ⟨ρz, hz, hon, hpr⟩ := zeroTemps_ok (P := P) (FL := FL) (R := R) (m := m) fn a
  have hsl : ∀ ρ : Regs, ({ a with regs := ρ } : Act).fn.slots = fn.slots := fun _ => by simp [hfn, selFunc]
  simp only [entryBlock]
  rw [List.append_assoc, execs_append hz]
  rw [selFunc_params] at hin
  have hin' : ArgsIn (pparams fn.paramTys 0) (vs.map Cfg.FVal.abi) ρz :=
    ArgsIn.congr (fun p hp => by obtain ⟨i, -, he⟩ := mem_pparams hp; rw [he]; exact hpr i) hin
  cases hr : fn.resParam with
  | none =>
    have hp0 : fn.paramTys = fn.params.map (·.2) := by simp [Cfg.Func.paramTys, hr]
    rw [hp0] at hin'
    rw [Cfg.Func.slotArgs, hr, slotArgs_none] at hb
    refine ⟨ρz, ?_, fun t x hx => ?_⟩
    · simp only [resMov, paramStores, hr, Option.toList_none, List.map_nil, List.nil_append, resTys_none,
        List.length_nil]
      exact paramStores_ok (a := { a with regs := ρz }) (hsl ρz) hfr hfl hB hsize hstk hro fn.params 0 hpar hin' hb
    · rw [FTemps.start_none, ofFTemps_zero]; exact hon t x hx (by rw [hr]; simp)
  | some x₀ =>
    obtain ⟨t₀, x₀⟩ := x₀
    have hp1 : fn.paramTys = t₀ :: fn.params.map (·.2) := by simp [Cfg.Func.paramTys, hr]
    rw [hp1] at hin' hty
    obtain ⟨⟨t', v⟩, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
      cases vs with
      | nil => simp at hty
      | cons v vs' => exact ⟨v, vs', rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hty
    obtain ⟨rfl, hty⟩ := hty
    rw [List.map_cons, pparams_cons, argsIn_cons] at hin'
    obtain ⟨hv, hin''⟩ := hin'
    rw [Cfg.Func.slotArgs, hr, slotArgs_some, List.drop_succ_cons, List.drop_zero] at hb
    have hmov : execs P FL R { a with regs := ρz } m (resMov fn) =
        .ok (ρz.setW (width t') (tempReg x₀) (low (width t') (ρz (paramReg 0))), m) := by
      simp [resMov, hr, execs, exec, readOp]
    rw [execs_append hmov]
    have hne : ∀ i, ρz.setW (width t') (tempReg x₀) (low (width t') (ρz (paramReg 0))) (paramReg i) = ρz (paramReg i) :=
      fun i => Regs.setW_other _ _ _ (fun e => tempReg_ne_paramReg x₀ i e.symm)
    refine ⟨ρz.setW (width t') (tempReg x₀) (low (width t') (ρz (paramReg 0))), ?_, fun t x hx => ?_⟩
    · have hps : paramStores fn = (fn.params.zipIdx 1).map fun p =>
          .store (Mx.width p.1.2) { base := .slot p.1.1 } (.reg (paramReg p.2)) := by
        simp [paramStores, hr]
      rw [hps]
      exact paramStores_ok (a := { a with regs := ρz.setW (width t') (tempReg x₀) (low (width t') (ρz (paramReg 0))) })
        (hsl _) hfr hfl hB hsize hstk hro fn.params 1 hpar
        (ArgsIn.congr (fun p hp => by obtain ⟨i, -, he⟩ := mem_pparams hp; rw [he]; exact hne i) hin'') hb
    · by_cases he : (⟨t, x⟩ : ATemp) = ⟨t', x₀⟩
      · cases he
        rw [Regs.setW_same]
        simp only [ofFTemps, FTemps.start, ↓reduceDIte]
        rw [FTemps.get_set_same]; exact hv
      · rw [ofFTemps_start_ne x (fun e => he (Option.some.inj e).symm),
          Regs.setW_other _ _ _ (fun e => he (tempReg_inj e))]
        exact hon t x hx (by rw [hr]; exact fun e => he (Option.some.inj e).symm)

theorem writeBytes_some {m : FMem} {a : Nat} {bs : List (BitVec 8)} (h : ∀ i, i < bs.length → (m (a + i)).isSome) :
    ∃ m', writeBytes m a bs = some m' := by
  unfold writeBytes
  have hall : ((List.range bs.length).all fun i => (m (a + i)).isSome) = true :=
    List.all_eq_true.mpr fun i hi => h i (List.mem_range.mp hi)
  simp only [hall, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem length_flatBytesOf {w : Nat} (v : BitVec w) (n : Nat) : (Flat.bytesOf v n).length = n := by
  simp [Flat.bytesOf]

/-- With the stack mapped, `bindParams` stores the arguments of a call in
(their types the parameters'). -/
theorem bindParams_some {FL : FlatLayout} {fn : Cfg.Func} {fl : FrameLayout} {B : Nat} {pr : FlatProfile} (hfl : fl.WF pr fn)
    (hlo : FL.stackLo + fl.size ≤ B) (htop : B ≤ FL.top) :
    ∀ (ps : List (SlotId × Sty)) {m : FMem} {vs : List FVal}, (∀ p ∈ ps, paramOkB fn p = true) →
      vs.map (·.1) = ps.map (·.2) → Mapped FL m → ∃ m', Cfg.bindParams (Cfg.slotAddrAt fl B) m ps vs = some m'
  | [], m, [], _, _, _ => ⟨m, rfl⟩
  | [], _, _ :: _, _, h, _ => by simp at h
  | _ :: _, _, [], _, h, _ => by simp at h
  | (s, t) :: ps, m, ⟨t', x⟩ :: vs, hp, h, hm => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨d, hd, hdp⟩ := List.any_eq_true.mp (hp (s, t') (List.mem_cons_self ..))
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdp
      obtain ⟨hid, hsz⟩ := hdp
      subst hid
      obtain ⟨o, ho, hdo, hof, -⟩ := hfl.slotRet d hd
      have hw8 : t'.width / 8 = (width t').bytes := (width_bytes t').symm
      obtain ⟨m₁, hw⟩ := writeBytes_some (m := m) (a := B - o) (bs := Flat.bytesOf x (t'.width / 8)) (by
        intro i hi
        rw [length_flatBytesOf, hw8] at hi
        exact hm _ (by omega) (by omega))
      obtain ⟨m', hb⟩ := bindParams_some hfl hlo htop ps (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h
        (hm.dom (writeBytes_dom hw))
      exact ⟨m', by simp [Cfg.bindParams, Cfg.slotAddrAt, ho, hw, hb]⟩

end VerifiedCC.Backend.X64.Select
