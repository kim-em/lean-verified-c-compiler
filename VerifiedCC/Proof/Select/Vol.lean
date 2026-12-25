/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Sim

/-!
# The backward simulation of selection: volatile accesses

Volatile part (c), c-1b-ii. A volatile access (`IR.Instr.vload`,
`vstore`) is selected by its fixed rule (`Rules.vloadRule`,
`vstoreRule`): its operands' code (`selAddr`, the value's tile), which
runs silently, then one `Mx.Instr.vload` or `vstore`, whose step
(`Mx.Step.vol`) is labelled with the flat step's event (`Cfg.FStep.vol`).

* `selVol_flat`: where the flat semantics runs the access
  (`Cfg.FAct.vinstr`), the code before the access runs to the same
  memory, and the access's `Mx.vexec` gives the flat event, memory and
  temporaries; `selVol_on` for registers related on a set of
  temporaries;
* `step_vol_det`: the only step of an access whose `vexec` succeeds is
  `Step.vol`, with its result;
* `item_vol`: the boundary before a volatile access has its `ItemOK`.
  When the flat access is undefined (`FStep.volWrong`), the flat state
  goes wrong silently and nothing is matched.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Backend.X64.Rules

theorem tileHoles_vload (T : ETiler) (p : Expr .ptr) (k : Nat) :
    tileHoles T [.addr p] k = ((selAddr T p k).1 ++ [], [.addr (selAddr T p k).2.1], (selAddr T p k).2.2) := by
  simp only [tileHoles, tileHolesR]
  rw [show tileHole T (.addr p) k = _ from tileHole_addr T p k]

theorem tileHoles_vstore (T : ETiler) {t : Sty} (p : Expr .ptr) (v : Expr t) (k : Nat) :
    tileHoles T [.addr p, .expr t v false] k =
      ((selAddr T p k).1 ++ ((T t v (selAddr T p k).2.2).1 ++ []),
        [.addr (selAddr T p k).2.1, .opnd (T t v (selAddr T p k).2.2).2.1], (T t v (selAddr T p k).2.2).2.2) := by
  simp only [tileHoles, tileHolesR]
  rw [show tileHole T (.addr p) k = _ from tileHole_addr T p k]
  rfl

/-- The ABI value of a flat value, at the type's `Mx` width. -/
theorem abiMk_toW (t : Sty) (v : BitVec t.width) : C.AbiVal.mk (width t).n (toW v) = .mk t.width v := by
  rcases t with ⟨w, s⟩ | _ | f
  · cases w <;> rfl
  · rfl
  · cases f <;> rfl

section Flat

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool} {m : FMem} {opt : List Rule} {cb : Bool}

/-- **A volatile access's code**, where the flat semantics runs it: the
code before the access (its operands') runs to the same memory, and the
access's `vexec` gives the flat event and memory, with the registers
holding the new temporaries. The operands' code makes no memory access,
so it runs whatever the reserved bytes `R'` of its ordinary steps; a
`vstore`'s source is a register or an immediate, so the access runs
whatever the reserved bytes `Ro` of its ordinary read. -/
theorem selVol_flat {R' Ro : Nat → Bool} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (i : IR.Instr) {ev : C.Event} {temps : FTemps}
    {m' : FMem} (hi : fa.vinstr FL R (fun x => !writable P FL a.heap x) m i = some (ev, temps, m')) (k : Nat) :
    ∃ pre vi ρs ρ', (selInstr opt fa.fn.va i k).1 = pre ++ [vi] ∧ execs P FL R' a m pre = .ok (ρs, m) ∧
      vexec P FL R Ro { a with regs := ρs } m vi = .ok (ev, ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  cases i with
  | @vload t x p al q =>
    simp only [Cfg.FAct.vinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, bs, hb, rfl, rfl, rfl⟩ := hi
    obtain ⟨ρ₁, he₁, hf₁, -, hh₁⟩ := tileHoles_ok (P := P) (R := R') (ET opt) [.addr p]
      (fun _ _ => tilerOK opt _) (by simpa [Bound.Defined] using ⟨addr, hev⟩) (m := m) h k
    rw [tileHoles_vload] at he₁ hf₁ hh₁
    have hA := hh₁ _ ρ₁ (Nat.le_refl _) (.refl _ _ _)
    simp only [forall2_cons_left, forall2_nil_left] at hA
    obtain ⟨_, _, hq, hA, -⟩ := hA
    simp only [List.cons.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    have hA' := hA addr hev
    rw [← width_bytes] at hb
    refine ⟨(selAddr (ET opt) p k).1, _, ρ₁, _, by rw [selInstr_vload], by simpa using he₁, ?_,
      (h.withRegs (hf₁.regsHold h.regs)).regs.setFlat x _⟩
    simp only [vexec, hA', Res.ofOption_some, Res.ok_bind, loadBytes_ok hb, Res.pure_eq, low_ofBytes,
      abiMk_toW]
  | @vstore t p v al =>
    simp only [Cfg.FAct.vinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨addr, hev, xv, hx, m₁, hm, rfl, rfl, rfl⟩ := hi
    obtain ⟨ρ₁, he₁, hf₁, -, hh₁⟩ := tileHoles_ok (P := P) (R := R') (ET opt) [.addr p, .expr t v false]
      (fun _ _ => tilerOK opt _) (by simpa [Bound.Defined] using ⟨⟨addr, hev⟩, ⟨xv, hx⟩⟩) (m := m) h k
    rw [tileHoles_vstore] at he₁ hf₁ hh₁
    have hA := hh₁ _ ρ₁ (Nat.le_refl _) (.refl _ _ _)
    simp only [forall2_cons_left, forall2_nil_left] at hA
    obtain ⟨_, _, hq, hA, _, _, hq', hV, -⟩ := hA
    simp only [List.cons.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    simp only [List.cons.injEq] at hq'
    obtain ⟨rfl, -⟩ := hq'
    have hV' := hV xv hx
    have ho := selExpr_resOK opt v (selAddr (ET opt) p k).2.2
    refine ⟨(selAddr (ET opt) p k).1 ++ (ET opt t v (selAddr (ET opt) p k).2.2).1, _, ρ₁, ρ₁,
      by rw [selInstr_vstore], by simpa using he₁, ?_, hf₁.regsHold h.regs⟩
    simp only [vexec, readOp_noMem _ _ _ _ _ ho, Res.ok_bind, hA addr hev, Res.ofOption_some,
      bytesOf_low t _ xv hV', storeBytes_ok hm, Res.pure_eq, hV', abiMk_toW]
  | _ => simp [Cfg.FAct.vinstr] at hi

/-- A volatile access changes memory only where it writes, mapped bytes:
the domain is the same. -/
theorem vinstr_dom {fa : Cfg.FAct} {R W : Nat → Bool} {m m' : FMem} {i : IR.Instr} {ev : C.Event}
    {temps : FTemps} (h : fa.vinstr FL R W m i = some (ev, temps, m')) : SameDom m m' := by
  cases i <;> simp only [Cfg.FAct.vinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case vload => obtain ⟨_, _, _, _, -, -, rfl⟩ := h; exact .refl _
  case vstore => obtain ⟨_, _, _, _, m₁, hm, -, -, rfl⟩ := h; exact storeBytes_dom hm

/-- A volatile access sees only the temporaries it mentions. -/
theorem vinstr_congr {S : List (Nat × Sty)} {fa : Cfg.FAct} {e₂ : FTemps} (hA : Agree S fa.temps e₂)
    {i : IR.Instr} (hS : ∀ p ∈ i.temps, p ∈ S) {W : Nat → Bool} {m' : FMem} {ev : C.Event} {temps : FTemps}
    (h : fa.vinstr FL R W m i = some (ev, temps, m')) :
    ∃ temps', ({ fa with temps := e₂ } : Cfg.FAct).vinstr FL R W m i = some (ev, temps', m') ∧
      Agree S temps temps' := by
  cases i with
  | vload x p al q =>
    simp only [Cfg.FAct.vinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, bs, hb, rfl, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA.set x _⟩
    simp only [Cfg.FAct.vinstr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])), hv,
      Option.bind_eq_bind, Option.bind_some, hb]; rfl
  | vstore p e al =>
    simp only [Cfg.FAct.vinstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, hv, x, hx, m₁, hm, rfl, rfl, rfl⟩ := h
    refine ⟨_, ?_, hA⟩
    simp only [Cfg.FAct.vinstr, eval_congr hA (e := p) (fun q hq => hS q (by simp [Instr.temps, hq])),
      eval_congr hA (e := e) (fun q hq => hS q (by simp [Instr.temps, hq])), hv, hx,
      Option.bind_eq_bind, Option.bind_some, hm]; rfl
  | _ => simp [Cfg.FAct.vinstr] at h

/-- `selVol_flat`, for registers related on a set `S` of temporaries
holding every one the access mentions. -/
theorem selVol_on {R' Ro : Nat → Bool} {S : List (Nat × Sty)} {fa : Cfg.FAct} {a : Act} (h : ActOn S fa a) (i : IR.Instr)
    (hS : ∀ p ∈ i.temps, p ∈ S) {ev : C.Event} {temps : FTemps} {m' : FMem}
    (hi : fa.vinstr FL R (fun x => !writable P FL a.heap x) m i = some (ev, temps, m')) (k : Nat) :
    ∃ pre vi ρs ρ', (selInstr opt fa.fn.va i k).1 = pre ++ [vi] ∧ execs P FL R' a m pre = .ok (ρs, m) ∧
      vexec P FL R Ro { a with regs := ρs } m vi = .ok (ev, ρ', m') ∧ RegsOn S (ofFTemps temps) ρ' := by
  obtain ⟨temps', hi', hA⟩ := vinstr_congr (mergeT_agree S fa.temps a.regs) hS hi
  obtain ⟨pre, vi, ρs, ρ', hc, he, hv, hh⟩ := selVol_flat (R' := R') (Ro := Ro) (opt := opt) h.merged i hi' k
  exact ⟨pre, vi, ρs, ρ', hc, he, hv, hh.regsOn_of_agree hA⟩

end Flat

/-- The only step of an instruction whose `vexec` succeeds is its
labelled `Step.vol`. -/
theorem step_vol_det {P : List Mx.Unit} {FL : FlatLayout} {a : Act} {i : Mx.Instr} {is : List Mx.Instr}
    {t : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {ev : C.Event} {ρ : Regs} {m' : Mx.FMem}
    {l : Option C.Event} {t' : Mx.State}
    (he : vexec P FL (vrsv FL a stk) (rsv FL a stk) a m i = .ok (ev, ρ, m')) (hs : Step P FL (.windows FL) (.run a (i :: is) t stk m) l t') :
    l = some ev ∧ t' = .run { a with regs := ρ } is t stk m' := by
  cases hs with
  | vol h =>
      have : vexec P FL (vrsv FL a stk) (rsv FL a stk) a m i = _ := h
      rw [he] at this; cases this; exact ⟨rfl, rfl⟩
  | volWrong h =>
      have : vexec P FL (vrsv FL a stk) (rsv FL a stk) a m i = _ := h
      rw [he] at this; cases this
  | exec h | execWrong _ h =>
      rcases exec_or_vexec_stuck P FL (rsv FL a stk) (vrsv FL a stk) (rsv FL a stk) a m i with h' | h'
      · have : exec P FL (rsv FL a stk) a m i = _ := h
        rw [h'] at this; cases this
      · rw [he] at h'; cases h'
  | dynFault h0 _ _ | dynWrong h0 _ => cases i <;> simp [Instr.dynSizeReg] at h0 <;> simp [vexec] at he
  | atomVol hh _ | atomVolWrong hh _ => cases i <;> simp [atomHit] at hh <;> simp [vexec] at he
  | _ => simp [vexec] at he

section Item

variable {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout}

/-- **A volatile access** at a tile boundary: its operands' code runs
silently, then the access's step is labelled with the flat step's
event; an undefined flat access goes wrong silently. -/
theorem item_vol {a : Act} {code : List Mx.Instr} {term : Mx.Term}
    {stk : List Mx.Frame} {m : Mx.FMem} {fa : Cfg.FAct} {i : IR.Instr} {b : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {k : Nat} (hB : Bnd gs opt cb FL k a code term stk m fa (.op i :: b) fterm fstk)
    (hv : Cfg.isVol i = true) :
    ItemOK gs O opt cb FL k a code term stk m fa (.op i :: b) fterm fstk := by
  obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
  cases hfi : fa.vinstr FL (Cfg.accReserved FL fa fstk) (fun x => !Cfg.writableB gs FL fa.heap x) m i with
  | none => exact .inl (silentBad_wrong (Cfg.FStep.volWrong hv hfi))
  | some r =>
  obtain ⟨ev, temps, m'⟩ := r
  have hS : ∀ p ∈ i.temps, p ∈ funcTemps fa.fn := fun p hp =>
    mem_funcTemps hlb (by simp only [blockTemps, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨_, hib, hp⟩))
  have hfi' : fa.vinstr FL (vrsv FL a stk) (fun x => !writable (selUnits O gs) FL a.heap x) m i = some (ev, temps, m') := by
    rw [vrsv_eq hB.act hB.srel, writable_selUnits, hB.act.heap]; exact hfi
  obtain ⟨pre, vi, ρs, ρ', hc, he, hvx, hρ⟩ := selVol_on (R' := rsv FL a stk) (Ro := rsv FL a stk) (opt := opt) hB.act.on i hS hfi' k
  have hstut : stut opt cb fa.fn.va k (.op i :: b) fterm = pre := by
    rw [stut_op _ _ _ _ _ _ (fun p h => by subst h; simp [Cfg.isVol] at hv)
      (fun o h => by subst h; simp [Cfg.isVol] at hv) (fun o h => by subst h; simp [Cfg.isVol] at hv), hc,
      List.dropLast_concat]
  refine .inr ⟨ρs, m, vi :: selRest opt cb fa.fn.va (selInstr opt fa.fn.va i k).2 b fterm, ?_, hstut ▸ he, ?_, ?_⟩
  · rw [hB.code, hstut]
    simp only [selRest, selBody_cons, selInst, hc]
    simp
  · exact ⟨some ev, _, Step.vol hvx⟩
  · intro l' t' hs
    obtain ⟨rfl, rfl⟩ := step_vol_det hvx hs
    exact ⟨_, _, Plus.single' (Cfg.FStep.vol hv hfi), R.bnd (a := { a with regs := ρ' })
      (k := (selInstr opt fa.fn.va i k).2)
      { code := rfl, term := by rw [hB.term]; rfl, act := hB.act.update hρ, body := hB.body.tail, srel := hB.srel,
        sinv := hB.sinv, ainv := hB.ainv, out := hB.out, mem := hB.mem.dom (vinstr_dom hfi) } |>.rs⟩

end Item

end VerifiedCC.Backend.X64.Select
