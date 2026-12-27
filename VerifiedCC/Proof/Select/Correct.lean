/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.Terms
import VerifiedCC.Proof.Select.Atom

/-!
# `Select.correct`

The backward simulation `Select.bsim` of `Cfg.flatLTS gs FL` by
`Mx.lts (selUnits O gs) FL (.windows FL)` (unit `u` selected with its own optional
rules `O u`), with relation `Select.RS` (`Select.R`
to a flat state that agrees with the flat semantics' own state on every
activation's live temporaries, `SEq`, so registers of dead temporaries
need not be zeroed at the entry), and the theorem

`Select.correct_units : Refines (Mx.lts (selUnits O gs) FL (.windows FL)) (Mx.init FL f₀)
  (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀)`

for units that pass `Cfg.check` and `ShapeExtra.check`, a well-formed
layout, and an initial memory that maps the stack (`Bridge.InitRel`'s
`stackMapped` gives it). `correct_pairs` states it for units each paired
with its own optional rules and compare-and-branch mode (as milestone 8
compiles units of one link at different optimisation levels);
`correct_with` for one list and mode for every unit, and `correct` for
`Rules.opt` with compare-and-branch on.

The simulation is per activation: an activation's relation (`ARel`,
`Bnd`, a suspended frame's `FrRel`) names a rule list `opt` and a mode `cb` that
witness its function's selection (the function is `selFunc opt cb` of the
flat one; any pair that selects the function alike is a witness, so the
pair need not be the unit's assigned one). A new call or call in enters
the callee selected with both components of its unit's `O u`, and a
return resumes the caller under its own saved witness.

* At a tile boundary, the next flat item's `ItemOK` (`itemOK`): the
  instruction lemmas of `Proof/Select/Sim.lean`, the calls of
  `Proof/Select/Calls.lean`, the volatile accesses of
  `Proof/Select/Vol.lean`, the atomic operations of
  `Proof/Select/Atom.lean`, the terminators of
  `Proof/Select/Terms.lean`; `itemOK` itself erases the items with no
  code (`alloc`, `free`, `va_end`, a fence weaker than `seq_cst`).
* Inside a tile (`R.run` before the end of `stut`) and inside the
  selected entry block (`R.entry`), `Mx` steps silently, the index (the
  `Mx` instructions left) decreasing.
* At a wait state, the environment's steps (`wait_step`): `Mx`'s
  environment (which may allocate over the units' memory) is the flat
  one's, or breaks the flat contract (`envOps_widen`).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase FrameMem EnvMem EnvOps EnvBadOps heapAfter)

section

variable {gs : List Cfg.Unit} {O : Nat → List Rules.Rule × Bool} {opt : List Rules.Rule} {cb : Bool} {FL : FlatLayout}

/-- Every boundary has its `ItemOK`. -/
theorem itemOK (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) {k : Nat} {a : Act} {code : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : FMem} {fa : Cfg.FAct} {fterm : Cfg.Term} {fstk : List Cfg.FFrame} :
    ∀ {body : List Cfg.Inst}, Bnd gs opt cb FL k a code term stk m fa body fterm fstk →
      ItemOK gs O opt cb FL k a code term stk m fa body fterm fstk
  | [], hB => by
    cases fterm with
    | jump e => exact item_jump hB
    | branch c t f => exact item_branch hgs hB
    | ret v first =>
      cases first with
      | nil => exact item_ret hB
      | cons x xs =>
        -- `termExtra` gives every block's return an empty `first`.
        obtain ⟨lb, bb, hlb, hbt⟩ := hB.body.term_mem
        have hx := (fn_facts hgs hB.act.mem).2.terms _ hlb
        simp [hbt, termExtra] at hx
    | trap => exact item_trap hB
  | .alloc _ :: b, hB => itemOK_lift rfl Cfg.FStep.alloc (itemOK hgs hwf (hB.tail rfl))
  | .free _ :: b, hB =>
    itemOK_lift rfl (Cfg.FStep.free (by
      simp [Cfg.FAct.dynOf, Cfg.FAct.isDynSlot, (fn_facts hgs hB.act.mem).2.dyns]))
      (itemOK hgs hwf (hB.tail rfl))
  | .dynAlloc .. :: b, hB | .alloca .. :: b, hB | .callMem .. :: b, hB | .endFull :: b, hB => by
    -- `instExtra` refuses the dynamic allocations (milestone 9, interim)
    -- and the memory calls (Quake Q5 PR C2-low-3).
    obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
    have hx := (fn_facts hgs hB.act.mem).2.insts _ hlb _ hib
    simp [instExtra] at hx
  | .op i :: b, hB => by
    by_cases hve : ∃ p, i = .vaEnd p
    · -- `va_end` has no code: its flat step is silent and matches nothing.
      obtain ⟨p, rfl⟩ := hve
      exact itemOK_lift rfl (Cfg.FStep.instr rfl) (itemOK hgs hwf (hB.tail rfl))
    by_cases hwk : ∃ o, i = .afence o ∧ o ≠ .seqCst
    · -- A fence weaker than `seq_cst` has no code (`Rules.fenceCode`):
      -- its flat step is silent and matches nothing.
      obtain ⟨o, rfl, ho⟩ := hwk
      exact itemOK_lift (stut_fence _ _ _ _ _ _ ho) (Cfg.FStep.instr rfl)
        (itemOK hgs hwf (hB.tail (by cases o <;> first | rfl | exact absurd rfl ho)))
    by_cases hsf : ∃ o, i = .asfence o
    · -- A signal fence has no code (`Select.selInstr`): its flat step is
      -- silent and matches nothing.
      obtain ⟨o, rfl⟩ := hsf
      exact itemOK_lift (stut_asfence _ _ _ _ _ _ _) (Cfg.FStep.instr rfl) (itemOK hgs hwf (hB.tail rfl))
    by_cases ha : i.isAtomic = true
    · -- `instExtra` accepts only the atomic operations selection takes: a
      -- bitwise read-modify-write only with a write-only destination.
      obtain ⟨l, blk, hlb, hib⟩ := hB.body.head
      have hx := (fn_facts hgs hB.act.mem).2.insts _ hlb _ hib
      by_cases hbw : ∃ t op x p v al o kd, i = @IR.Instr.armw t op x p v al o kd ∧ Rules.armwSel op = false
      · obtain ⟨t, op, x, p, v, al, o, kd, rfl, hs⟩ := hbw
        refine item_alock rfl hB hs ?_
        simp only [instExtra, scaleOkB, hs, Bool.false_or, Bool.and_eq_true] at hx
        exact hx.1
      refine item_atom hB ?_
      cases i with
      | armw op x p v al o kd =>
        cases hop : Rules.armwSel op
        · exact absurd ⟨_, op, x, p, v, al, o, kd, rfl, hop⟩ hbw
        · simp [atomSelB, hop]
      | _ => simp_all [instExtra, scaleOkB, atomSelB, IR.Instr.isAtomic]
    by_cases hc : ∃ dst f sig args, i = .call dst f sig args
    · obtain ⟨dst, f, sig, args, rfl⟩ := hc
      exact item_call hgs hwf hB
    · cases hv : Cfg.isVol i
      · exact item_instr hgs hB (fun dst f sig args h => hc ⟨dst, f, sig, args, h⟩) hv (by simpa using ha)
          (fun p h => hve ⟨p, h⟩)
      · exact item_vol hB hv

/-- The steps of `Mx` at `R.run`. -/
theorem run_cases (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) {k : Nat} {a : Act} {code : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : FMem} {fa : Cfg.FAct} {body : List Cfg.Inst} {fterm : Cfg.Term}
    {fstk : List Cfg.FFrame} {done rest : List Mx.Instr} {ρ : Regs} {m' : FMem}
    (hB : Bnd gs opt cb FL k a code term stk m fa body fterm fstk) (hcode : code = done ++ rest)
    (hpre : done <+: stut opt cb fa.fn.va k body fterm) (hex : execs (selUnits O gs) FL (rsv FL a stk) a m done = .ok (ρ, m')) :
    SilentBad (Cfg.flatLTS gs FL) (.run fa body fterm fstk m) ∨
      ((∃ l t', Step (selUnits O gs) FL (.windows FL) (.run { a with regs := ρ } rest term stk m') l t') ∧
        ∀ l t', Step (selUnits O gs) FL (.windows FL) (.run { a with regs := ρ } rest term stk m') l t' →
          ∃ i' s', RS gs O FL i' t' s' ∧ (Plus (Cfg.flatLTS gs FL) (.run fa body fterm fstk m) l.toList s' ∨
            (Star (Cfg.flatLTS gs FL) (.run fa body fterm fstk m) l.toList s' ∧ i' < rest.length))) := by
  rcases itemOK hgs hwf hB with hbad | ⟨ρs, ms, C, hc, hes, hprog, hmatch⟩
  · exact .inl hbad
  obtain ⟨tl, htl⟩ := hpre
  cases tl with
  | nil =>
    rw [List.append_nil] at htl; subst htl
    rw [hes] at hex; cases hex
    rw [hc] at hcode
    have := List.append_cancel_left hcode; subst this
    exact .inr ⟨hprog, fun l t' hs => let ⟨i, s', hp, hr⟩ := hmatch l t' hs; ⟨i, s', hr, .inl hp⟩⟩
  | cons i more =>
    rw [← htl, execs_append hex] at hes
    obtain ⟨ρ₁, m₁, h1, -⟩ := execs_cons_inv hes
    rw [hc, ← htl, List.append_assoc] at hcode
    have hrest := List.append_cancel_left hcode; subst hrest
    have hn : atomHit FL { a with regs := ρ } stk i = false :=
      (stut_noAtom opt cb fa.fn.va k body fterm).atomHit (by rw [← htl]; simp)
    refine .inr ⟨⟨_, _, Step.exec h1 hn⟩, fun l t' hs => ?_⟩
    obtain ⟨rfl, rfl⟩ := step_exec_det h1 hn hs
    refine ⟨_, _, R.rs <| R.run (a := a) (ρ := ρ₁) (m' := m₁) (done := done ++ [i]) (rest := more ++ C) hB (by rw [hc, ← htl]; simp)
      ⟨more, by rw [← htl]; simp⟩ (by rw [execs_append hex]; simp [execs, h1]), .inr ⟨Star.refl _, ?_⟩⟩
    simp

/-- The steps of `Mx` in the selected entry block. -/
theorem entry_cases {k : Nat} {a : Act} {rest : List Mx.Instr} {stk : List Mx.Frame} {m : FMem} {ρ' : Regs} {m' : FMem}
    {fa : Cfg.FAct} {blk : Cfg.Block} {fstk : List Cfg.FFrame}
    (hex : execs (selUnits O gs) FL (rsv FL a stk) a m rest = .ok (ρ', m')) (hfn : a.fn = selFunc opt cb fa.fn)
    (hblk : fa.fn.block fa.fn.entry = some blk) (hpar : blk.params = [])
    (hsb : (selFunc opt cb fa.fn).block fa.fn.entry = some (selBlock opt cb fa.fn.va blk k).1)
    (hB : Bnd gs opt cb FL k { a with regs := ρ' } (selBlock opt cb fa.fn.va blk k).1.body (selBlock opt cb fa.fn.va blk k).1.term stk m' fa blk.body
      blk.term fstk) (hna : NoAtom rest) :
    (∃ l t', Step (selUnits O gs) FL (.windows FL) (.run a rest (.jmp ⟨fa.fn.entry, []⟩) stk m) l t') ∧
      ∀ l t', Step (selUnits O gs) FL (.windows FL) (.run a rest (.jmp ⟨fa.fn.entry, []⟩) stk m) l t' →
        ∃ i' s', RS gs O FL i' t' s' ∧ (Plus (Cfg.flatLTS gs FL) (.run fa blk.body blk.term fstk m') l.toList s' ∨
          (Star (Cfg.flatLTS gs FL) (.run fa blk.body blk.term fstk m') l.toList s' ∧
            i' < rest.length + 1 + (selBlock opt cb fa.fn.va blk k).1.body.length)) := by
  cases rest with
  | nil =>
    obtain ⟨rfl, rfl⟩ := execs_nil_inv hex
    have htk : takeEdge a ⟨fa.fn.entry, []⟩ = some (a.regs, (selBlock opt cb fa.fn.va blk k).1) := by
      have hb : a.fn.block fa.fn.entry = some (selBlock opt cb fa.fn.va blk k).1 := by rw [hfn]; exact hsb
      simp [takeEdge, hb, selBlock, hpar, assignParams]
    refine ⟨⟨_, _, Step.jmp htk⟩, fun l t' hs => ?_⟩
    cases hs with
    | jmp htk' =>
      rw [htk] at htk'; cases htk'
      exact ⟨_, _, (R.bnd hB).rs, .inr ⟨Star.refl _, by simp⟩⟩
  | cons i more =>
    obtain ⟨ρ₁, m₁, h1, h2⟩ := execs_cons_inv hex
    have hn : atomHit FL a stk i = false := hna.atomHit List.mem_cons_self
    refine ⟨⟨_, _, Step.exec h1 hn⟩, fun l t' hs => ?_⟩
    obtain ⟨rfl, rfl⟩ := step_exec_det h1 hn hs
    exact ⟨_, _, (R.entry (a := { a with regs := ρ₁ }) h2 hfn hblk hpar hsb hB
      (hna.sub fun _ h => List.mem_cons_of_mem _ h)).rs, .inr ⟨Star.refl _, by simp⟩⟩

/-! ### The environment -/

theorem width_n (t : Sty) : (width t).n = t.width := by
  cases t with
  | flt f => cases f <;> rfl
  | _ => rfl

theorem resp_widen {stk : List Mx.Frame} {fstk : List Cfg.FFrame} (hs : StkRel gs FL stk fstk) {sp : Nat}
    {m m' : FMem} {h : Flat.Heap} {ops : List C.EnvOp} (hr : Mx.EnvResp (selUnits O gs) FL (.windows FL) stk sp m h ops m') :
    Cfg.EnvResp gs FL fstk sp m h ops m' ∨ Cfg.EnvRespBad gs FL fstk sp m h ops := by
  obtain ⟨m₁, m₂, h1, hops, h2⟩ := hr
  rw [hs.envReserved, readOnly_selUnits] at hops
  simp only [symsOf_selUnits, EnvStack.windows_free_fn, hs.pendSps] at h1 h2
  rcases envOps_widen hops with h | h
  · exact .inl ⟨m₁, m₂, h1, h, h2⟩
  · exact .inr ⟨m₁, h1, h⟩

theorem respBad_widen {stk : List Mx.Frame} {fstk : List Cfg.FFrame} (hs : StkRel gs FL stk fstk) {sp : Nat}
    {m : FMem} {h : Flat.Heap} {ops : List C.EnvOp} (hr : Mx.EnvRespBad (selUnits O gs) FL (.windows FL) stk sp m h ops) :
    Cfg.EnvRespBad gs FL fstk sp m h ops := by
  obtain ⟨m₁, h1, hops⟩ := hr
  rw [hs.envReserved, readOnly_selUnits] at hops
  simp only [symsOf_selUnits, EnvStack.windows_free_fn, hs.pendSps] at h1
  exact ⟨m₁, h1, envBadOps_widen hops⟩

/-- The environment's scribbles keep the stack mapped: in the bytes it
may change unlisted they keep each byte's mapping, and the rest of the
stack is not private. -/
theorem Mapped.scribble {syms : List (C.Sym × Nat)} {h : Flat.Heap} {F : Nat → Prop} {m m' : FMem}
    (hm : Mapped FL m) (hs : Flat.Scribble (FL.Private syms h) F m m') : Mapped FL m' := by
  intro x h1 h2
  by_cases hx : F x
  · rw [(hs x).1 hx]; exact hm x h1 h2
  · rw [(hs x).2 hx (fun hp => hp.2.1 ⟨by omega, h2⟩)]; exact hm x h1 h2

theorem resp_mapped {stk : List Mx.Frame} {sp : Nat} {m m' : FMem} {h : Flat.Heap} {ops : List C.EnvOp}
    (hm : Mapped FL m) (hr : Mx.EnvResp (selUnits O gs) FL (.windows FL) stk sp m h ops m') : Mapped FL m' := by
  obtain ⟨m₁, m₂, h1, hops, h2⟩ := hr
  exact ((hm.scribble h1).dom (envOps_dom hops)).scribble h2

theorem scribble_refl {Pv F : Nat → Prop} {m : FMem} : Flat.Scribble Pv F m m :=
  fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- The result of an external call, delivered. -/
theorem ext_set {S : List (Nat × Sty)} {env : FTemps} {ρ0 : Regs} {dst : Option ATemp} {fret : Option Sty}
    {v : Option C.AbiVal} {res : Option FVal} (hdst : ∀ d, dst = some d → fret = some d.1)
    (hres : Cfg.ofAbiRet fret v = some res) :
    ∃ temps, Cfg.setDst env dst res = some temps ∧
      ∀ ρ, ResultIn ρ0 ρ (selDst fret dst) v → RegsOn S (ofFTemps env) ρ0 → RegsOn S (ofFTemps temps) ρ := by
  cases dst with
  | none =>
    refine ⟨env, rfl, fun ρ h hon => ?_⟩
    cases fret <;> simp only [selDst, Option.map, ResultIn] at h <;> subst h <;> exact hon
  | some d =>
    obtain ⟨t, x⟩ := d
    have hf := hdst _ rfl; simp only at hf; subst hf
    cases v with
    | none => simp [Cfg.ofAbiRet] at hres
    | some av =>
      simp only [Cfg.ofAbiRet, Option.map_eq_some_iff] at hres
      obtain ⟨y, hy, rfl⟩ := hres
      have hav := ofAbi_eq hy
      have habi := abi_eq ((toW y).setWidth 64) y (low_setWidth _ _)
      rw [low_setWidth] at habi
      refine ⟨env.set x y, by simp [Cfg.setDst], fun ρ h hon => ?_⟩
      obtain ⟨yv, rfl, hyv⟩ := h
      exact hon.setFull x y yv (hyv _ (by rw [hav, ← habi]))

/-- A result of the call's width and class is read. -/
theorem ofAbiRet_of_fits {fret : Option Sty} {dst : Option ATemp} {v : Option C.AbiVal}
    (h : resultFits (selDst fret dst) v = true) :
    ∃ res, Cfg.ofAbiRet fret v = some res := by
  cases fret with
  | none =>
    cases v with
    | none => exact ⟨_, rfl⟩
    | some _ => simp [selDst, resultFits] at h
  | some t =>
    cases v with
    | none => simp [selDst, resultFits] at h
    | some av =>
      have hfit : argsFit [(Mx.width t, ⟨0⟩)] [t.isFlt] [av] = true := by
        simp only [selDst, Option.map_some] at h
        cases ht : t.isFlt <;> cases av <;> simp_all [resultFits, argsFit]
      obtain ⟨⟨x, hx⟩, -⟩ := ofAbi_of_fit t ⟨0⟩ [] [] av [] hfit
      exact ⟨some ⟨t, x⟩, by simp [Cfg.ofAbiRet, hx]⟩

theorem findByAddr_sel {f : Nat} {u : Nat} {fn' : Mx.Func}
    (h : Mx.findByAddr (selUnits O gs) FL f = some (u, fn')) :
    ∃ fn, Cfg.findByAddr gs FL f = some (u, fn) ∧ fn' = selFunc (O u).1 (O u).2 fn := by
  rw [findByAddr_selUnits, Option.map_eq_some_iff] at h
  obtain ⟨⟨u', fn⟩, h1, h2⟩ := h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨fn, h1, rfl⟩

theorem envTop_le (stk : List Mx.Frame) (sp : Nat) : Mx.envTop stk sp ≤ sp := by
  unfold Mx.envTop; split
  · exact frameBase_le _
  · exact Nat.le_refl _

/-- The steps of `Mx` at a wait state. -/
theorem wait_step (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) {stk : List Mx.Frame}
    {fstk : List Cfg.FFrame} {m : FMem} {sp : Nat} {h : Flat.Heap} (hs : StkRel gs FL stk fstk) (hi : StkInv FL stk)
    (hn : Cfg.NotInternal fstk) (hnest : Nested (Mx.envTop stk sp) stk) (htop : sp ≤ FL.top) (hmap : Mapped FL m)
    {l : Option C.Event} {t' : Mx.State} (hst : Step (selUnits O gs) FL (.windows FL) (.wait stk m sp h) l t') :
    ∃ i' s', RS gs O FL i' t' s' ∧ Plus (Cfg.flatLTS gs FL) (.wait fstk m sp h) l.toList s' := by
  cases hst with
  | @extRet a ret is t stk' m' sp' h v ops m'' ρ hfits hresp hρ =>
    cases hs with
    | cons hfr hrest hout =>
      cases hfr with
      | @pending optp cbp kk _ fa dst fret f rest fterm hA hbody hdst =>
        obtain ⟨res, hres⟩ := ofAbiRet_of_fits hfits
        rcases resp_widen (.cons (.pending hA hbody hdst) hrest hout) hresp with hr | hr
        · obtain ⟨temps, hset, hreg⟩ := ext_set (env := fa.temps) (ρ0 := a.regs) (S := selTemps fa.fn) hdst hres
          refine ⟨_, _, R.rs <| R.bnd (opt := optp) (cb := cbp) (k := kk) (a := { a with regs := ρ, heap := Flat.heapDrop FL.stackLo (Mx.chainBase a stk') (heapAfter h ops) }) ?_,
            Plus.single' (l := some _) (Cfg.FStep.extRet hr hres hset)⟩
          exact { code := rfl, term := rfl, act := hA.updateH (hreg ρ hρ hA.on.regs)
                    (congrArg (fun T => Flat.heapDrop FL.stackLo T _) (hrest.chainBase (by first | exact hA.on.base | exact hA.on.base.symm))), body := hbody,
                  srel := hrest, sinv := hi.2, ainv := hi.1, out := hout, mem := resp_mapped hmap hresp }
        · exact ⟨0, _, R.envWrong.rs, Plus.single' (l := some _)
            (Cfg.FStep.envWrong ⟨_, _, _, _, _, _, _, rfl, Cfg.retFits_of_ofAbiRet hres, .inl hr⟩)⟩
  | @callIn _ _ _ _ f args ops m' u fn' fr sp' b ρ hresp hfind hva hfit hfr hsp hlo hblk hin =>
    obtain ⟨fn, hfind', rfl⟩ := findByAddr_sel hfind
    have hb := entry_eq hblk; subst hb
    rw [selFunc_params, selFunc_pflt fn (fn_facts hgs (findByAddr_mem hfind')).1.sig] at hfit
    obtain ⟨vs, hvs⟩ := argsFit_ofAbiList fn.paramTys 0 hfit
    obtain ⟨-, rfl, htypes⟩ := ofAbiList_fit fn.paramTys 0 hvs
    have hsp' : Cfg.EnvSP FL fstk sp sp' := by
      obtain ⟨h1, h2, h3⟩ := hsp; exact ⟨h1, h2, hs.envTop sp ▸ h3⟩
    rcases resp_widen hs hresp with hr | hr
    · have htop' : sp' ≤ FL.top := Nat.le_trans hsp.2.2 (Nat.le_trans (envTop_le _ _) htop)
      have hainv : ActInv FL (enter u (selFunc (O u).1 (O u).2 fn) fr sp' sp ρ (Flat.heapDrop FL.stackLo sp' (heapAfter h ops))) stk :=
        ⟨hnest.mono hsp.2.2, fun _ => ⟨hnest, htop⟩⟩
      obtain ⟨m₂, blk, hbp, hblk', hR⟩ := entry_R (csp := sp) hgs hwf (findByAddr_mem hfind') hfr hlo htop' hs hi
        hainv (resp_mapped hmap hresp) htypes hin (fun _ => rfl) rfl
      exact ⟨_, _, hR _ rfl, Plus.single' (l := some _)
        (Cfg.FStep.callIn hn hfind' hva hr hvs hsp' hfr hlo hbp hblk')⟩
    · exact ⟨0, _, R.envWrong.rs, Plus.single' (l := some _)
        (Cfg.FStep.envWrong ⟨hn, .inr (.inr ⟨u, fn, hfind', hva, Cfg.argsFit_of_ofAbiList hvs⟩), .inl hr⟩)⟩
  | @callInFault _ _ _ _ f args ops m' u fn' fr sp' hresp hfind hva hfit hfr hsp hlt =>
    obtain ⟨fn, hfind', rfl⟩ := findByAddr_sel hfind
    rw [selFunc_params, selFunc_pflt fn (fn_facts hgs (findByAddr_mem hfind')).1.sig] at hfit
    obtain ⟨vs, hvs⟩ := argsFit_ofAbiList fn.paramTys 0 hfit
    have hsp' : Cfg.EnvSP FL fstk sp sp' := by
      obtain ⟨h1, h2, h3⟩ := hsp; exact ⟨h1, h2, hs.envTop sp ▸ h3⟩
    rcases resp_widen hs hresp with hr | hr
    · exact ⟨0, _, R.fault.rs, Plus.single' (l := some _) (Cfg.FStep.callInFault hn hfind' hva hr hvs hsp' hfr hlt)⟩
    · exact ⟨0, _, R.envWrong.rs, Plus.single' (l := some _)
        (Cfg.FStep.envWrong ⟨hn, .inr (.inr ⟨u, fn, hfind', hva, Cfg.argsFit_of_ofAbiList hvs⟩), .inl hr⟩)⟩
  | exit hresp =>
    rcases resp_widen hs hresp with hr | hr
    · exact ⟨0, _, R.halted.rs, Plus.single' (l := some _) (Cfg.FStep.exit hr)⟩
    · exact ⟨0, _, R.envWrong.rs, Plus.single' (l := some _) (Cfg.FStep.envWrong hr)⟩
  | abort hresp =>
    rcases resp_widen hs hresp with hr | hr
    · exact ⟨0, _, R.halted.rs, Plus.single' (l := some _) (Cfg.FStep.abort hr)⟩
    · exact ⟨0, _, R.envWrong.rs, Plus.single' (l := some _) (Cfg.FStep.envWrong hr)⟩
  | envIdle =>
    cases hs with
    | cons hfr hrest hout =>
      cases hfr with
      | pending hA hbody hdst =>
        exact ⟨0, _, R.rs <| R.wait (.cons (.pending hA hbody hdst) hrest hout) hi hn hnest htop hmap rfl,
          Plus.single' (l := none) Cfg.FStep.envIdle⟩
  | envStep hresp =>
    cases hs with
    | cons hfr hrest hout =>
      cases hfr with
      | pending hA hbody hdst =>
        have hs' := StkRel.cons (.pending hA hbody hdst) hrest hout
        rcases resp_widen hs' hresp with hr | hr
        · exact ⟨0, _, R.rs <| R.wait hs' hi hn hnest htop (resp_mapped hmap hresp) rfl,
            Plus.single' (l := some _) (Cfg.FStep.envStep hr)⟩
        · exact ⟨0, _, R.envWrong.rs, Plus.single' (l := some _)
            (Cfg.FStep.envWrong ⟨_, _, _, _, _, _, _, rfl, hr⟩)⟩
  | @envBad _ _ _ _ ev hw =>
    refine ⟨0, _, R.envWrong.rs, Plus.single' (l := some ev) (Cfg.FStep.envWrong ?_)⟩
    match ev, hw with
    | .extRet v ops, ⟨a, r, rest, t, stk', hstk, hfits, hw⟩ =>
      subst hstk
      cases hs with
      | cons hfr hrest hout =>
        cases hfr with
        | pending hA hbody hdst =>
          have hs' := StkRel.cons (.pending hA hbody hdst) hrest hout
          obtain ⟨res, hres⟩ := ofAbiRet_of_fits hfits
          exact ⟨_, _, _, _, _, _, _, rfl, Cfg.retFits_of_ofAbiRet hres, .inl (respBad_widen hs' hw)⟩
    | .callIn f args ops _ _, ⟨hsh, hw⟩ =>
      refine ⟨hn, ?_, ?_⟩
      · rcases hsh with hnone | ⟨u, fn', hfd, hv⟩ | ⟨u, fn', hfd, hv, hfit⟩
        · rw [findByAddr_selUnits, Option.map_eq_none_iff] at hnone
          exact .inl hnone
        · obtain ⟨fn, hfd', rfl⟩ := findByAddr_sel hfd
          exact .inr (.inl ⟨u, fn, hfd', hv⟩)
        · obtain ⟨fn, hfd', rfl⟩ := findByAddr_sel hfd
          rw [selFunc_params, selFunc_pflt fn (fn_facts hgs (findByAddr_mem hfd')).1.sig] at hfit
          exact .inr (.inr ⟨u, fn, hfd', hv, argsFit_of_argsShape hfit⟩)
      rcases hw with hbad | ⟨m', hr, hnone⟩ | ⟨u, fn', m', hfd, hr, hv⟩ | ⟨u, fn', m', hfd, hr, hfit⟩
      · exact .inl (respBad_widen hs hbad)
      · rw [findByAddr_selUnits, Option.map_eq_none_iff] at hnone
        rcases resp_widen hs hr with hr' | hr'
        · exact .inr (.inl ⟨m', hr', hnone⟩)
        · exact .inl hr'
      · obtain ⟨fn, hfd', rfl⟩ := findByAddr_sel hfd
        rcases resp_widen hs hr with hr' | hr'
        · exact .inr (.inr (.inl ⟨u, fn, m', hfd', hr', hv⟩))
        · exact .inl hr'
      · obtain ⟨fn, hfd', rfl⟩ := findByAddr_sel hfd
        rcases resp_widen hs hr with hr' | hr'
        · refine .inr (.inr (.inr ⟨u, fn, m', hfd', hr', ?_⟩))
          cases hvs : Cfg.ofAbiList fn.paramTys args with
          | none => rfl
          | some vs =>
            have := (ofAbiList_fit fn.paramTys 0 hvs).1
            rw [selFunc_params, selFunc_pflt fn (fn_facts hgs (findByAddr_mem hfd')).1.sig, this] at hfit
            cases hfit
        · exact .inl hr'
    | .exit _ ops, hw => exact respBad_widen hs hw
    | .abort ops, hw => exact respBad_widen hs hw
    | .envStep ops, ⟨a, r, rest, t, stk', hstk, hw⟩ =>
      subst hstk
      cases hs with
      | cons hfr hrest hout =>
        cases hfr with
        | pending hA hbody hdst =>
          exact ⟨_, _, _, _, _, _, _, rfl, respBad_widen (.cons (.pending hA hbody hdst) hrest hout) hw⟩

/-! ### Transport along `SEq` -/

theorem sim_lift {s₀ s : Cfg.FState} (hE : SEq s₀ s) {P : Cfg.FState → Prop}
    (hP : ∀ {x y}, SEq x y → P x → P y)
    (h : SilentBad (Cfg.flatLTS gs FL) s₀ ∨ ∃ s', Star (Cfg.flatLTS gs FL) s₀ [] s' ∧ P s') :
    SilentBad (Cfg.flatLTS gs FL) s ∨ ∃ s', Star (Cfg.flatLTS gs FL) s [] s' ∧ P s' := by
  rcases h with h | ⟨s', hs, hp⟩
  · exact .inl (silentBad_sim hE h)
  · obtain ⟨u, hu, hEu⟩ := star_sim hE hs
    exact .inr ⟨u, hu, hP hEu hp⟩

theorem step_lift {s₀ s : Cfg.FState} (hE : SEq s₀ s) {t' : Mx.State} {l : Option C.Event} {i : Nat}
    (h : SilentBad (Cfg.flatLTS gs FL) s₀ ∨ ∃ i' s', RS gs O FL i' t' s' ∧
      (Plus (Cfg.flatLTS gs FL) s₀ l.toList s' ∨ (Star (Cfg.flatLTS gs FL) s₀ l.toList s' ∧ i' < i))) :
    SilentBad (Cfg.flatLTS gs FL) s ∨ ∃ i' s', RS gs O FL i' t' s' ∧
      (Plus (Cfg.flatLTS gs FL) s l.toList s' ∨ (Star (Cfg.flatLTS gs FL) s l.toList s' ∧ i' < i)) := by
  rcases h with h | ⟨i', s', ⟨s'', hE', hR⟩, hp | ⟨hs, hlt⟩⟩
  · exact .inl (silentBad_sim hE h)
  · obtain ⟨u, hu, hEu⟩ := plus_sim hE hp
    exact .inr ⟨i', u, ⟨s'', hE'.trans hEu, hR⟩, .inl hu⟩
  · obtain ⟨u, hu, hEu⟩ := star_sim hE hs
    exact .inr ⟨i', u, ⟨s'', hE'.trans hEu, hR⟩, .inr ⟨hu, hlt⟩⟩

theorem progress_lift {s₀ s : Cfg.FState} (hE : SEq s₀ s) {Q : Prop}
    (h : SilentBad (Cfg.flatLTS gs FL) s₀ ∨ (∃ s', Star (Cfg.flatLTS gs FL) s₀ [] s' ∧ (Cfg.flatLTS gs FL).Stuck s') ∨ Q) :
    SilentBad (Cfg.flatLTS gs FL) s ∨ (∃ s', Star (Cfg.flatLTS gs FL) s [] s' ∧ (Cfg.flatLTS gs FL).Stuck s') ∨ Q := by
  rcases h with h | ⟨s', hs, hst⟩ | h
  · exact .inl (silentBad_sim hE h)
  · obtain ⟨u, hu, hEu⟩ := star_sim hE hs
    exact .inr (.inl ⟨u, hu, stuck_sim hEu hst⟩)
  · exact .inr (.inr h)

/-! ### The simulation -/

theorem silentBad_of {s : Cfg.FState} (h : s = .wrong ∨ s = .envWrong) : SilentBad (Cfg.flatLTS gs FL) s := by
  rcases h with rfl | rfl
  · exact ⟨_, .refl _, .inl trivial⟩
  · exact ⟨_, .refl _, .inr trivial⟩

theorem StkRel.nil_iff {stk : List Mx.Frame} {fstk : List Cfg.FFrame} (h : StkRel gs FL stk fstk) (hs : stk = []) :
    fstk = [] := by
  subst hs; cases h; rfl

/-- The backward simulation of selection. -/
def bsim (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g) (hwf : FL.WF gs) :
    BSim (Mx.lts (selUnits O gs) FL (.windows FL)) (Cfg.flatLTS gs FL) where
  R := RS gs O FL
  final := by
    rintro i t s ⟨s₀, hE, hR⟩ hf
    refine sim_lift hE (fun h => h.final) ?_
    cases hR with
    | wrong => exact .inl (silentBad_of (.inl rfl))
    | envWrong => exact .inl (silentBad_of (.inr rfl))
    | fault => exact hf.elim
    | halted => exact .inr ⟨_, .refl _, trivial⟩
    | trapped => exact hf.elim
    | wait hs _ _ _ _ _ _ =>
      cases hs with
      | nil => exact .inr ⟨_, .refl _, trivial⟩
      | cons => exact hf.elim
    | run => exact hf.elim
    | entry => exact hf.elim
  ub := by
    rintro i t s ⟨s₀, hE, hR⟩ hu
    refine silentBad_sim hE ?_
    cases hR with
    | wrong => exact silentBad_of (.inl rfl)
    | envWrong => exact silentBad_of (.inr rfl)
    | _ => exact hu.elim
  envBad := by
    rintro i t s ⟨s₀, hE, hR⟩ hu
    refine silentBad_sim hE ?_
    cases hR with
    | wrong => exact silentBad_of (.inl rfl)
    | envWrong => exact silentBad_of (.inr rfl)
    | _ => exact hu.elim
  trap := by
    rintro i t s ⟨s₀, hE, hR⟩ ht
    refine sim_lift hE (fun h => h.trap) ?_
    cases hR with
    | wrong => exact .inl (silentBad_of (.inl rfl))
    | envWrong => exact .inl (silentBad_of (.inr rfl))
    | trapped => exact .inr ⟨_, .refl _, trivial⟩
    | _ => exact ht.elim
  progress := by
    rintro i t s ⟨s₀, hE, hR⟩ hf
    refine progress_lift hE ?_
    cases hR with
    | wrong => exact .inl (silentBad_of (.inl rfl))
    | envWrong => exact .inl (silentBad_of (.inr rfl))
    | fault => exact .inr (.inr (.inl trivial))
    | halted => exact (hf trivial).elim
    | trapped => exact .inr (.inr (.inr (.inl trivial)))
    | wait => exact .inr (.inr (.inr (.inr ⟨_, _, Step.exit (s := 0) ⟨_, _, scribble_refl, .nil, scribble_refl⟩⟩)))
    | run hB hc hp hex =>
      rcases run_cases hgs hwf hB hc hp hex with hbad | ⟨⟨l, t', hst⟩, -⟩
      · exact .inl hbad
      · exact .inr (.inr (.inr (.inr ⟨l, t', hst⟩)))
    | entry hex hfn hblk hpar hsb hB hna =>
      obtain ⟨⟨l, t', hst⟩, -⟩ := entry_cases hex hfn hblk hpar hsb hB hna
      exact .inr (.inr (.inr (.inr ⟨l, t', hst⟩)))
  step := by
    rintro i t s l t' ⟨s₀, hE, hR⟩ hst
    refine step_lift hE ?_
    cases hR with
    | wrong => exact .inl (silentBad_of (.inl rfl))
    | envWrong => exact .inl (silentBad_of (.inr rfl))
    | fault => cases hst
    | halted => cases hst
    | trapped => cases hst
    | wait hs hi hn hnest htop hmap hh =>
      subst hh
      obtain ⟨i', s', hR', hp⟩ := wait_step hgs hwf hs hi hn hnest htop hmap hst
      exact .inr ⟨i', s', hR', .inl hp⟩
    | run hB hc hp hex =>
      rcases run_cases hgs hwf hB hc hp hex with hbad | ⟨-, hm⟩
      · exact .inl hbad
      · exact .inr (hm l t' hst)
    | entry hex hfn hblk hpar hsb hB hna =>
      obtain ⟨-, hm⟩ := entry_cases hex hfn hblk hpar hsb hB hna
      exact .inr (hm l t' hst)

end

/-- **Instruction selection is correct, each unit with its own optional
rules**: for units that pass `Cfg.check` and `ShapeExtra.check`, a
well-formed layout, and an initial memory that maps the stack
(`Bridge.InitRel`'s `stackMapped`), the list obtained by selecting each
unit `u` with the optional rules and compare-and-branch mode `O u`
refines the flat `Cfg` semantics. -/
theorem correct_units (O : Nat → List Rules.Rule × Bool) {gs : List Cfg.Unit} {FL : FlatLayout} {f₀ : FMem}
    (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g)
    (hwf : FL.WF gs) (hmap : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome) :
    Refines (Mx.lts (selUnits O gs) FL (.windows FL)) (Mx.init FL f₀) (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀) :=
  (bsim (O := O) hgs hwf).refines (i := 0)
    (R.wait .nil trivial (fun _ _ _ _ _ h => by cases h) trivial (Nat.le_refl _) hmap rfl).rs

/-- Selecting each unit of `ps` with its own optional rules and mode is
`selUnits` with the rules and mode looked up by unit index. -/
theorem map_pairs_eq_selUnits (ps : List ((List Rules.Rule × Bool) × Cfg.Unit)) :
    ps.map (fun p => selectWith p.1.1 p.1.2 p.2) = selUnits (fun u => (ps[u]?.map (·.1)).getD ([], false)) (ps.map (·.2)) := by
  apply List.ext_getElem
  · simp [selUnits]
  · intro n h₁ h₂
    simp [selUnits, List.getElem?_eq_getElem (List.length_map _ ▸ h₁ : n < ps.length)]

/-- **Instruction selection is correct, each unit with its own optional
rules** (milestone 8: units of one link compiled at different
optimisation levels): each unit of `ps` is selected with the rules it is
paired with, in the compare-and-branch mode it is paired with. Each rule
carries its own proofs (`Rules.Rule`), so there is no hypothesis on the
rules. -/
theorem correct_pairs (ps : List ((List Rules.Rule × Bool) × Cfg.Unit)) {FL : FlatLayout} {f₀ : FMem}
    (hgs : ∀ p ∈ ps, Cfg.Ok p.2 ∧ ShapeExtra p.2)
    (hwf : FL.WF (ps.map (·.2))) (hmap : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome) :
    Refines (Mx.lts (ps.map fun p => selectWith p.1.1 p.1.2 p.2) FL (.windows FL)) (Mx.init FL f₀)
      (Cfg.flatLTS (ps.map (·.2)) FL) (Cfg.flatInit FL f₀) := by
  rw [map_pairs_eq_selUnits]
  refine correct_units _ ?_ hwf hmap
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
  exact hgs p hp

/-- **Instruction selection is correct as the pipeline runs it**: each
unit of `ps` selected by `selectFor` of the options it is paired with
(`rulesFor`: no optional rules at `-O0`, `Rules.opt` otherwise; and
`cmpBrFor`: compare-and-branch off at `-O0`, on otherwise). -/
theorem correct_per (ps : List (Compile.Opts × Cfg.Unit)) {FL : FlatLayout} {f₀ : FMem}
    (hgs : ∀ p ∈ ps, Cfg.Ok p.2 ∧ ShapeExtra p.2)
    (hwf : FL.WF (ps.map (·.2))) (hmap : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome) :
    Refines (Mx.lts (ps.map fun p => selectFor p.1 p.2) FL (.windows FL)) (Mx.init FL f₀)
      (Cfg.flatLTS (ps.map (·.2)) FL) (Cfg.flatInit FL f₀) := by
  have e₁ : (ps.map fun p => ((rulesFor p.1, cmpBrFor p.1), p.2)).map (·.2) = ps.map (·.2) := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (ps.map fun p => ((rulesFor p.1, cmpBrFor p.1), p.2)).map (fun p => selectWith p.1.1 p.1.2 p.2) =
      ps.map fun p => selectFor p.1 p.2 := by
    simp [List.map_map, Function.comp_def, selectFor]
  have h := correct_pairs (ps.map fun p => ((rulesFor p.1, cmpBrFor p.1), p.2)) (FL := FL) (f₀ := f₀)
    (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq; exact hgs p hp) (e₁ ▸ hwf) hmap
  rw [e₁, e₂] at h
  exact h

/-- **Instruction selection is correct, for any optional rules**: for
units that pass `Cfg.check` and `ShapeExtra.check`, a well-formed layout,
and an initial memory that maps the stack (`Bridge.InitRel`'s
`stackMapped`), the units selected with optional rules `opt` in
compare-and-branch mode `cb` refine the flat `Cfg` semantics. Each rule carries its own proofs (`Rules.Rule`), so
there is no hypothesis on `opt`.

Floating code is covered (#692, S3a): the float rules are proved at the
tile level (`RuleSound`, through `exprTile` and `selInstr_flat`), and the
simulation carries floating values in temporaries, block parameters and
edge arguments, and, of class SSE (`Cfg.FVal.abi`, `Mx.abiOf`), as
parameters, call arguments and results and returned values. The one place a float rule's code goes wrong
(`.wrong`) is `ftoi` (never to `_Bool`, which is `ftruth`) whose
truncated value is out of range, or of a NaN
or an infinity, and there the flat step has no value either: the C
source is undefined (C17 6.3.1.4p1, 4p2), so refinement asks nothing of
it (`ftoi_sound`). -/
theorem correct_with (opt : List Rules.Rule) (cb : Bool) {gs : List Cfg.Unit} {FL : FlatLayout} {f₀ : FMem}
    (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g)
    (hwf : FL.WF gs) (hmap : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome) :
    Refines (Mx.lts (gs.map (selectWith opt cb)) FL (.windows FL)) (Mx.init FL f₀) (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀) := by
  rw [← selUnits_const]
  exact correct_units (fun _ => (opt, cb)) hgs hwf hmap

/-- **Instruction selection is correct**: `correct_with` for the
selector with the optional rules `Rules.opt` and compare-and-branch
mode on (`select`), which the
compiler runs on a unit at every level but `-O0` (`selectFor`); the
compiler's own chain uses `correct_units`, each unit with its own
level's rules. -/
theorem correct {gs : List Cfg.Unit} {FL : FlatLayout} {f₀ : FMem} (hgs : ∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g)
    (hwf : FL.WF gs) (hmap : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome) :
    Refines (Mx.lts (gs.map select) FL (.windows FL)) (Mx.init FL f₀) (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀) :=
  correct_with Rules.opt true hgs hwf hmap

end VerifiedCC.Backend.X64.Select
