/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Alloc.Rel

/-!
# The pieces of the renaming's steps

docs/design/SSA.md, section 5.5 (A3): the related states after a call
(`sr_call`, `sr_ext`), after a return into a suspended activation
(`resultIn_back`, `resultIn_fwd`, `runRel_resume`) and after an edge
(`edge_back`).
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

variable {S : Func → VReg → VReg}

theorem regs_uses {a' a : Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {code' : List Mx.Instr}
    {term' : Mx.Term} (hrun : RunRel S a' code' term' a (i :: is) term) :
    ∀ v ∈ i.uses, a'.regs (S a.fn v) = a.regs v :=
  fun v hv => hrun.regs v (mem_liveBefore_uses hv)

theorem regs_term {a' a : Act} {term : Mx.Term} {code' : List Mx.Instr} {term' : Mx.Term}
    (hrun : RunRel S a' code' term' a [] term) : ∀ v ∈ term.uses, a'.regs (S a.fn v) = a.regs v :=
  fun v hv => hrun.regs v (mem_liveOut_uses hv)

theorem regs_args {a' a : Act} {f : SymRef} {args : List Arg} {ret : Option (Bits × Bool × Option VReg)} {is : List Mx.Instr}
    {term : Mx.Term} {code' : List Mx.Instr} {term' : Mx.Term}
    (hrun : RunRel S a' code' term' a (.call f args ret :: is) term) :
    abiArgs a'.regs (args.map (Arg.rename (S a.fn))) = abiArgs a.regs args :=
  abiArgs_rename args fun x hx => regs_uses hrun x.reg (List.mem_map_of_mem hx)

theorem regs_argsInd {a' a : Act} {g : VReg} {args : List Arg} {ret : Option (Bits × Bool × Option VReg)} {is : List Mx.Instr}
    {term : Mx.Term} {code' : List Mx.Instr} {term' : Mx.Term}
    (hrun : RunRel S a' code' term' a (.callInd g args ret :: is) term) :
    abiArgs a'.regs (args.map (Arg.rename (S a.fn))) = abiArgs a.regs args :=
  abiArgs_rename args fun x hx => regs_uses hrun x.reg (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))

/-- The suspended caller after a call instruction. -/
theorem susp_call {a' a : Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {code' : List Mx.Instr}
    {term' : Mx.Term} {ret : Option (Bits × Bool × Option VReg)} (hrun : RunRel S a' code' term' a (i :: is) term)
    (hdefs : i.defs = (ret.bind (·.2.2)).toList) (hcopy : i.copy = none) :
    SuspRel S a' (ret.map fun p => (p.1, p.2.1, p.2.2.map (S a.fn))) (is.map (Mx.Instr.rename (S a.fn))) term' a ret is term := by
  obtain ⟨l, b, pre, hb, hbody, hterm⟩ := hrun.pos
  exact ⟨hrun.same, hrun.fn, rfl, rfl, hrun.eterm, ⟨l, b, pre, i, hb, hbody, hterm, hdefs, hcopy⟩,
    fun v hv hd => hrun.regs v (mem_liveBefore_after hv (hdefs ▸ hd))⟩

/-- The related states entering a callee. -/
theorem sr_call {a' a : Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {code' : List Mx.Instr}
    {term' : Mx.Term} {ret : Option (Bits × Bool × Option VReg)} {stk' stk : List Frame} {m : FMem}
    (hrun : RunRel S a' code' term' a (i :: is) term) (hstk : StkRel S stk' stk)
    (hdefs : i.defs = (ret.bind (·.2.2)).toList) (hcopy : i.copy = none)
    {u : Nat} {fn : Func} {fr : Bridge.FrameLayout} {b : Block} (hb : fn.block fn.entry = some b) (ρ' : Regs) (n : Nat) :
    SR S (.run (enter u (renF S fn) fr (frameBase a'.sp) 0 ρ' a'.heap) (b.rename (S fn)).body (b.rename (S fn)).term
        (.internal { a' with vaOut := n } (ret.map fun p => (p.1, p.2.1, p.2.2.map (S a.fn))) (is.map (Mx.Instr.rename (S a.fn))) term' :: stk') m)
      (.run (enter u fn fr (frameBase a.sp) 0 (fun v => ρ' (S fn v)) a.heap) b.body b.term
        (.internal { a with vaOut := n } ret is term :: stk) m) := by
  refine .run ⟨Same.ofFn rfl rfl (by simp [enter, hrun.same.sp]) rfl rfl (by simp [enter, hrun.same.heap]) rfl
    (by simp [enter, hrun.same.sp]) rfl, rfl,
    ⟨fn.entry, b, [], hb, rfl, rfl⟩, rfl, rfl, fun v _ => rfl⟩
    (.cons (.internal (susp_call (hrun.withVa n) hdefs hcopy)) hstk)

/-- The related states at a call to a function outside the units. -/
theorem sr_ext {a' a : Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {code' : List Mx.Instr}
    {term' : Mx.Term} {ret : Option (Bits × Bool × Option VReg)} {stk' stk : List Frame} {m : FMem}
    (hrun : RunRel S a' code' term' a (i :: is) term) (hstk : StkRel S stk' stk)
    (hdefs : i.defs = (ret.bind (·.2.2)).toList) (hcopy : i.copy = none) :
    SR S (.wait (.pending a' (ret.map fun p => (p.1, p.2.1, p.2.2.map (S a.fn))) (is.map (Mx.Instr.rename (S a.fn))) term' :: stk')
        m a'.sp a'.heap) (.wait (.pending a ret is term :: stk) m a.sp a.heap) := by
  rw [hrun.same.sp, hrun.same.heap]
  exact .wait (.cons (.pending (susp_call hrun hdefs hcopy)) hstk)

/-! ### Returns -/

/-- A result written in the renamed caller is one written in the original. -/
theorem resultIn_back (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {c' c : Act} {ret' ret : Option (Bits × Bool × Option VReg)}
    {is' is : List Mx.Instr} {t' t : Mx.Term} (hs : SuspRel S c' ret' is' t' c ret is t) {ρ' : Regs}
    {v : Option C.AbiVal} (h : ResultIn c'.regs ρ' ret' v) :
    ∃ ρ, ResultIn c.regs ρ ret v ∧ ∀ x ∈ liveBefore c.fn (liveIn c.fn) is t, ρ' (S c.fn x) = ρ x := by
  obtain ⟨l, b, pre, i, hb, hbody, hterm, hdefs, hcopy⟩ := hs.pos
  rw [hs.eret] at h
  match ret, h with
  | none, h =>
    cases h
    exact ⟨c.regs, rfl, fun x hx => hs.regs x hx (by simp)⟩
  | some (w, _, none), h =>
    cases h
    exact ⟨c.regs, rfl, fun x hx => hs.regs x hx (by simp)⟩
  | some (w, _, some r), h =>
    obtain ⟨y, rfl, hy⟩ := h
    refine ⟨c.regs.set r y, ⟨y, rfl, hy⟩, fun x hx => ?_⟩
    by_cases hxr : x = r
    · subst hxr; simp [Regs.set]
    · have hne : S c.fn r ≠ S c.fn x := by
        refine (hS c.fn).defs l b hb pre i is hbody r (by simp [hdefs]) x (.inl (hterm ▸ hx)) hxr ?_
        rw [hcopy]; simp
      simp only [Regs.set, Ne.symm hne, ↓reduceIte, hxr]
      exact hs.regs x hx (by simpa using hxr)

/-- A result written in the original caller can be written in the renamed one. -/
theorem resultIn_fwd {c' c : Act} {ret' ret : Option (Bits × Bool × Option VReg)} {is' is : List Mx.Instr} {t' t : Mx.Term}
    (hs : SuspRel S c' ret' is' t' c ret is t) {ρ : Regs} {v : Option C.AbiVal} (h : ResultIn c.regs ρ ret v) :
    ∃ ρ', ResultIn c'.regs ρ' ret' v := by
  rw [hs.eret]
  match ret, h with
  | none, _ => exact ⟨c'.regs, rfl⟩
  | some (w, _, none), _ => exact ⟨c'.regs, rfl⟩
  | some (w, _, some r), h =>
    obtain ⟨y, _, hy⟩ := h
    exact ⟨c'.regs.set (S c.fn r) y, y, rfl, hy⟩

/-- The resumed activations. -/
theorem runRel_resume {c' c : Act} {ret' ret : Option (Bits × Bool × Option VReg)} {is' is : List Mx.Instr} {t' t : Mx.Term}
    (hs : SuspRel S c' ret' is' t' c ret is t) {ρ' ρ : Regs} (h' h : Bridge.Flat.Heap) (hh : h' = h)
    (hr : ∀ x ∈ liveBefore c.fn (liveIn c.fn) is t, ρ' (S c.fn x) = ρ x) :
    RunRel S { c' with regs := ρ', heap := h' } is' t' { c with regs := ρ, heap := h } is t := by
  obtain ⟨l, b, pre, i, hb, hbody, hterm, _, _⟩ := hs.pos
  exact ⟨⟨hs.same.unit, hs.same.base, hs.same.frame, hs.same.outSP, hh, hs.same.slots, hs.same.sig, hs.same.va,
    hs.same.vaOut, hs.same.sp, hs.same.dyn, hs.same.tables⟩, hs.fn,
    ⟨l, b, pre ++ [i], hb, by simp [hbody], hterm⟩, hs.ecode, hs.eterm, hr⟩

/-- The value returned by the renamed callee is the original's. -/
theorem retVal_eq {a' a : Act} {v : Option (Bits × VReg)} {code' : List Mx.Instr} {term' : Mx.Term}
    (hrun : RunRel S a' code' term' a [] (.ret v)) (fl : Bool) :
    ((v.map fun p => (p.1, S a.fn p.2)).map fun (w, r) => abiOf fl w (low w (a'.regs r))) =
      v.map fun (w, r) => abiOf fl w (low w (a.regs r)) := by
  cases v with
  | none => rfl
  | some p =>
    rcases p with ⟨w, r⟩
    have := regs_term hrun r (by simp [Mx.Term.uses])
    simp [this]

/-! ### Edges -/

theorem takeEdge_some {a : Act} {e : Edge} {ρ : Regs} {b : Block} (h : takeEdge a e = some (ρ, b)) :
    a.fn.block e.target = some b ∧ b.params.length = e.args.length ∧
      ρ = assignParams a.regs b.params.reverse (e.args.map a.regs).reverse := by
  unfold takeEdge at h
  cases hb : a.fn.block e.target with
  | none => rw [hb] at h; cases h
  | some b₀ =>
    rw [hb] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h; exact ⟨rfl, by assumption, rfl⟩
    · cases h

/-- A renamed edge taken is the original edge taken, to related states. -/
theorem edge_back (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {a' a : Act} {term : Mx.Term}
    {code' : List Mx.Instr} {term' : Mx.Term} (hrun : RunRel S a' code' term' a [] term) {e : Edge}
    (he : e ∈ term.edges) {ρ' : Regs} {b' : Block} (h : takeEdge a' (e.rename (S a.fn)) = some (ρ', b')) :
    ∃ ρ b, takeEdge a e = some (ρ, b) ∧ RunRel S { a' with regs := ρ' } b'.body b'.term { a with regs := ρ } b.body b.term := by
  have hu : ∀ v ∈ e.args, a'.regs (S a.fn v) = a.regs v := fun v hv =>
    regs_term hrun v (by
      cases term <;> simp_all [Mx.Term.edges, Mx.Term.uses]
      rcases he with rfl | rfl <;> simp [hv])
  rw [takeEdge_rename hrun.fn e hu] at h
  cases ht : takeEdge a e with
  | none => rw [ht] at h; cases h
  | some p =>
    rcases p with ⟨ρ, b⟩
    rw [ht] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hblk, hlen, rfl⟩ := takeEdge_some ht
    refine ⟨_, b, rfl, ⟨hrun.same.with _ _, hrun.fn, ⟨e.target, b, [], hblk, rfl, rfl⟩, rfl, rfl, ?_⟩⟩
    intro v hv
    have hv' := liveIn_fix hblk v hv
    have := edge_regs (hS a.fn) hblk (e.args.map a.regs) (by simpa using hlen)
      (fun v hv hnp => hrun.regs v (mem_liveOut_edge he hv (by rwa [paramsOf_eq hblk]))) v hv'
    simpa [List.map_reverse] using this

theorem edge_fwd {a' a : Act} {term : Mx.Term} {code' : List Mx.Instr} {term' : Mx.Term}
    (hrun : RunRel S a' code' term' a [] term) {e : Edge} (he : e ∈ term.edges) {ρ : Regs} {b : Block}
    (h : takeEdge a e = some (ρ, b)) : ∃ ρ' b', takeEdge a' (e.rename (S a.fn)) = some (ρ', b') := by
  have hu : ∀ v ∈ e.args, a'.regs (S a.fn v) = a.regs v := fun v hv =>
    regs_term hrun v (by
      cases term <;> simp_all [Mx.Term.edges, Mx.Term.uses]
      rcases he with rfl | rfl <;> simp [hv])
  rw [takeEdge_rename hrun.fn e hu, h]
  exact ⟨_, _, rfl⟩

/-! ### The dynamic stack (docs/design/VLA.md section 4.5) -/

/-- The size of a renamed dynamic allocation is the original's. -/
theorem dynBytes_rel {a' a : Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {code' : List Mx.Instr}
    {term' : Mx.Term} (hrun : RunRel S a' code' term' a (i :: is) term) {n : VReg} (hn : i.dynSizeReg = some n) :
    dynBytes a' (S a.fn n) = dynBytes a n := by
  unfold dynBytes; rw [regs_uses hrun n (Instr.dynSizeReg_uses hn)]

end VerifiedCC.Proof.Alloc
