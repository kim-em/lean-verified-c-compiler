/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimMem

/-!
# Conditional branches

* **An edge's code run from its start** (`edge_reach`): the moves and
  the jump reach the target block's first body position, matching the
  source's state after the edge (as `simAt_jmp_body`, wherever the code
  is placed: a `jmp`'s code, or a trampoline).
* **`br`** (`simAt_br_body`): the branch sequence selects the taken edge's
  label; an edge without arguments jumps to its block, one with
  arguments to its trampoline, which runs the edge (`TrampPlaced`: the
  trampolines are placed where their labels resolve, as the link places
  them; a hypothesis with `TermInv`'s `labels`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

theorem edge_vregs {t : Mx.Term} {e : Mx.Edge} (he : e ∈ t.edges) {v : Mx.VReg} (hv : v ∈ e.args) :
    v ∈ t.vregs := by
  cases t with
  | jmp e' => simp [Mx.Term.edges] at he; subst he; simpa [Mx.Term.vregs, Mx.Edge.vregs] using hv
  | br w c a b t f =>
    simp [Mx.Term.edges] at he
    rcases he with rfl | rfl <;> simp [Mx.Term.vregs, Mx.Edge.vregs, hv]
  | ret | trap => simp [Mx.Term.edges] at he

/-- **An edge's code, run from its start.** -/
theorem edge_reach {E : ECtx} (hP : Placed E) (hI : TermInv E) {s : MachineState} {ctl : List Open.Ctl}
    {h : Open.Heap} {a : Mx.Act} {e : Mx.Edge} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label}
    {b : Mx.Block} {j : Nat} (hpc : s.pc = E.addr j) (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (he : e ∈ b.term.edges)
    (hsp : (s.data.regs.get64 .rsp).toNat = a.sp) (hhomes : ActHomes E a s.data.regs.get64 s.data.dmem)
    (hrest : Rest E s.data.dmem a (callerView E a s.data.regs.get64 s.data.dmem) stk ctl)
    (hpl : PlacedAt E.I.base j (sized ((ectxOf E a.unit (fidx E a) a.fn).edge e)))
    (hrun : ORunnable E.I ctl j (sized ((ectxOf E a.unit (fidx E a) a.fn).edge e)))
    (hms : MemShape E.I s.data.dmem) :
    ∃ ρ b', Mx.takeEdge a e = some (ρ, b') ∧
      OReachIn E.I E.X.volRanges ctl h (fun t => Match E (.run t ctl h) (.run { a with regs := ρ } b'.body b'.term stk m))
        ((ectxOf E a.unit (fidx E a) a.fn).edge e).length s := by
  have hmatch : Match E (.run ⟨s.data, E.addr (E.pl.body a.unit (fidx E a) l b.body.length)⟩ ctl h)
      (.run a [] b.term stk m) :=
    ⟨hhp, hdf, hMA, l, b, b.body.length, hb, by simp, rfl, Nat.le_refl _, .inl ⟨rfl, hsp, hhomes, hrest⟩⟩
  have hok := hrest.frameOK
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  obtain ⟨hFr, hbase⟩ := hI.frame _ ctl h a [] b.term stk m hmatch hms hsp
  obtain ⟨b', hb', hlen, hnd⟩ := hI.edges a.unit un a.fn l b e hu hfm hb he
  have hbm := block_mem hb
  have hbm' := block_mem hb'
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcfr : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  have hco : c.o = E.opts a.unit := by rw [← hcdef]; rfl
  have hcfi : c.fi = fidx E a := by rw [← hcdef]; rfl
  have hcpar : c.params e.target = b'.params := by
    rw [← hcdef]; simp only [ectxOf, sctxOf, SCtx.ofFunc, block_lookup _ _ _ hb']; rfl
  rw [edge_eq, sized_append] at hpl hrun
  have hplj := hpl
  have hrunj := hrun
  generalize hXdef : c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)] = X at hplj hrunj
  have hXI : AllI X := hXdef ▸ allI_edgePre c e _
  have hS : Spans E.I.base (E.I.base.exe.addrOf j) (sized X) :=
    spans_of_allI hP.good hXI hplj.append.1 hrunj.append.1
  have hjmp : (sized [jmpR .r11]) = [⟨jmpR .r11, dirSize (jmpR .r11)⟩] := rfl
  rw [hjmp] at hplj hrunj
  obtain ⟨hkj, hcj⟩ := jump_at (i := _) hP.good rfl hplj hrunj
  have hjex : E.I.base.canExec ⟨E.I.base.exe.addrOf (j + (sized X).length),
      E.I.base.exe.addrOf (j + (sized X).length) + .ofNat (dirSize (jmpR .r11))⟩ := by
    have := hkj.at_.exec
    rwa [← addrOf_succ_eq hcj] at this
  -- the source's step
  let xs := e.args.map a.regs
  let ρ := Mx.assignParams a.regs b'.params.reverse xs.reverse
  have htake : Mx.takeEdge a e = some (ρ, b') := by
    unfold Mx.takeEdge; rw [hb']; simp [hlen, ρ, xs]
  -- the edge's sequence
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hrest.frameOK)
  have hlenz : ((c.params e.target).zip e.args).length = e.args.length := by
    rw [hcpar, List.length_zip, hlen, Nat.min_self]
  have hmemz : ∀ q ∈ (c.params e.target).zip e.args, q.1 ∈ b'.params ∧ q.2 ∈ e.args := by
    intro q hq; obtain ⟨q1, q2⟩ := q; rw [hcpar] at hq; exact List.of_mem_zip hq
  have hargv : ∀ v ∈ e.args, v ∈ a.fn.vregs := fun v hv =>
    vreg_of_term hbm (edge_vregs he hv)
  have hparv : ∀ v ∈ b'.params, v ∈ a.fn.vregs := fun v hv => vreg_of_param hbm' hv
  have hw := seq_edge (I := E.I.base) (F := fun _ => False) (Av := SpanAvoid E.X.volRanges) (c := c) (e := e)
    (xs := xs) (P0 := E.I.base.exe.addrOf (j + (sized X).length))
    (J := fun t => ∃ d, EdgePost c.toFCtx s.data d ((c.params e.target).zip e.args) xs ∧
      t = ⟨{ d with regs := d.regs.set64 .r11 (@Kraken.label! E.I.base.exe.labels (blockLabel c.o c.fi e.target)).toBitVec },
        @Kraken.label! E.I.base.exe.labels (blockLabel c.o c.fi e.target)⟩)
    (by rw [hXdef]; exact hS) hjex
    (by simp [xs, hlenz])
    (fun i hi hi' => by
      rw [List.getElem_zip]
      simp only [xs, List.getElem_map]
      rw [hcfr, homeVal_iff, hsp]
      exact hhomes _ (hargv _ (List.getElem_mem _)))
    (fun q hq => ⟨homeAbove_of_safe (c := c.toFCtx) (f := a.fn) (by rw [hcfr]; rfl) (by rw [hcfr]; exact hsafe)
        (hparv _ (hmemz q hq).1),
      homeAbove_of_safe (c := c.toFCtx) (f := a.fn) (by rw [hcfr]; rfl) (by rw [hcfr]; exact hsafe)
        (hargv _ (hmemz q hq).2)⟩)
    (by
      have := locs_nodup (hP.valid.of hrest.frameOK) ((c.params e.target).zip e.args)
        (by rw [hcpar, List.map_fst_zip (by omega)]; exact hnd) (fun q hq => hparv _ (hmemz q hq).1)
      rw [hcfr]; exact this)
    (by rw [hcfr]; exact edge_fits (c := fctx E a) (f := a.fn) rfl hbm he (c.params e.target))
    (by rw [hcfr]; exact hFr) (by rw [hcfr]; exact frameAv_at hP hrest.frameOK hsp)
    (fun d hd => ⟨d, hd, rfl⟩)
  rw [hXdef] at hw
  have hlenE : (sized X).length + 1 = (c.edge e).length := by
    rw [← hXdef, edge_eq, sized_length]; simp
  rw [← hlenE]
  refine ⟨ρ, b', htake, (oreach_of_seqJumpA hP.good (sized X) ⟨jmpR .r11, dirSize (jmpR .r11)⟩ rfl j s
    hplj hrunj hpc hw).mono ?_ (Nat.le_refl _)⟩
  rintro t ⟨d, hd, rfl⟩
  rw [hcfr] at hd
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := hd
  have hfrr : (fctx E a).fr = Frame.ofFunc a.fn (E.al a.fn) := rfl
  have L := ofFunc_layout a.fn (E.al a.fn)
  have hsz : a.frame.size = (fctx E a).fr.size := by rw [hfr, frameOf_size]; rfl
  have hspd : a.sp = a.base - a.frame.size := hrest.frameOK.sp
  have hfits := edge_fits (c := fctx E a) (f := a.fn) rfl hbm he (c.params e.target)
  rw [hlenz] at hfits
  have hsb8 := spill_below_ret (f := a.fn) (a := E.al a.fn) 0
  rw [hsp] at hd4
  have hkeep : ∀ x, ¬ (a.sp ≤ x ∧ x + (fctx E a).fr.spillBase < a.base) → byte d.dmem x = byte s.data.dmem x := by
    intro x hx
    apply hd4
    · rw [hlenz]; rw [hfrr] at hx hfits hsz ⊢; rw [L.edgeBase] at hfits ⊢; omega
    · intro q hq k hk
      have hq1 := hparv _ (hmemz q hq).1
      have hk' := spill_lt (a := E.al a.fn) hq1 hk
      have := spill_in hk'
      rw [hfrr] at hx hsz ⊢; rw [spillOff_eq]; omega
  have hMA' : MemAgree E h (Mx.accReserved E.FL ({ a with regs := ρ } : Mx.Act) stk)
      d.dmem m := by
    refine hMA.mono fun x hx => ?_
    have hr : a.reserved x = false := hhp.res_false hx
    rw [hkeep x (fun hh => by rw [reserved_low hrest.frameOK hhp.va0 hh.1 hh.2] at hr; exact absurd hr (by simp))]
    exact hMA x hx
  have hpr := assignParams_rev a.regs b'.params xs hnd (by simp [xs, hlen])
  refine ⟨hhp.regs _, hd1.trans hdf, hMA', e.target, b', 0, hb', by simp, rfl, Nat.zero_le _, .inl ⟨?_, ?_, ?_, ?_⟩⟩
  · show @Kraken.label! E.I.base.exe.labels (blockLabel c.o c.fi e.target) = _
    rw [hco, hcfi]
    exact Kraken.Labels.label!_of_label? (hI.labels _ _ _ _ _ _ hu hf hb')
  · show ((d.regs.set64 .r11 _).get64 .rsp).toNat = a.sp
    rw [get64_set64_other _ (show Reg64.rsp ≠ Reg64.r11 by decide), hd2]; exact hsp
  · intro v hv
    refine homeIn_congr (ρ := d.regs.get64) (M := d.dmem) (fun S hS => ?_) (fun _ _ _ _ => rfl) ?_
    · have hns := hsafe v hv S hS
      exact get64_set64_other _ (fun e' => hns (by rw [e']; simp [scratch])) _
    show HomeIn (fctx E a) d.regs.get64 d.dmem a.sp v (ρ v)
    have key : HomeVal (fctx E a) d v (ρ v) := by
      by_cases hvp : v ∈ b'.params
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvp
        have hxi : i < xs.length := by simp [xs]; omega
        show HomeVal _ _ _ (Mx.assignParams a.regs b'.params.reverse xs.reverse _)
        rw [hpr.1 i hi hxi]
        have := hd6 i (by rw [hlenz]; omega) hxi
        simpa [List.getElem_zip, hcpar] using this
      · show HomeVal _ _ _ (Mx.assignParams a.regs b'.params.reverse xs.reverse _)
        rw [hpr.2 v hvp]
        refine hd5 v (a.regs v)
          (homeAbove_of_safe (c := fctx E a) (f := a.fn) rfl hsafe hv) (fun q hq heq => ?_)
          (by rw [homeVal_iff, hsp]; exact hhomes v hv)
        have hq1 := (hmemz q hq).1
        have := (hP.valid.of hrest.frameOK).inj v hv q.1 (hparv _ hq1) heq
        subst this
        exact hvp hq1
    rw [homeVal_iff, hd2, hsp] at key; exact key
  · apply Rest.withRegs ρ
    refine hrest.step hP.valid (fun y hy => hkeep y (by rw [hfrr]; omega)) (fun y hy => hkeep y ?_) (fun r hr hn => ?_)
    · obtain ⟨r, o, ho, h1, h2⟩ := hy
      have := save_at ho
      rw [hfrr] at ho ⊢; omega
    have hns := allocatable_not_scratch hr
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hns
    show (d.regs.set64 .r11 _).get64 r = _
    rw [get64_set64_other _ hns.2.2.2.2.1]
    exact hd3 r hns.1 hns.2.2.2.2.1 (fun q hq e' =>
      saved_of_home hP.valid hrest.frameOK (hparv _ (hmemz q hq).1) e' hn)

/-! ## Runs through a jump into more code -/

theorem ev_of_seqJump_then {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap}
    {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop} {s₀ : σ}
    {R : List (Nat × Nat)} {J Q : MachineState → Prop} {k : Nat} (hq : ∀ {l}, QuietIn R l → LblBy EM l [])
    (hG : ExeGood I.base)
    (c0 : Kraken.Sized Directive) {i0 : _root_.Instr} (hi0 : c0.directive = .instr i0)
    (rest : List (Kraken.Sized Directive)) (c : Kraken.Sized Directive) {i : _root_.Instr} (hi : c.directive = .instr i)
    (j : Nat) (s : MachineState) (hP : PlacedAt I.base j (c0 :: rest ++ [c]))
    (hR : ORunnable I ctl j (c0 :: rest ++ [c])) (hpc : s.pc = I.base.exe.addrOf j)
    (hw : SeqWpA I.base (fun _ => False) (SpanAvoid R)
      (JumpWpA I.base (fun _ => False) (SpanAvoid R) (I.base.exe.addrOf (j + 1 + rest.length)) c J)
      (I.base.exe.addrOf j) (c0 :: rest) s.data)
    (hK : ∀ t, J t → OReachIn I R ctl h Q k t)
    (hQ : ∀ t, Q t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') :
    ∃ n, Ev EM (Open.lts I) S M s₀ n (.run s ctl h) := by
  rw [List.cons_append] at hP hR
  obtain ⟨hc0, hP'⟩ := hP.cons
  obtain ⟨hk0, hR'⟩ := hR.cons
  have hk : OInstrAt I ctl j i0 := by
    rcases hk0 with ⟨i', hi', hk⟩ | hz
    · rw [hi0] at hi'; cases hi'; exact hk
    · have := hG.instrSized c0 (List.mem_of_getElem? hc0) i0 hi0; omega
  have hnext := addrOf_succ_eq hc0
  simp only [SeqWpA, Step1A] at hw
  rw [hnext] at hw
  refine ⟨_, ev_of_osteps hq (n := rest.length + 1 + k) hQ
    (OStepsIn.instrA (h := h) (P := OReachIn I R ctl h Q (rest.length + 1 + k)) (F := fun _ => False) hG hk hpc
      (fun f hf => hf.elim) ?_)⟩
  rw [← hi0, hpc]
  exact WpA.mono (fun t ht => (oreach_of_seqJumpA hG rest c hi (j + 1) t hP' hR' ht.1 ht.2).trans hK) hw

/-! ## `br` -/

/-- **The trampolines are placed where their labels resolve**: the
trampoline of an edge with arguments of the branch ending block `l`
(numbered from twice the number of blocks before `l`) holds the edge's
code, placed and runnable (the link's placement of emission's code, as
`TermInv.labels`; a hypothesis). -/
def TrampPlaced (E : ECtx) : Prop :=
  ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func) (l : IR.Label) (b : Mx.Block) (w : Bits) (cc : Mx.Cond)
    (x : Mx.VReg) (y : Mx.Opnd) (t fl : Mx.Edge) (i : Nat) (e : Mx.Edge),
    E.P[u]? = some un → un.funcs[fi]? = some f → f.block l = some b → b.term = .br w cc x y t fl →
    (i = 0 ∧ e = t ∨ i = 1 ∧ e = fl) → e.args.isEmpty = false →
    ∃ j, E.I.base.exe.labels.label? (trampLabel (E.opts u) fi (2 * (blocksBefore l f.blocks).length + i)) =
        some (E.addr j) ∧ PlacedAt E.I.base j (sized ((ectxOf E u fi f).edge e)) ∧
      ∀ ctl, EnvForeign E.I ctl → ORunnable E.I ctl j (sized ((ectxOf E u fi f).edge e))

theorem takeEdge_nil {a : Mx.Act} {e : Mx.Edge} {b' : Mx.Block} (hb' : a.fn.block e.target = some b')
    (hlen : b'.params.length = e.args.length) (he : e.args.isEmpty = true) : Mx.takeEdge a e = some (a.regs, b') := by
  have he' : e.args = [] := List.isEmpty_iff.mp he
  have hp : b'.params = [] := by rw [he'] at hlen; exact List.length_eq_zero_iff.mp hlen
  unfold Mx.takeEdge; rw [hb']; simp [hp, he', Mx.assignParams]

/-- **`br` at the terminator's body position**: the branch sequence, then
the taken edge (directly, or through its trampoline), to the target
block's first body position. -/
theorem simAt_br_body {E : ECtx} (hP : Placed E) (hI : TermInv E) (hT : TrampPlaced E) {s : MachineState}
    {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {w : Bits} {cc : Mx.Cond} {x : Mx.VReg} {y : Mx.Opnd}
    {t f : Mx.Edge} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hterm : b.term = .br w cc x y t f)
    (hbody : BodyAt E s a l b.body.length stk ctl) (hms : MemShape E.I s.data.dmem) :
    SimAt E (.run s ctl h) (.run a [] (.br w cc x y t f) stk m) := by
  rcases readOp_ord E.FL a stk m w y with hwr | heq
  · exact simAt_br_wrong hwr
  cases hr : Mx.readOp E.FL (Mx.accReserved E.FL a stk) a m w y with
  | wrong => exact simAt_br_wrong (by rw [heq]; exact hr)
  | stuck => exact absurd hr (readOp_ne_stuck _ _ _ _ _ _)
  | ok v =>
  have hrest := hbody.2.2.2
  have hok := hrest.frameOK
  obtain ⟨⟨un, hu, hfm⟩, hfr, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  have hbm := block_mem hb
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hrest.frameOK)
  have htv : ∀ v ∈ b.term.vregs, v ∈ a.fn.vregs := fun v hv => vreg_of_term hbm hv
  rw [hterm] at htv
  have hxv : x ∈ a.fn.vregs := htv x (by simp [Mx.Term.vregs])
  have hyv : ∀ v ∈ y.vregs, v ∈ a.fn.vregs := fun v hv => htv v (by simp [Mx.Term.vregs, hv])
  -- the taken edge and the source's step
  let cnd := Mx.Cond.eval cc (Mx.low w (a.regs x)) (Mx.low w v)
  let e := if cnd then t else f
  have he : e ∈ b.term.edges := by
    rw [hterm]; simp only [Mx.Term.edges, e]; split <;> simp
  obtain ⟨b', hb', hlen, hnd⟩ := hI.edges a.unit un a.fn l b e hu hfm hb he
  -- the code
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv b.body.length
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcfr : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  have hco : c.o = E.opts a.unit := by rw [← hcdef]; rfl
  have hcfi : c.fi = fidx E a := by rw [← hcdef]; rfl
  rw [List.drop_length, bodyFrom_nil, List.nil_append, hterm, term_br] at hpl hrun
  generalize hn : 2 * (blocksBefore l a.fn.blocks).length = n at hpl hrun
  rw [sized_append, sized_append] at hpl hrun
  have hplj := hpl.append.1
  have hrunj := hrun.append.1
  generalize hXdef : brPre c w cc x y (c.edgeLabel t n) (c.edgeLabel f (n + 1)) = X at hplj hrunj
  generalize hj : E.pl.body a.unit (fidx E a) l b.body.length = j at hplj hrunj
  have hpc : s.pc = E.I.base.exe.addrOf j := by rw [hbody.1, ← hj]; rfl
  have hXI : AllI X := by
    rw [← hXdef]; unfold brPre
    intro d hd
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd | hd | hd | hd | hd
    all_goals first
      | (subst hd; exact ⟨_, rfl⟩)
      | exact allI_ldOp c w .rcx y d hd
      | exact allI_ldV c.toFCtx .rax x d hd
      | (simp only [cmpCore, List.mem_singleton] at hd; subst hd; exact ⟨_, rfl⟩)
      | (rcases hd with hd | hd
         · subst hd; exact ⟨_, rfl⟩
         · cases hd)
  have hS : Spans E.I.base (E.I.base.exe.addrOf j) (sized X) :=
    spans_of_allI hP.good hXI hplj.append.1 hrunj.append.1
  obtain ⟨c0, rest, hX⟩ : ∃ c0 rest, sized X = c0 :: rest := by
    cases hx : sized X with
    | nil => rw [← hXdef] at hx; simp [sized, brPre] at hx
    | cons c0 rest => exact ⟨c0, rest, rfl⟩
  have hi0 : ∃ i0, c0.directive = .instr i0 := by
    have : c0 ∈ sized X := by rw [hX]; exact List.mem_cons_self ..
    simp only [sized, List.mem_map] at this
    obtain ⟨d, hd, rfl⟩ := this
    exact hXI d hd
  obtain ⟨i0, hi0⟩ := hi0
  have hjmp : (sized [jmpR .r11]) = [⟨jmpR .r11, dirSize (jmpR .r11)⟩] := rfl
  rw [hjmp] at hplj hrunj
  obtain ⟨hkj, hcj⟩ := jump_at (i := _) hP.good rfl hplj hrunj
  rw [hX] at hplj hrunj hS hkj hcj
  have hlenX : j + (c0 :: rest).length = j + 1 + rest.length := by simp; omega
  rw [hlenX] at hkj hcj
  have hjex : E.I.base.canExec ⟨E.I.base.exe.addrOf (j + 1 + rest.length),
      E.I.base.exe.addrOf (j + 1 + rest.length) + .ofNat (dirSize (jmpR .r11))⟩ := by
    have := hkj.at_.exec
    rwa [← addrOf_succ_eq hcj] at this
  -- the operands
  have hyval := opVal_of_read hP hbody hMA w hyv hr
  rw [hcdef] at hyval
  have hxval : HomeVal c.toFCtx s.data x (a.regs x) := by rw [hcfr]; exact homeVal_of_body hbody hxv
  have hyA : ∀ v ∈ y.vregs, HomeAv c.toFCtx (SpanAvoid E.X.volRanges) s.data v := fun v hv => by
    rw [hcfr]; exact homeAv_of_body hP hbody hrest.frameOK.frameIn (hyv v hv)
  have hxA : HomeAv c.toFCtx (SpanAvoid E.X.volRanges) s.data x := by
    rw [hcfr]; exact homeAv_of_body hP hbody hrest.frameOK.frameIn hxv
  have hym := opMemAv_of_read hP hbody w hyv (by rw [heq]; exact hr)
  rw [hcdef] at hym
  have hsafe' : HomesSafe c.a a.fn.vregs := by rw [← hcdef]; exact hsafe
  have hokb : OpOK c y := by
    cases y with
    | mem a' => exact hsafe'.indexOut (fun p hp => hyv _ (by
        obtain ⟨bb, ix, dp⟩ := a'; cases ix <;> cases hp
        cases bb <;> simp [Mx.Opnd.vregs, Mx.Addr.vregs])) (by simp [scratchRegs])
    | _ => trivial
  let Q : MachineState → Prop := fun t' =>
    Match E (.run t' ctl h) (.run { a with regs := Mx.assignParams a.regs b'.params.reverse (e.args.map a.regs).reverse }
      b'.body b'.term stk m)
  have htake : Mx.takeEdge a e = some (Mx.assignParams a.regs b'.params.reverse (e.args.map a.regs).reverse, b') := by
    unfold Mx.takeEdge; rw [hb']; simp [hlen]
  have hstep : Plus E.src (.run a [] (.br w cc x y t f) stk m) []
      (.run { a with regs := Mx.assignParams a.regs b'.params.reverse (e.args.map a.regs).reverse } b'.body b'.term
        stk m) := by
    have := Plus.step (L := E.src) (l := none)
      (show E.src.step _ none _ from Mx.Step.br (stk := stk) (m := m) (by rw [heq]; exact hr) htake) (Star.refl _)
    simpa using this
  have hcond : Val.cond cc w (a.regs x) v = cnd := cond_eq_eval cc w _ _
  let J : MachineState → Prop := fun t' => ∃ d, RegEffect s.data d [.r11, .r10, .rax, .rcx, .rdx] ∧
        t' = ⟨d, if cnd then @Kraken.label! E.I.base.exe.labels (c.edgeLabel t n)
          else @Kraken.label! E.I.base.exe.labels (c.edgeLabel f (n + 1))⟩
  refine Or.inr (ev_of_seqJump_then (J := J) (Q := Q) (k := (c.edge t).length + (c.edge f).length) (fun h => ECtx.quiet h) hP.good c0 hi0 rest
    ⟨jmpR .r11, dirSize (jmpR .r11)⟩ rfl j s hplj hrunj hpc ?_ ?_ fun t' ht' => ⟨_, hstep, ht'⟩)
  · rw [← hX, ← hXdef]
    rw [← hX, ← hXdef] at hS
    exact seq_br (J := J)
      hS hjex hyval hokb (hsafe'.opOut hyv (by simp [scratchRegs])) hxval
      (hsafe'.homeOut (c := c.toFCtx) hxv (by simp [scratchRegs])) hyA hym hxA fun d hd => ⟨d, hd, by rw [hcond]⟩
  · rintro t' ⟨d, hd, rfl⟩
    have hdfd : d.df = false := hd.df ▸ hdf
    have hMAd : MemAgree E h (Mx.accReserved E.FL a stk) d.dmem m := by rw [hd.dmem]; exact hMA
    have hspd : (d.regs.get64 .rsp).toNat = a.sp := by rw [hd.regs .rsp (by simp)]; exact hbody.2.1
    have hkr : ∀ r ∈ allocatable, d.regs.get64 r = s.data.regs.get64 r := fun r hr' => hd.regs r (by
        have := allocatable_not_scratch hr'
        simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
        exact ⟨this.2.2.2.2.1, this.2.2.2.1, this.1, this.2.1, this.2.2.1⟩)
    have hhd : ActHomes E a d.regs.get64 d.dmem :=
      actHomes_congr (hP.valid.of hrest.frameOK) (fun y _ => by rw [hd.dmem]) hkr hbody.2.2.1
    have hrd : Rest E d.dmem a (callerView E a d.regs.get64 d.dmem) stk ctl :=
      hrest.step hP.valid (fun y _ => by rw [hd.dmem]) (fun y _ => by rw [hd.dmem]) fun r hr' _ => hkr r hr'
    have hk : ∀ i, (i = 0 ∧ e = t ∨ i = 1 ∧ e = f) →
        OReachIn E.I E.X.volRanges ctl h Q ((c.edge t).length + (c.edge f).length)
          ⟨d, @Kraken.label! E.I.base.exe.labels (c.edgeLabel e (n + i))⟩ := by
      intro i hi
      have hkle : (c.edge e).length ≤ (c.edge t).length + (c.edge f).length := by
        rcases hi with ⟨-, he'⟩ | ⟨-, he'⟩ <;> rw [he'] <;> omega
      cases hae : e.args.isEmpty
      · obtain ⟨jt, hlab, hplt, hrunt⟩ := hT a.unit un (fidx E a) a.fn l b w cc x y t f i e hu hf hb hterm hi hae
        have hlabel : c.edgeLabel e (n + i) = trampLabel (E.opts a.unit) (fidx E a)
            (2 * (blocksBefore l a.fn.blocks).length + i) := by
          simp [SCtx.edgeLabel, hae, hco, hcfi, hn]
        rw [hlabel, Kraken.Labels.label!_of_label? hlab]
        obtain ⟨ρ', b'', htake', hor⟩ := edge_reach hP hI (s := ⟨d, E.addr jt⟩) rfl hhp hdfd hMAd hb he hspd hhd hrd
          hplt (hrunt ctl henv) (by rw [hd.dmem]; exact hms)
        rw [htake] at htake'
        cases htake'
        rw [hcdef] at hor
        exact hor.mono (fun _ h => h) hkle
      · have h0 := takeEdge_nil hb' hlen hae
        rw [htake] at h0
        have hρ : Mx.assignParams a.regs b'.params.reverse (e.args.map a.regs).reverse = a.regs := by
          exact congrArg Prod.fst (Option.some.inj h0)
        have hlabel : c.edgeLabel e (n + i) = blockLabel (E.opts a.unit) (fidx E a) e.target := by
          simp [SCtx.edgeLabel, hae, hco, hcfi]
        refine .done ?_
        show Match E _ (.run { a with regs := Mx.assignParams a.regs b'.params.reverse (e.args.map a.regs).reverse }
          b'.body b'.term stk m)
        rw [hρ, hlabel, Kraken.Labels.label!_of_label? (hI.labels _ _ _ _ _ _ hu hf hb')]
        exact ⟨hhp, hdfd, hMAd, e.target, b', 0, hb', rfl, rfl, Nat.zero_le _, .inl ⟨rfl, hspd, hhd, hrd⟩⟩
    by_cases hc : cnd = true
    · have het : e = t := by show (if cnd then t else f) = t; simp [hc]
      have := hk 0 (.inl ⟨rfl, het⟩)
      rw [het] at this
      simpa [hc] using this
    · have hef : e = f := by show (if cnd then t else f) = f; simp [hc]
      have := hk 1 (.inr ⟨rfl, hef⟩)
      rw [hef] at this
      simpa [hc] using this

/-- **The `br` field of `EmitSim`**, with the positions after a call in
or a call (`EntryContSim`) as for `jmp`. -/
theorem emitSim_br' {E : ECtx} (hP : Placed E) (hI : TermInv E) (hT : TrampPlaced E)
    (hEC : ∀ w c x y e₁ e₂, EntryContSim E (.br w c x y e₁ e₂)) :
    ∀ s ctl h a w c x y e₁ e₂ stk m,
      OInv E.I (.run s ctl h) → Match E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) →
      SimAtI E (.run s ctl h) (.run a [] (.br w c x y e₁ e₂) stk m) := by
  intro s ctl h a w c x y e₁ e₂ stk m hi hm
  obtain ⟨hhp, hdf, hMA, l, b, k, hb, hcode, hterm, hk, hpos⟩ := hm
  rcases hpos with hbody | hec
  · have hkl := drop_eq_nil_len hcode.symm hk
    subst hkl
    exact (simAt_br_body hP hI hT hhp hdf hMA hb hterm.symm hbody hi.1).toI
  · exact hEC w c x y e₁ e₂ s ctl h a stk m l b k hb hterm.symm hcode.symm hk hhp hdf hMA hi hec

end VerifiedCC.Proof.Emit
