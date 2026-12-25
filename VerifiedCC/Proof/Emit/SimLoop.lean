/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimMem
import VerifiedCC.Proof.Emit.SimEntry
import VerifiedCC.Proof.Emit.SeqLoop

/-!
# Emission proof: the `cmpxchg` loop at a body position

docs/design/ATOMICS.md, PR A7. An `Mx.Instr.aloop` whose bytes touch no
volatile byte (`Mx.atomHit` false) either goes wrong in the source (an
address it cannot evaluate, a byte it may not read or write) or
succeeds there, and then its code runs one pass through the loop
(`instrAt_aloop`, SeqLoop.lean): the code at its position has
its two labels inside it, so it is spanned through them
(`spans_of_placedI`), runs to the next position (`simAt_body_runAt`),
and its exit label resolves to the address after the loop
(`Placed.loops`).

* `simAt_aloop`: the matched pair is `SimAt`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/-! ## Code with labels inside it -/

/-- Placed runnable code spans executable memory from its start, its
labels included, when execute permission reaches its start. -/
theorem spans_of_placedL {I : Open.Image} {ctl : List Open.Ctl} :
    ∀ (code : List (Kraken.Sized Directive)) (j : Nat), PlacedAt I.base j code → ORunnable I ctl j code →
      (∃ p, I.base.canExec ⟨p, I.base.exe.addrOf j⟩) → Spans I.base (I.base.exe.addrOf j) code
  | [], _, _, _, _ => trivial
  | c :: cs, j, hP, hR, ⟨p, hp⟩ => by
    obtain ⟨hc, hP'⟩ := hP.cons
    obtain ⟨hk, hR'⟩ := hR.cons
    have hsucc := addrOf_succ_eq hc
    have hex : I.base.canExec ⟨I.base.exe.addrOf j, I.base.exe.addrOf j + .ofNat c.size⟩ := by
      rcases hk with ⟨i, -, hk⟩ | hz
      · rw [hsucc]; exact hk.at_.exec
      · obtain ⟨r, hr, h1, h2, h3⟩ := hp
        rw [hz, int64_add_ofNat_zero]
        exact ⟨r, hr, by simp only at h1 h2 ⊢; omega, Nat.le_refl _, h3⟩
    refine ⟨hex, ?_⟩
    rw [hsucc]
    exact spans_of_placedL cs (j + 1) hP' hR' ⟨_, by rw [← hsucc]; exact hex⟩

/-- Placed runnable code that starts with an instruction spans executable
memory from its start, its labels included. -/
theorem spans_of_placedI {I : Open.Image} {ctl : List Open.Ctl} (hG : ExeGood I.base)
    {code : List (Kraken.Sized Directive)} {j : Nat} (hP : PlacedAt I.base j code) (hR : ORunnable I ctl j code)
    (hne : ∃ c i, code[0]? = some c ∧ c.directive = .instr i) : Spans I.base (I.base.exe.addrOf j) code := by
  refine spans_of_placedL code j hP hR ?_
  obtain ⟨c, i, hc0, hci⟩ := hne
  rcases code with _ | ⟨c', cs⟩
  · simp at hc0
  have hcc : c' = c := by simpa using hc0
  subst hcc
  obtain ⟨hc, -⟩ := hP.cons
  obtain ⟨hk, -⟩ := hR.cons
  rcases hk with ⟨i', -, hk⟩ | hz
  · obtain ⟨r, hr, h1, h2, h3⟩ := hk.at_.exec
    exact ⟨_, r, hr, h1, Nat.le_refl _, by simp only at h1 h2 h3 ⊢; omega⟩
  · exact absurd hz (Nat.pos_iff_ne_zero.mp (hG.instrSized _ (List.mem_of_getElem? hc) i hci))

/-- **The code of an instruction at its body position runs to the next
one** (`SCtx.instrAt`'s, which for an `aloop` has labels inside): if
every end state of its `SeqWpA` matches the source's next state, the
matched pair is `SimAt`. -/
theorem simAt_body_runAt {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {i : Mx.Instr} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat} {un : Mx.Unit} {fi : Nat}
    (hu : E.P[a.unit]? = some un) (hf : un.funcs[fi]? = some a.fn) (hfi : fidx E a = fi)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = i :: is)
    (hpc : s.pc = E.addr (E.pl.body a.unit (fidx E a) l k)) (henv : EnvForeign E.I ctl)
    (hne : ∃ c i', (sized ((ectxOf E a.unit fi a.fn).instrAt l k i))[0]? = some c ∧ c.directive = .instr i')
    {Q : MachineData → Prop}
    (hw : SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q (E.addr (E.pl.body a.unit fi l k))
      (sized ((ectxOf E a.unit fi a.fn).instrAt l k i)) s.data)
    (hQ : ∀ d, Q d → ∃ s', Plus E.src (.run a (i :: is) term stk m) [] s' ∧
      Match E (.run ⟨d, E.addr (E.pl.body a.unit fi l (k + 1))⟩ ctl h) s') :
    SimAt E (.run s ctl h) (.run a (i :: is) term stk m) := by
  subst hfi
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hk : b.body[k]? = some i := getElem?_of_drop hdrop
  have hend : E.pl.body a.unit (fidx E a) l k + (sized ((ectxOf E a.unit (fidx E a) a.fn).instrAt l k i)).length =
      E.pl.body a.unit (fidx E a) l (k + 1) := by
    rw [hP.body _ _ _ _ _ _ _ hu hf hb, hP.body _ _ _ _ _ _ _ hu hf hb, instrOff_succ _ _ _ _ _ _ _ hk, sized_length]
    simp [ectxOf]; omega
  refine Or.inr (ev_of_seqWpA (fun h => ECtx.quiet h) hP.good hpl.append.1 hrun.append.1 hne hpc hw fun t ht hq => ?_)
  obtain ⟨s', hs', hm⟩ := hQ t.data hq
  refine ⟨s', hs', ?_⟩
  have ht' : t = ⟨t.data, E.addr (E.pl.body a.unit (fidx E a) l (k + 1))⟩ := by
    cases t; simp only at ht ⊢; rw [ht, hend]; rfl
  rw [ht']; exact hm

/-! ## `aloop` -/

theorem LockOp.eval_setWidth (op : Mx.LockOp) {n : Nat} (a b : BitVec 64) (h : n ≤ 64) :
    (op.eval a b).setWidth n = op.eval (a.setWidth n) (b.setWidth n) := by
  cases op <;> simp only [Mx.LockOp.eval]
  · exact BitVec.setWidth_add a b h
  · rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ h, BitVec.setWidth_neg_of_le h]
  · exact BitVec.setWidth_and
  · exact BitVec.setWidth_or
  · exact BitVec.setWidth_xor

/-- The value `aloop`'s code stores is the source's. -/
theorem aloop_val (op : Mx.LockOp) (w : Bits) {bs : List (BitVec 8)} (hl : bs.length = w.bytes) (y : BitVec 64) :
    ((op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w y)).setWidth 64).truncate (kw w).bits =
      (op.eval (ldVal w bs) y).truncate (kw w).bits := by
  rw [alock_val op w hl y, ← ldVal_trunc w bs]
  simp only [BitVec.truncate_eq_setWidth]
  exact (LockOp.eval_setWidth op _ _ (by cases w <;> decide)).symm

/-- **`aloop` at a body position**, when its bytes touch no volatile
byte: `SimAt`. Where the source's access succeeds, the code writes `op`
of the old value and the source to the object and the old value to
`dst`; elsewhere the source goes wrong. -/
theorem simAt_aloop {E : ECtx} (hP : Placed E) (hN : SlotsNodup E) (hSW : StoreWritable E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {op : Mx.LockOp} {w : Bits} {dst : Mx.VReg} {x : Mx.Addr} {src : Mx.VReg} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hmem : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hdrop : b.body.drop k = .aloop op w dst x src :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) (henv : EnvForeign E.I ctl) (hHR : HeapRO E.I h)
    (hna : Mx.atomHit E.FL a stk (.aloop op w dst x src) = false) :
    SimAt E (.run s ctl h) (.run a (.aloop op w dst x src :: is) term stk m) := by
  have hst : AtomStep E.P E.FL a m (.aloop op w dst x src) w x
      (fun bs => (op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w (a.regs src))).setWidth 64)
      (fun bs => a.regs.setW w dst (Mx.low w (Mx.ofBytes bs))) := atomStep_of fun _ => rfl
  rcases hst (Mx.accReserved E.FL a stk) with hwr | ⟨p, bs, m', hp, hRl, hrl, hsb, hex⟩
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong hna (exec_ord_wrong hwr)) (Star.refl _), Or.inl trivial⟩
  have hsb' := hsb
  obtain ⟨hRro, hmap, rfl⟩ := storeBytes_ok hsb'
  rw [bytesOf_length] at hRro hmap
  have hlen : bs.length = w.bytes := (mapM_range_some _ _ hrl).1
  have hok := hbody.2.2.2.frameOK
  have hin := hok.frameIn
  obtain ⟨un, hu, hmf⟩ := hok.1
  have hf := fidx_spec hu hmf
  have hib : Mx.Instr.aloop op w dst x src ∈ b.body :=
    List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self ..)
  have hvs : ∀ v ∈ (Mx.Instr.aloop op w dst x src).vregs, v ∈ a.fn.vregs := fun v hv => vregs_of_block hb hib hv
  have hsafe : HomesSafe (E.al a.fn) a.fn.vregs := Assignment.Valid.homesSafe (hP.valid.of hok)
  have hA := addrVal_of_body hP hbody hin (fun v hv => hvs v (by simp [Mx.Instr.vregs, hv])) hp
  have hp64 := addrOf_lt hp
  have hpA : (BitVec.ofNat 64 p).toNat = p := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64]
  have hmapM : ∀ i < w.bytes, (byte s.data.dmem (p + i)).isSome := fun i hi => by
    rw [hmem _ (hRro i hi).1]; exact hmap i hi
  have hwB : 0 < w.bytes := by cases w <;> decide
  have hend : p + w.bytes ≤ 2 ^ 64 := by
    have := hmapM (w.bytes - 1) (by omega)
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp this
    have := byte_lt hbb; omega
  have hW : ∀ y, (BitVec.ofNat 64 p).toNat ≤ y → y < (BitVec.ofNat 64 p).toNat + (kw w).bytes →
      ¬ E.I.base.ReadOnlyAt y := by
    intro y h1 h2 hro
    rw [hpA, kw_bytes] at *
    have := (hRro (y - p) (by omega)).2
    rw [show p + (y - p) = y by omega, hSW _ y (fun r hr => hHR r (hhp.sub.subset hr)) hro] at this; cases this
  have hrd : readBytes (byte s.data.dmem) (BitVec.ofNat 64 p).toNat (kw w).bytes = some bs := by
    rw [hpA, kw_bytes]; exact readBytes_agree hmem hRl hrl
  have hk : b.body[k]? = some (.aloop op w dst x src) := getElem?_of_drop hdrop
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  rw [hdrop, bodyFrom_cons, List.append_assoc, List.append_assoc, sized_append] at hpl hrun
  have hle : E.I.base.exe.labels.label? (loopEndLabel (ectxOf E a.unit (fidx E a) a.fn).o (ectxOf E a.unit (fidx E a) a.fn).fi l k) =
      some (E.addr (E.pl.body a.unit (fidx E a) l k + ((ectxOf E a.unit (fidx E a) a.fn).ldV .rax src ++ (ectxOf E a.unit (fidx E a) a.fn).addr x ++
        loopCore op w (loopLabel (ectxOf E a.unit (fidx E a) a.fn).o (ectxOf E a.unit (fidx E a) a.fn).fi l k) (loopEndLabel (ectxOf E a.unit (fidx E a) a.fn).o (ectxOf E a.unit (fidx E a) a.fn).fi l k)).length)) :=
    hP.loops _ _ _ _ _ _ _ _ _ _ _ _ hu hf hb hk
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at *
  have hcode : c.instrAt l k (.aloop op w dst x src) =
      (c.ldV .rax src ++ c.addr x ++ loopCore op w (loopLabel c.o c.fi l k) (loopEndLabel c.o c.fi l k)) ++
        (zext w .rax ++ c.stV dst .rax) := by
    simp only [SCtx.instrAt, List.append_assoc]
  have hne' : ∃ d i', (sized (c.instrAt l k (.aloop op w dst x src)))[0]? = some d ∧ d.directive = .instr i' := by
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil (ldV_ne_nil c.toFCtx .rax src)
    obtain ⟨i', hi'⟩ := allI_ldV c.toFCtx .rax src d (by rw [hds]; exact List.mem_cons_self ..)
    refine ⟨⟨d, dirSize d⟩, i', ?_, hi'⟩
    simp only [SCtx.instrAt, sized, List.map_append, List.append_assoc]
    rw [show c.ldV .rax src = d :: ds from hds]; rfl
  have hS := spans_of_placedI hP.good hpl.append.1 hrun.append.1 hne'
  -- the exit label: the address after the loop
  have hpre := (hpl.append.1)
  rw [hcode, sized_append] at hpre
  have hle' : @Kraken.label! E.I.base.exe.labels (loopEndLabel c.o c.fi l k) =
      E.addr (E.pl.body a.unit (fidx E a) l k) + .ofNat (codeSize (sized
        (c.ldV .rax src ++ c.addr x ++ loopCore op w (loopLabel c.o c.fi l k) (loopEndLabel c.o c.fi l k)))) := by
    refine (Kraken.Labels.label!_of_label? hle).trans ?_
    rw [ECtx.addr, ECtx.addr, addrOf_placed hpre.append.1, sized_length]
  rcases exec_ord E.P E.FL a stk m (.aloop op w dst x src) with hwr | heq
  · exact .inl ⟨.wrong, Star.step (l := none) (Mx.Step.execWrong hna hwr) (Star.refl _), Or.inl trivial⟩
  -- the source's ordinary step reads and writes no volatile byte
  rcases hst (Mx.ordReserved E.FL a stk) with hwo | ⟨p', bs', m'', hpo, -, -, hso, -⟩
  · rw [heq, hex] at hwo; cases hwo
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hpo)
  obtain ⟨hRo, -, -⟩ := storeBytes_ok hso
  rw [bytesOf_length] at hRo
  subst hcdef
  refine simAt_body_runAt hP hu hf rfl hb hdrop hbody.1 henv hne'
    (Q := fun e => ∃ m1, RegsKeep s.data m1 scratchRegs ∧ m1.df = s.data.df ∧
      m1.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 p) (kw w).bytes
        ((((op.eval (Mx.low w (Mx.ofBytes bs)) (Mx.low w (a.regs src))).setWidth 64).truncate (kw w).bits).toInt) ∧
      StoredHome (fctx E a) m1 e dst (ldVal w bs))
    (instrAt_aloop hS hsafe hvs (homeVal_of_body hbody (hvs src (by simp [Mx.Instr.vregs]))) hA hrd hW
      (homeWritable_of_body hP hbody hin (hvs dst (by simp [Mx.Instr.vregs])))
      (fun v hv => homeAv_of_body hP hbody hin (hvs v hv))
      (by rw [hpA, kw_bytes]; exact natAv_ord fun i hi => (hRo i hi).1) hle'
      fun e ⟨m1, h1, h2, h3, h4⟩ => ⟨m1, h1, h2, by rw [h3, aloop_val op w hlen (a.regs src)], h4⟩)
    fun e ⟨m1, hke, hdfe, hme, hpost⟩ => ⟨_, Plus.step (l := none) (Mx.Step.exec (by rw [heq]; exact hex) hna)
      (Star.refl _), by
        have hinv := (store_inv hP hN hhp hdf hmem hbody (fun i hi => (hRro i hi).1) hend hke hdfe hme).2
        have := match_after_atomDst hP.valid hb hdrop hterm hbody (hvs dst (by simp [Mx.Instr.vregs])) hinv hpost
        have hv : ldVal w bs = (Mx.low w (Mx.ofBytes bs)).setWidth 64 := by rw [ldVal_eq w bs hlen, low_ofBytes hlen]
        rw [hv] at this; exact this⟩

end VerifiedCC.Proof.Emit
