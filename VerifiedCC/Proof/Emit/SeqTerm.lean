/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqAlu
import VerifiedCC.Proof.Emit.Scratch
import VerifiedCC.Proof.Emit.Place
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# Emission proof toolkit: terminators and edges

The sequences of `SCtx.term` (Backend/X64/Seq.lean).

* **Jumps.** `JumpWp`: a directive that transfers control, through its
  effect tree. `reach_of_seqJump`: placed straight-line code followed by
  a jump runs to the jump's end states. `jumpTo l` (`lea r11, [rip+l];
  jmp r11`) lands on `l`'s address with only `r11` changed
  (`seq_jumpTo`, `reach_jumpTo`).
* **Edges.** `edgeMoves`, in two phases through the frame's edge buffer:
  `seq_edgeMoves` — afterwards each target parameter's home holds the
  value its argument's home held before (all reads before any write),
  and every other home of the function is unchanged.
* **Branches.** `seq_br`: the selection of the taken edge's label into
  `r11` and the jump through it.
* **Returns.** `seq_ret`: the result into `rax`, the callee-saved
  registers restored, the frame popped and `ret` to the return address.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

variable {I : Image} {F : Fault → Prop}

/-! ### Jumps -/

/-- A directive at `pc` whose effect tree's end states (by fall-through
or by a jump) satisfy `J`. -/
def JumpWp (I : Image) (F : Fault → Prop) (pc : Int64) (c : Kraken.Sized Directive)
    (J : MachineState → Prop) (s : MachineData) : Prop :=
  letI := I.exe.labels
  letI := I.exe.resolver
  WpF I s.dmem F J
    (c.directive.interp s ⟨pc, pc + .ofNat c.size⟩ (fun d => .done ⟨d, pc + .ofNat c.size⟩)
      (fun pc' d => .done ⟨d, pc'⟩))

/-- `jmp R`. -/
def jmpR (R : Reg64) : Directive := i64 (w := .W64) (.jmp (.reg (r64 R)) false)

theorem jumpTo_eq (l : Kraken.Label) : jumpTo l = [leaLabel .r11 l, jmpR .r11] := rfl

/-- `jmp R` goes to `R`'s value. -/
theorem jumpWp_jmpR {J : MachineState → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (jmpR R))⟩)
    (hJ : J ⟨s, Int64.ofBitVec (s.regs.get64 R)⟩) :
    JumpWp I F pc ⟨jmpR R, dirSize (jmpR R)⟩ J s := by
  simp only [JumpWp, jmpR, i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    RelRegOrMem.interp, r64, get_low64]
  exact ⟨hp, hJ⟩

/-- `lea R, [rip + l]` sets `R` to `l`'s address. -/
theorem seq_leaLabel {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {l : Kraken.Label} {cs : Code} (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (leaLabel R l))⟩)
    (hQ : SeqWp I F Q (pc + .ofNat (dirSize (leaLabel R l))) (sized cs)
      { s with regs := s.regs.set64 R (@Kraken.label! I.exe.labels l).toBitVec }) :
    SeqWp I F Q pc (sized (leaLabel R l :: cs)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  refine SeqWp.head (wp_lea hp rfl (eaddr_rip _ _ _) ⟨rfl, ?_⟩)
  exact hQ

/-- A placed instruction of runnable code meets `InstrAt`. -/
theorem Runnable.instrAt (hG : ExeGood I) {j m : Nat} {code : List (Kraken.Sized Directive)}
    {c : Kraken.Sized Directive} {i : _root_.Instr} (hP : PlacedAt I j code) (hR : Runnable I j code)
    (hm : m < code.length) (hc : code[m]? = some c) (hi : c.directive = .instr i) : InstrAt I (j + m) i := by
  rcases hR m c hm hc with ⟨i', hi', hk⟩ | hz
  · rw [hi] at hi'; cases hi'; exact hk
  · have hmem : c ∈ I.exe.program := List.mem_of_getElem? (by rw [hP m hm]; exact hc)
    have := hG.instrSized c hmem i hi; omega

theorem Runnable.append {j : Nat} {a b : List (Kraken.Sized Directive)} (h : Runnable I j (a ++ b)) :
    Runnable I j a ∧ Runnable I (j + a.length) b :=
  ⟨fun m c hm hc => by
    have := h m c (by simp; omega) (by rw [List.getElem?_append_left hm]; exact hc); exact this,
   fun m c hm hc => by
    have := h (a.length + m) c (by simp; omega) (by rw [List.getElem?_append_right (by omega)]; simpa using hc)
    rwa [show j + (a.length + m) = j + a.length + m by omega] at this⟩

/-- **Straight-line code, then a jump.** Placed `pre ++ [c]` from
`addrOf j`, the jump `c` an instruction: the run reaches the jump's end
states. -/
theorem reach_of_seqJump {ctl : List Ctl} {stk : Prop} {J : MachineState → Prop}
    (hG : ExeGood I) (hF : stk ∨ ∀ f, ¬ F f)
    (pre : List (Kraken.Sized Directive)) (c : Kraken.Sized Directive) {i : _root_.Instr} (hi : c.directive = .instr i)
    (j : Nat) (s : MachineState) (hP : PlacedAt I j (pre ++ [c])) (hR : Runnable I j (pre ++ [c]))
    (hpc : s.pc = I.exe.addrOf j)
    (h : SeqWp I F (JumpWp I F (I.exe.addrOf (j + pre.length)) c J) (I.exe.addrOf j) pre s.data) :
    Reach I ctl stk J (pre.length + 1) s := by
  obtain ⟨hP1, hP2⟩ := hP.append
  obtain ⟨hR1, -⟩ := hR.append
  have hk : InstrAt I (j + pre.length) i := by
    have := Runnable.instrAt hG hP hR (m := pre.length) (c := c) (by simp)
      (by rw [List.getElem?_append_right (by omega)]; simp) hi
    exact this
  have hc : I.exe.program[j + pre.length]? = some c := by
    have := hP2 0 (by simp); simpa using this
  refine (reach_of_seqWp (ctl := ctl) hG hF pre j s hP1 hR1 hpc h).trans fun t ⟨htpc, hJ⟩ => ?_
  have hF' : (∀ f, F f → GuardFault I t.data.dmem f ∧ StackInstr i) ∨ stk := by
    rcases hF with hF | hF
    · exact .inr hF
    · exact .inl fun f hf => absurd hf (hF f)
  refine Reach.instr (n := 0) hG hk htpc hF' ?_
  rw [← hi, htpc, ← addrOf_succ_eq hc]
  exact WpF.mono (fun _ h => .done h) hJ

/-- `jumpTo l` as straight-line code then a jump: `r11` becomes `l`'s
address, then control goes there. -/
theorem seq_jumpTo {J : MachineState → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label}
    (hS : Spans I pc (sized (jumpTo l)))
    (hJ : J ⟨{ s with regs := s.regs.set64 .r11 (@Kraken.label! I.exe.labels l).toBitVec },
      @Kraken.label! I.exe.labels l⟩) :
    SeqWp I F (JumpWp I F (pc + .ofNat (dirSize (leaLabel .r11 l))) ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc
      (sized [leaLabel .r11 l]) s := by
  rw [jumpTo_eq] at hS
  refine seq_leaLabel hS.head ?_
  refine jumpWp_jmpR hS.tail.head ?_
  simpa [get64_set64_same] using hJ

/-- **`jumpTo l` runs to `l`.** Placed at `j`, with `l` resolving to
`A`: two steps reach `A`, `r11 = A` and nothing else changed. -/
theorem reach_jumpTo {ctl : List Ctl} {stk : Prop} {J : MachineState → Prop} (hG : ExeGood I)
    (hF : stk ∨ ∀ f, ¬ F f) {l : Kraken.Label} {A : Int64} {j : Nat} {s : MachineState}
    (hP : PlacedAt I j (sized (jumpTo l))) (hR : Runnable I j (sized (jumpTo l)))
    (hS : Spans I (I.exe.addrOf j) (sized (jumpTo l)))
    (hpc : s.pc = I.exe.addrOf j) (hl : I.exe.labels.label? l = some A)
    (hJ : J ⟨{ s.data with regs := s.data.regs.set64 .r11 A.toBitVec }, A⟩) :
    Reach I ctl stk J 2 s := by
  have hlA : @Kraken.label! I.exe.labels l = A := Kraken.Labels.label!_of_label? hl
  have hsz : sized (jumpTo l) = sized [leaLabel .r11 l] ++ [⟨jmpR .r11, dirSize (jmpR .r11)⟩] := rfl
  rw [hsz] at hP hR
  have hP1 := (hP.append).1
  refine (reach_of_seqJump (ctl := ctl) (F := F) (J := J) hG hF (sized [leaLabel .r11 l]) _ rfl j s hP hR hpc ?_).mono
    (fun _ h => h) (by simp [sized])
  have hadd : I.exe.addrOf (j + (sized [leaLabel .r11 l]).length) =
      I.exe.addrOf j + .ofNat (dirSize (leaLabel .r11 l)) := by
    have hc : I.exe.program[j]? = some ⟨leaLabel .r11 l, dirSize (leaLabel .r11 l)⟩ := by
      have := hP1 0 (by simp [sized]); simpa [sized] using this
    rw [show (sized [leaLabel .r11 l]).length = 1 from rfl, ← addrOf_succ_eq hc]
  rw [hadd]
  exact seq_jumpTo hS (by rw [hlA]; exact hJ)

/-! ### Conditional branches -/

/-- The conditional-branch sequence before its jump: both edge labels
into `r11` and `r10`, the operands into `rcx` and `rax`, the comparison,
and the selection of the taken label into `r11`. -/
def brPre (c : SCtx) (w : Bits) (cc : Mx.Cond) (a : Mx.VReg) (b : Mx.Opnd) (lt lf : Kraken.Label) : Code :=
  leaLabel .r11 lt :: leaLabel .r10 lf :: (c.ldOp w .rcx b ++ (c.ldV .rax a ++
    (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))])))

theorem term_br (c : SCtx) (n : Nat) (w : Bits) (cc : Mx.Cond) (a : Mx.VReg) (b : Mx.Opnd) (t f : Mx.Edge) :
    (c.term n (.br w cc a b t f)).1 = brPre c w cc a b (c.edgeLabel t n) (c.edgeLabel f (n + 1)) ++ [jmpR .r11] := by
  simp [SCtx.term, brPre, jmpR, List.append_assoc]

/-- `Val.cond` is the `Mx` condition on the low `w` bits. -/
theorem cond_eq_eval (cc : Mx.Cond) (w : Bits) (x y : BitVec 64) :
    Val.cond cc w x y = Mx.Cond.eval cc (Mx.low w x) (Mx.low w y) := by
  cases cc <;> rfl

/-- The branch after the two labels are loaded (`r11 = T`, `r10 = Fv`). -/
theorem seq_brTail {J : MachineState → Prop} {pc P0 : Int64} {s0 s : MachineData} {c : SCtx} {w : Bits}
    {cc : Mx.Cond} {a : Mx.VReg} {b : Mx.Opnd} {x y T Fv : BitVec 64}
    (hS : Spans I pc (sized (c.ldOp w .rcx b ++ (c.ldV .rax a ++
      (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))])))))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (jmpR .r11))⟩)
    (he2 : RegEffect s0 s [.r11, .r10]) (h11 : s.regs.get64 .r11 = T) (h10 : s.regs.get64 .r10 = Fv)
    (hb : OpVal c I s w b y) (hok : OpOK c b)
    (ha : HomeVal c.toFCtx s a x) (hao : HomeOut c.toFCtx a [.rcx, .rdx])
    (hJ : ∀ d, RegEffect s0 d [.r11, .r10, .rax, .rcx, .rdx] →
      J ⟨d, Int64.ofBitVec (if Val.cond cc w x y then T else Fv)⟩) :
    SeqWp I F (JumpWp I F P0 ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc
      (sized (c.ldOp w .rcx b ++ (c.ldV .rax a ++
        (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))])))) s := by
  refine seq_then (P := fun d => RegEffect s d [.rcx, .rcx, .rdx] ∧ d.regs.get64 .rcx = y) hS
    (fun hS' hk => seq_ldOp hS' (by decide) hb hok fun d hd hdy => hk d ⟨hd, hdy⟩)
    fun d ⟨hd, hdy⟩ hS3 => ?_
  refine seq_then (P := fun e => RegEffect d e [.rax] ∧ e.regs.get64 .rax = x) hS3
    (fun hS' hk => seq_ldV' hS' (by decide) (ha.keep hd (hao.mono (by simp))) fun e he hex => hk e ⟨he, hex⟩)
    fun e ⟨he, hex⟩ hS4 => ?_
  have he11 : e.regs.get64 .r11 = T := by
    rw [he.regs .r11 (by simp), hd.regs .r11 (by simp), h11]
  have he10 : e.regs.get64 .r10 = Fv := by
    rw [he.regs .r10 (by simp), hd.regs .r10 (by simp), h10]
  have hey : e.regs.get64 .rcx = y := by rw [he.regs .rcx (by simp), hdy]
  refine SeqWp.mono (fun g ⟨hg, hge⟩ => ?_) (branchSel_ok cc w x y T Fv e _ hex hey he11 he10 hS4)
  refine jumpWp_jmpR hj ?_
  have hall : RegEffect s0 g [.r11, .r10, .rax, .rcx, .rdx] :=
    RegEffect.comp (rs₁ := [.r11, .r10, .rax, .rcx, .rdx])
      (RegEffect.comp (rs₁ := [.r11, .r10, .rax, .rcx, .rdx])
        (RegEffect.comp (rs := [.r11, .r10, .rax, .rcx, .rdx]) he2 hd (by simp) (by simp)) he (by simp) (by simp))
      hge (by simp) (by simp)
  rw [hg]; exact hJ g hall

/-- **The conditional branch.** With `a`'s home holding `x` and the
operand `b` the value `y` (at width `w`), the sequence ends in a jump to
`lt` when `Val.cond cc w x y`, else to `lf`; only the scratch registers
`r11`, `r10`, `rax`, `rcx`, `rdx` change. The homes `a` and `b` read must
not be those scratch registers (`HomesSafe` gives it). -/
theorem seq_br {J : MachineState → Prop} {pc P0 : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {cc : Mx.Cond} {a : Mx.VReg} {b : Mx.Opnd} {lt lf : Kraken.Label} {x y : BitVec 64}
    (hS : Spans I pc (sized (brPre c w cc a b lt lf)))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (jmpR .r11))⟩)
    (hb : OpVal c I s w b y) (hok : OpOK c b) (hbo : OpOut c b [.r11, .r10])
    (ha : HomeVal c.toFCtx s a x) (hao : HomeOut c.toFCtx a [.r11, .r10, .rcx, .rdx])
    (hJ : ∀ d, RegEffect s d [.r11, .r10, .rax, .rcx, .rdx] →
      J ⟨d, if Val.cond cc w x y then @Kraken.label! I.exe.labels lt else @Kraken.label! I.exe.labels lf⟩) :
    SeqWp I F (JumpWp I F P0 ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc (sized (brPre c w cc a b lt lf)) s := by
  letI := I.exe.labels
  unfold brPre at hS ⊢
  refine seq_leaLabel hS.head (seq_leaLabel hS.tail.head ?_)
  have he2 : RegEffect s { { s with regs := s.regs.set64 .r11 (Kraken.label! lt).toBitVec } with
      regs := (s.regs.set64 .r11 (Kraken.label! lt).toBitVec).set64 .r10 (Kraken.label! lf).toBitVec }
      [.r11, .r10] :=
    RegEffect.comp (RegEffect.setReg (R := .r11) (rs := [.r11]) (by simp))
      (RegEffect.setReg (R := .r10) (rs := [.r10]) (by simp)) (by simp) (by simp)
  refine seq_brTail (T := (Kraken.label! lt).toBitVec) (Fv := (Kraken.label! lf).toBitVec)
    hS.tail.tail hj he2 (by simp [get64_set64]) (by simp [get64_set64])
    (hb.keep he2 hbo) hok (ha.keep he2 (hao.mono (by simp))) (hao.mono (by simp)) fun d hd => ?_
  have := hJ d hd
  revert this; cases Val.cond cc w x y <;> simp

/-! ### Bytes -/

theorem mapM_isSome {β : Type} {f : Nat → Option β} :
    ∀ (l : List Nat), (∀ i ∈ l, (f i).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | i :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i (by simp))
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (mapM_isSome l fun j hj => h j (by simp [hj]))
    simp [List.mapM_cons, hb, hbs]

theorem readBytes_isSome {m : Nat → Option (BitVec 8)} {a n : Nat} (h : ∀ i < n, (m (a + i)).isSome) :
    (readBytes m a n).isSome :=
  mapM_isSome _ fun i hi => h i (List.mem_range.mp hi)

theorem load64_congr {m m' : DataMem} {A : Nat} (h : ∀ i < 8, byte m (A + i) = byte m' (A + i)) :
    load64 m A = load64 m' A := by
  rw [load64_cat8, load64_cat8, readBytes_congr h]

theorem load64_storeInt_same (m : DataMem) {A : Nat} (x : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) :
    load64 (Mem.storeInt m (BitVec.ofNat 64 A) 8 x.toInt) A = some x := by
  rw [load64_cat8]
  have : readBytes (byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 x.toInt)) A 8 = some (bytesOf x) := by
    apply mapM_range_of 8 _ (by simp [bytesOf])
    intro i hi
    rw [byte_storeInt8 _ _ _ hA, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    simp
  rw [this]; simp [ofBytes_bytesOf]

theorem byte_storeInt8_out (m : DataMem) {A : Nat} (x : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) {a : Nat}
    (ha : a < A ∨ A + 8 ≤ a) : byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 x.toInt) a = byte m a := by
  rw [byte_storeInt8 _ _ _ hA, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem byte_storeInt8_isSome (m : DataMem) {A : Nat} (x : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) {a : Nat}
    (h : (byte m a).isSome) : (byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 x.toInt) a).isSome := by
  rw [byte_storeInt8 _ _ _ hA]
  split
  · rename_i hin
    rw [List.getElem?_eq_getElem (by simp [bytesOf]; omega)]; rfl
  · exact h

/-! ### Edges -/

/-- The frame of `fr` at `rsp`'s value in `s` is mapped and writable:
every byte from `rsp` to the frame base. -/
def FrameOk (I : Image) (s : MachineData) (fr : Frame) : Prop :=
  (s.regs.get64 .rsp).toNat + fr.size ≤ 2 ^ 64 ∧
  ∀ a, (s.regs.get64 .rsp).toNat ≤ a → a < (s.regs.get64 .rsp).toNat + fr.size →
    (byte s.dmem a).isSome ∧ ¬ I.ReadOnlyAt a

/-- `v`'s home is above the edge buffer and is no scratch register. -/
def HomeAbove (c : FCtx) (v : Mx.VReg) : Prop :=
  (∀ S, c.a.loc v = .reg S → S ≠ .rax ∧ S ≠ .r11 ∧ S ≠ .rsp) ∧
  (∀ k, c.a.loc v = .spill k → c.fr.spillBase + 8 * (k + 1) ≤ c.fr.edgeBase)

theorem FrameOk.slot {s : MachineData} {fr : Frame} (h : FrameOk I s fr) {off : Nat} (ho : off + 8 ≤ fr.size) :
    (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + off) 8).isSome ∧
    ∀ a, (s.regs.get64 .rsp).toNat + off ≤ a → a < (s.regs.get64 .rsp).toNat + off + 8 → ¬ I.ReadOnlyAt a :=
  ⟨readBytes_isSome fun i hi => (h.2 _ (by omega) (by omega)).1, fun a h1 h2 => (h.2 a (by omega) (by omega)).2⟩

/-- A memory and register change that keeps `rsp` and the bytes from
`rsp + lo` on keeps the frame mapped. -/
theorem FrameOk.keep {s d : MachineData} {fr : Frame} (h : FrameOk I s fr)
    (hsp : d.regs.get64 .rsp = s.regs.get64 .rsp)
    (hb : ∀ a, (byte s.dmem a).isSome → (byte d.dmem a).isSome) : FrameOk I d fr := by
  refine ⟨hsp ▸ h.1, fun a h1 h2 => ?_⟩
  rw [hsp] at h1 h2
  exact ⟨hb a (h.2 a h1 h2).1, (h.2 a h1 h2).2⟩

/-- A home above the edge buffer keeps its value when `rsp`, the registers
but `rax` and `r11`, and the bytes from the edge buffer's end up are kept. -/
theorem HomeVal.keepAbove {c : FCtx} {s d : MachineData} {v : Mx.VReg} {x : BitVec 64}
    (hk : RegsKeep s d [.rax, .r11]) (hA : HomeAbove c v)
    (hb : ∀ a, (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) ≤ a → byte d.dmem a = byte s.dmem a)
    (hle : c.fr.edgeBase ≤ c.fr.size)
    (h : HomeVal c s v x) : HomeVal c d v x := by
  unfold HomeVal at h ⊢
  split at h
  · rename_i S hS
    obtain ⟨h1, h2, -⟩ := hA.1 S hS
    rw [hk S (by simp [h1, h2])]; exact h
  · rename_i k hk'
    have hsp : d.regs.get64 .rsp = s.regs.get64 .rsp := hk .rsp (by simp)
    have := hA.2 k hk'
    rw [hsp, load64_congr fun i hi => hb _ (by unfold Frame.spillOff Frame.rspOff; omega)]
    exact h

/-- One argument into the edge buffer: `rax := v`, `[rsp + off] := rax`. -/
theorem seq_edgeIn {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {v : Mx.VReg}
    {x : BitVec 64} {off : Nat} (hS : Spans I pc (sized (c.ldV .rax v ++ stRsp off .rax)))
    (hv : HomeVal c s v x)
    (hm : (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + off) 8).isSome)
    (hW : ∀ a, (s.regs.get64 .rsp).toNat + off ≤ a → a < (s.regs.get64 .rsp).toNat + off + 8 → ¬ I.ReadOnlyAt a)
    (hQ : ∀ d, d.df = s.df → RegsKeep s d [.rax, .r11] →
      d.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + off)) 8 x.toInt → Q d) :
    SeqWp I F Q pc (sized (c.ldV .rax v ++ stRsp off .rax)) s := by
  refine seq_then (P := fun d => d = { s with regs := s.regs.set64 .rax x }) hS
    (fun hS' hk => seq_ldV hS' (by decide) hv (hk _ rfl)) fun d hd hS2 => ?_
  subst hd
  have hsp : (s.regs.set64 .rax x).get64 .rsp = s.regs.get64 .rsp := get64_set64_other _ (by decide) _
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm
  refine seq_stRsp (old := old) hS2 (by decide) (by simpa [hsp] using hold) (by simpa [hsp] using hW)
    fun r hr => hQ _ rfl ?_ ?_
  · intro r' hr'
    have h1 : r' ≠ .rax := fun e => hr' (by simp [e])
    have h2 : r' ≠ .r11 := fun e => hr' (by simp [e])
    rcases hr with rfl | rfl
    · exact get64_set64_other _ h1 _
    · simp only [get64_set64_other _ h2, get64_set64_other _ h1]
  · simp [hsp, get64_set64_same]

/-- The first phase of `edgeMoves` on the pairs `l` (parameter,
argument), from edge entry `n`. -/
def ph1 (c : FCtx) : List (Mx.VReg × Mx.VReg) → Nat → Code
  | [], _ => []
  | (_, v) :: l, n => c.ldV .rax v ++ stRsp (c.fr.edgeOff n) .rax ++ ph1 c l (n + 1)

/-- The second phase. -/
def ph2 (c : FCtx) : List (Mx.VReg × Mx.VReg) → Nat → Code
  | [], _ => []
  | (p, _) :: l, n => ldRsp .rax (c.fr.edgeOff n) ++ c.stV p .rax ++ ph2 c l (n + 1)

theorem ph1_eq (c : FCtx) : ∀ (l : List (Mx.VReg × Mx.VReg)) (n : Nat),
    (l.zipIdx n).flatMap (fun ((_, v), j) => c.ldV .rax v ++ stRsp (c.fr.edgeOff j) .rax) = ph1 c l n
  | [], _ => rfl
  | (p, v) :: l, n => by simp only [List.zipIdx_cons, List.flatMap_cons, ph1, ph1_eq c l (n + 1)]

theorem ph2_eq (c : FCtx) : ∀ (l : List (Mx.VReg × Mx.VReg)) (n : Nat),
    (l.zipIdx n).flatMap (fun ((p, _), j) => ldRsp .rax (c.fr.edgeOff j) ++ c.stV p .rax) = ph2 c l n
  | [], _ => rfl
  | (p, v) :: l, n => by simp only [List.zipIdx_cons, List.flatMap_cons, ph2, ph2_eq c l (n + 1)]

theorem edgeMoves_eq (c : SCtx) (e : Mx.Edge) :
    c.edgeMoves e = ph1 c.toFCtx ((c.params e.target).zip e.args) 0 ++
      ph2 c.toFCtx ((c.params e.target).zip e.args) 0 := by
  simp only [SCtx.edgeMoves]
  rw [← ph1_eq, ← ph2_eq]

/-- What the first phase leaves: registers but `rax`, `r11` and the
direction flag kept, every byte outside entries `[n, n + len)` kept,
entry `n + i` holding `xs[i]`. -/
def Post1 (c : FCtx) (s d : MachineData) (n len : Nat) (xs : List (BitVec 64)) : Prop :=
  d.df = s.df ∧ RegsKeep s d [.rax, .r11] ∧
  (∀ a, (a < (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 8 * (n + len) ∨
      (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 8 * n ≤ a) → byte d.dmem a = byte s.dmem a) ∧
  ∀ i (h : i < xs.length), load64 d.dmem ((s.regs.get64 .rsp).toNat + c.fr.edgeOff (n + i)) = some xs[i]

/-- **The first phase**: every argument into its edge entry. -/
theorem seq_ph1 {c : FCtx} : ∀ (l : List (Mx.VReg × Mx.VReg)) (n : Nat) (xs : List (BitVec 64))
    {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ph1 c l n)) → xs.length = l.length →
    (∀ i (h : i < l.length) (h' : i < xs.length), HomeVal c s l[i].2 xs[i]) →
    (∀ i (h : i < l.length), HomeAbove c l[i].2) →
    c.fr.edgeBase + 8 * (n + l.length) ≤ c.fr.size → FrameOk I s c.fr →
    (∀ d, Post1 c s d n l.length xs → Q d) → SeqWp I F Q pc (sized (ph1 c l n)) s
  | [], n, xs, Q, pc, s, _, hl, _, _, _, _, hQ => by
    cases xs with
    | cons => cases hl
    | nil =>
      refine SeqWp.nil (hQ s ⟨rfl, RegsKeep.refl _ _, fun _ _ => rfl, fun i h => absurd h (by simp)⟩)
  | (p, v) :: l, n, xs, Q, pc, s, hS, hl, hv, hA, hsz, hF, hQ => by
    cases xs with
    | nil => cases hl
    | cons x xs =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [ph1] at hS ⊢
    have hlen : c.fr.edgeBase + 8 * (n + 1) ≤ c.fr.size := by simp at hsz; omega
    have hoff : c.fr.edgeOff n + 8 ≤ c.fr.size := by unfold Frame.edgeOff Frame.rspOff; omega
    obtain ⟨hm, hW⟩ := hF.slot hoff
    have hE : c.fr.edgeOff n = c.fr.size - c.fr.edgeBase - 8 * (n + 1) := by
      unfold Frame.edgeOff Frame.rspOff; omega
    have hF1 := hF.1
    refine seq_then (P := fun d => d.df = s.df ∧ RegsKeep s d [.rax, .r11] ∧
      d.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.edgeOff n)) 8 x.toInt) hS
      (fun hS' hk => seq_edgeIn hS' (hv 0 (by simp) (by simp)) hm hW fun d h1 h2 h3 => hk d ⟨h1, h2, h3⟩)
      fun d1 ⟨hd1f, hd1k, hd1m⟩ hS2 => ?_
    have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := hd1k .rsp (by simp)
    have hA8 : (s.regs.get64 .rsp).toNat + c.fr.edgeOff n + 8 ≤ 2 ^ 64 := by omega
    have hb1 : ∀ a, (a < (s.regs.get64 .rsp).toNat + c.fr.edgeOff n ∨
        (s.regs.get64 .rsp).toNat + c.fr.edgeOff n + 8 ≤ a) → byte d1.dmem a = byte s.dmem a := by
      intro a ha; rw [hd1m]; exact byte_storeInt8_out _ _ hA8 ha
    refine seq_ph1 l (n + 1) xs hS2 hl (fun i h h' => ?_) (fun i h => hA (i + 1) (by simp; omega))
      (by simp at hsz; rw [hsp1] at *; omega) (hF.keep hsp1 fun a ha => by
        rw [hd1m]; exact byte_storeInt8_isSome _ _ hA8 ha) fun d hd => hQ d ?_
    · have := hv (i + 1) (by simp; omega) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      refine HomeVal.keepAbove hd1k (hA (i + 1) (by simp; omega)) (fun a ha => hb1 a (.inr (by omega)))
        (by omega) this
    · obtain ⟨hdf, hdk, hdb, hdv⟩ := hd
      rw [hsp1] at hdb hdv
      refine ⟨hdf.trans hd1f, hd1k.trans hdk, fun a ha => ?_, fun i h => ?_⟩
      · rw [hdb a (by simp at ha ⊢; omega), hb1 a (by simp at ha; omega)]
      · cases i with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [load64_congr (m' := d1.dmem) fun j hj => hdb _ (by omega), hd1m]
          exact load64_storeInt_same _ _ hA8
        | succ i =>
          simp only [List.getElem_cons_succ]
          rw [show n + (i + 1) = n + 1 + i by omega]
          exact hdv i (by simp at h; omega)

end VerifiedCC.Proof.Emit
