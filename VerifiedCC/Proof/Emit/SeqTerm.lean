/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqAlu
import VerifiedCC.Proof.Emit.SeqFlt
import VerifiedCC.Proof.Emit.Scratch
import VerifiedCC.Proof.Emit.Place
import VerifiedCC.Proof.Emit.FrameFacts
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

/-- One edge entry into its parameter: `rax := [rsp + off]`, `p := rax`. -/
theorem seq_edgeOut {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {p : Mx.VReg}
    {x : BitVec 64} {off : Nat} (hS : Spans I pc (sized (ldRsp .rax off ++ c.stV p .rax)))
    (hx : load64 s.dmem ((s.regs.get64 .rsp).toNat + off) = some x)
    (hmap : ∀ k, c.a.loc p = .spill k →
      (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8).isSome ∧
      ∀ a, (s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ a →
        a < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 → ¬ I.ReadOnlyAt a)
    (hQ : ∀ d, StoredHome c { s with regs := s.regs.set64 .rax x } d p x → Q d) :
    SeqWp I F Q pc (sized (ldRsp .rax off ++ c.stV p .rax)) s := by
  rw [load64_cat8] at hx
  cases hb : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + off) 8 with
  | none => rw [hb] at hx; cases hx
  | some bs =>
  rw [hb] at hx
  have hxe : ofBytes bs = x := Option.some.inj hx
  subst hxe
  refine seq_then (P := fun d => d = { s with regs := s.regs.set64 .rax (ofBytes bs) }) hS
    (fun hS' hk => seq_ldRsp hS' (by decide) hb (hk _ rfl)) fun d hd hS2 => ?_
  subst hd
  have hsp : (s.regs.set64 .rax (ofBytes bs)).get64 .rsp = s.regs.get64 .rsp := get64_set64_other _ (by decide) _
  refine seq_stV hS2 (by decide) (fun k hk => by simpa [hsp] using hmap k hk) fun d hd => hQ d ?_
  simpa [get64_set64_same] using hd

/-- What the second phase leaves, for the pairs `l` from entry `n`. -/
def Post2 (c : FCtx) (s d : MachineData) (l : List (Mx.VReg × Mx.VReg)) (xs : List (BitVec 64)) : Prop :=
  d.df = s.df ∧ d.regs.get64 .rsp = s.regs.get64 .rsp ∧
  (∀ r, r ≠ .rax → r ≠ .r11 → (∀ q ∈ l, c.a.loc q.1 ≠ .reg r) → d.regs.get64 r = s.regs.get64 r) ∧
  (∀ a, (∀ q ∈ l, ∀ k, c.a.loc q.1 = .spill k →
      a < (s.regs.get64 .rsp).toNat + c.fr.spillOff k ∨ (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ a) →
    byte d.dmem a = byte s.dmem a) ∧
  (∀ v y, HomeAbove c v → (∀ q ∈ l, c.a.loc v ≠ c.a.loc q.1) → HomeVal c s v y → HomeVal c d v y) ∧
  ∀ i (h : i < l.length) (h' : i < xs.length), HomeVal c d l[i].1 xs[i]

/-- The effect of one home store, relative to the state before `rax` was
set. -/
theorem StoredHome.facts {c : FCtx} {s d : MachineData} {p : Mx.VReg} {x : BitVec 64}
    (h : StoredHome c { s with regs := s.regs.set64 .rax x } d p x) (hA : HomeAbove c p)
    (hF : FrameOk I s c.fr) (hle : c.fr.edgeBase ≤ c.fr.size) :
    d.df = s.df ∧ d.regs.get64 .rsp = s.regs.get64 .rsp ∧
    (∀ r, r ≠ .rax → r ≠ .r11 → c.a.loc p ≠ .reg r → d.regs.get64 r = s.regs.get64 r) ∧
    (∀ a, (∀ k, c.a.loc p = .spill k →
      a < (s.regs.get64 .rsp).toNat + c.fr.spillOff k ∨ (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ a) →
      byte d.dmem a = byte s.dmem a) ∧
    (∀ a, (byte s.dmem a).isSome → (byte d.dmem a).isSome) ∧
    HomeVal c d p x ∧
    (∀ v y, HomeAbove c v → c.a.loc v ≠ c.a.loc p → HomeVal c s v y → HomeVal c d v y) := by
  have hsp1 : (s.regs.set64 .rax x).get64 .rsp = s.regs.get64 .rsp := get64_set64_other _ (by decide) _
  have hrsp : d.regs.get64 .rsp = s.regs.get64 .rsp := by
    rw [h.rsp fun S hS => (hA.1 S hS).2.2]; exact hsp1
  have hslot : ∀ k, c.a.loc p = .spill k → c.fr.spillOff k + 8 ≤ c.fr.size ∧
      c.fr.size - c.fr.edgeBase ≤ c.fr.spillOff k := fun k hk => by
    have := hA.2 k hk; unfold Frame.spillOff Frame.rspOff; omega
  have hF1 := hF.1
  refine ⟨h.1, hrsp, fun r h1 h2 h3 => ?_, fun a ha => ?_, fun a ha => ?_, ?_, fun v y hv hne hvy => ?_⟩
  · obtain ⟨-, h⟩ := h
    split at h
    · rename_i S hS
      rw [h.1, get64_set64_other _ (fun e => h3 (by rw [hS, e])), get64_set64_other _ h1]
    · rw [h.1 r (by simp [h2]), get64_set64_other _ h1]
  · cases hp : c.a.loc p with
    | reg S => rw [h.dmem_reg hp]
    | spill k =>
      have := hslot k hp
      have := h.byte_out hp (by rw [hsp1]; omega) a (by rw [hsp1]; have := ha k hp; omega)
      exact this
  · obtain ⟨-, h⟩ := h
    split at h
    · rw [h.2]; exact ha
    · rename_i k hk
      have := hslot k hk
      rw [h.2, hsp1]; exact byte_storeInt8_isSome _ _ (by omega) ha
  · refine h.homeVal fun k hk => ?_
    have := hslot k hk; rw [hsp1]; omega
  · have hv1 : HomeVal c { s with regs := s.regs.set64 .rax x } v y :=
      HomeVal.keep (rs := [.rax]) (RegEffect.setReg (by simp))
        (by unfold HomeOut; split
            · rename_i S hS; simpa using (hv.1 S hS).1
            · simp) hvy
    refine h.homeVal_other hv1 (fun S' hS' => ⟨(hv.1 S' hS').2.1, fun S hS e => hne (by rw [hS', hS, e])⟩)
      fun k' hk' => ⟨fun S hS => (hA.1 S hS).2.2, fun k hk => ⟨?_, ?_⟩⟩
    · have := hslot k hk; rw [hsp1]; omega
    · have h1 := hA.2 k hk; have h2 := hv.2 k' hk'
      have hkk : k ≠ k' := fun e => hne (by rw [hk', hk, e])
      unfold Frame.spillOff Frame.rspOff; omega

/-- **The second phase**: every edge entry into its parameter's home. -/
theorem seq_ph2 {c : FCtx} : ∀ (l : List (Mx.VReg × Mx.VReg)) (n : Nat) (xs : List (BitVec 64))
    {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ph2 c l n)) → xs.length = l.length →
    (∀ i (h : i < xs.length), load64 s.dmem ((s.regs.get64 .rsp).toNat + c.fr.edgeOff (n + i)) = some xs[i]) →
    (∀ q ∈ l, HomeAbove c q.1) → (l.map fun q => c.a.loc q.1).Nodup →
    c.fr.edgeBase + 8 * (n + l.length) ≤ c.fr.size → FrameOk I s c.fr →
    (∀ d, Post2 c s d l xs → Q d) → SeqWp I F Q pc (sized (ph2 c l n)) s
  | [], n, xs, Q, pc, s, _, hl, _, _, _, _, _, hQ => by
    cases xs with
    | cons => cases hl
    | nil =>
      exact SeqWp.nil (hQ s ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => h,
        fun i h => absurd h (by simp)⟩)
  | (p, v) :: l, n, xs, Q, pc, s, hS, hl, hx, hA, hnd, hsz, hF, hQ => by
    cases xs with
    | nil => cases hl
    | cons x xs =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [ph2] at hS ⊢
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    obtain ⟨hnp, hnd⟩ := hnd
    have hpA := hA (p, v) (by simp)
    have hlA : ∀ q ∈ l, HomeAbove c q.1 := fun q hq => hA q (by simp [hq])
    have hle : c.fr.edgeBase ≤ c.fr.size := by simp at hsz; omega
    have hF1 := hF.1
    refine seq_then (P := fun d => StoredHome c { s with regs := s.regs.set64 .rax x } d p x) hS
      (fun hS' hk => seq_edgeOut hS' (by have := hx 0 (by simp); simpa using this)
        (fun k hk' => hF.slot (by have := hpA.2 k hk'; unfold Frame.spillOff Frame.rspOff; omega))
        fun d hd => hk d hd)
      fun d1 hd1 hS2 => ?_
    obtain ⟨hf1, hsp1, hr1, hb1, hs1, hp1, ho1⟩ := hd1.facts hpA hF hle
    have hlow : ∀ a, a < (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) → byte d1.dmem a = byte s.dmem a :=
      fun a ha => hb1 a fun k hk => .inl (by
        have := hpA.2 k hk; unfold Frame.spillOff Frame.rspOff; omega)
    refine seq_ph2 l (n + 1) xs hS2 hl (fun i h => ?_) hlA hnd (by simp at hsz; omega)
      (hF.keep hsp1 hs1) fun d hd => hQ d ?_
    · rw [hsp1, load64_congr (m' := s.dmem) fun j hj => hlow _ (by
        have : c.fr.edgeBase + 8 * (n + 1 + i + 1) ≤ c.fr.size := by simp at hsz; omega
        unfold Frame.edgeOff Frame.rspOff; omega)]
      have := hx (i + 1) (by simp; omega)
      simpa [show n + (i + 1) = n + 1 + i by omega] using this
    · obtain ⟨hdf, hdsp, hdr, hdb, hdo, hdv⟩ := hd
      rw [hsp1] at hdb
      refine ⟨hdf.trans hf1, hdsp.trans hsp1, fun r h1 h2 h3 => ?_, fun a ha => ?_,
        fun w y hw hne hwy => ?_, fun i h h' => ?_⟩
      · rw [hdr r h1 h2 fun q hq => h3 q (by simp [hq]), hr1 r h1 h2 (h3 (p, v) (by simp))]
      · rw [hdb a fun q hq => ha q (by simp [hq]), hb1 a (ha (p, v) (by simp))]
      · exact hdo w y hw (fun q hq => hne q (by simp [hq])) (ho1 w y hw (hne (p, v) (by simp)) hwy)
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact hdo p x hpA (fun q hq e => hnp q hq e.symm) hp1
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact hdv i (by simp at h; omega) (by simp at h'; omega)

/-- What an edge's moves leave, for the pairs `l` (parameter, argument)
whose arguments held `xs`: `rsp` and the direction flag kept; every
register but `rax`, `r11` and the parameters' registers kept; every byte
outside the edge buffer and the parameters' spill slots kept; every other
home above the edge buffer kept; each parameter's home holding its
argument's value. -/
def EdgePost (c : FCtx) (s d : MachineData) (l : List (Mx.VReg × Mx.VReg)) (xs : List (BitVec 64)) : Prop :=
  d.df = s.df ∧ d.regs.get64 .rsp = s.regs.get64 .rsp ∧
  (∀ r, r ≠ .rax → r ≠ .r11 → (∀ q ∈ l, c.a.loc q.1 ≠ .reg r) → d.regs.get64 r = s.regs.get64 r) ∧
  (∀ a, (a < (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 8 * l.length ∨
      (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) ≤ a) →
    (∀ q ∈ l, ∀ k, c.a.loc q.1 = .spill k →
      a < (s.regs.get64 .rsp).toNat + c.fr.spillOff k ∨ (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 ≤ a) →
    byte d.dmem a = byte s.dmem a) ∧
  (∀ v y, HomeAbove c v → (∀ q ∈ l, c.a.loc v ≠ c.a.loc q.1) → HomeVal c s v y → HomeVal c d v y) ∧
  ∀ i (h : i < l.length) (h' : i < xs.length), HomeVal c d l[i].1 xs[i]

/-- **The moves of an edge** (`edgeMoves`): all arguments are read before
any parameter is written, so afterwards each parameter's home holds the
value its argument's home held before, whatever the overlap of
parameters and arguments (a loop's back edge may permute them). The
parameters' homes must be distinct (`Assignment.Valid.inj`), all homes
involved above the edge buffer (`homeAbove_of_valid`), the frame mapped. -/
theorem seq_edgeMoves {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {e : Mx.Edge}
    {xs : List (BitVec 64)} (hS : Spans I pc (sized (c.edgeMoves e)))
    (hxl : xs.length = ((c.params e.target).zip e.args).length)
    (hv : ∀ i (h : i < ((c.params e.target).zip e.args).length) (h' : i < xs.length),
      HomeVal c.toFCtx s ((c.params e.target).zip e.args)[i].2 xs[i])
    (hA : ∀ q ∈ (c.params e.target).zip e.args, HomeAbove c.toFCtx q.1 ∧ HomeAbove c.toFCtx q.2)
    (hnd : (((c.params e.target).zip e.args).map fun q => c.a.loc q.1).Nodup)
    (hsz : c.fr.edgeBase + 8 * ((c.params e.target).zip e.args).length ≤ c.fr.size)
    (hF : FrameOk I s c.fr)
    (hQ : ∀ d, EdgePost c.toFCtx s d ((c.params e.target).zip e.args) xs → Q d) :
    SeqWp I F Q pc (sized (c.edgeMoves e)) s := by
  rw [edgeMoves_eq] at hS ⊢
  generalize (c.params e.target).zip e.args = l at *
  have hle : c.fr.edgeBase ≤ c.fr.size := by omega
  refine seq_then (P := fun d => Post1 c.toFCtx s d 0 l.length xs) hS
    (fun hS' hk => seq_ph1 l 0 xs hS' hxl (fun i h h' => hv i h h') (fun i h => (hA _ (List.getElem_mem h)).2)
      (by simpa using hsz) hF hk) fun d1 hd1 hS2 => ?_
  obtain ⟨hf1, hk1, hb1, hx1⟩ := hd1
  have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := hk1 .rsp (by simp)
  have hF1 : FrameOk I d1 c.fr := hF.keep hsp1 fun a ha => by
    by_cases h : (a < (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 8 * (0 + l.length) ∨
      (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 8 * 0 ≤ a)
    · rw [hb1 a h]; exact ha
    · have hF' := hF.1
      have := (hF.2 a (by omega) (by omega)).1
      -- inside the edge buffer: the first phase stored there
      have hj : ∃ j, j < xs.length ∧ (s.regs.get64 .rsp).toNat + c.fr.edgeOff j ≤ a ∧
          a < (s.regs.get64 .rsp).toNat + c.fr.edgeOff j + 8 := by
        refine ⟨((s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 1 - a) / 8, ?_, ?_, ?_⟩ <;>
          (try simp only [Frame.edgeOff, Frame.rspOff]) <;> omega
      obtain ⟨j, hj, h1, h2⟩ := hj
      have hl := hx1 j hj
      rw [load64_cat8] at hl
      cases hr : readBytes (byte d1.dmem) ((s.regs.get64 .rsp).toNat + c.fr.edgeOff (0 + j)) 8 with
      | none => rw [hr] at hl; cases hl
      | some bs =>
        obtain ⟨hlen, hk⟩ := mapM_range_some 8 bs hr
        have := hk (a - ((s.regs.get64 .rsp).toNat + c.fr.edgeOff j)) (by omega)
        rw [show (s.regs.get64 .rsp).toNat + c.fr.edgeOff (0 + j) + (a - ((s.regs.get64 .rsp).toNat + c.fr.edgeOff j)) = a
          by simp; omega] at this
        rw [this, List.getElem?_eq_getElem (by omega)]; rfl
  refine seq_ph2 l 0 xs hS2 hxl (fun i h => by rw [hsp1]; exact hx1 i h) (fun q hq => (hA q hq).1) hnd
    (by simpa using hsz) hF1 fun d hd => hQ d ?_
  obtain ⟨hdf, hdsp, hdr, hdb, hdo, hdv⟩ := hd
  rw [hsp1] at hdb
  refine ⟨hdf.trans hf1, hdsp.trans hsp1, fun r h1 h2 h3 => ?_, fun a ha ha' => ?_,
    fun v y hv' hne hvy => ?_, hdv⟩
  · rw [hdr r h1 h2 h3, hk1 r (by simp [h1, h2])]
  · rw [hdb a ha', hb1 a (by simpa using ha)]
  · refine hdo v y hv' hne (HomeVal.keepAbove hk1 hv' (fun a ha => hb1 a (.inr (by simpa using ha))) hle hvy)

/-! ### The side conditions from the frame and a valid assignment -/

theorem edgeCount_fold : ∀ (bs : List (IR.Label × Mx.Block)) (n : Nat),
    n ≤ bs.foldl (fun n (_, b) => match b.term with
      | .jmp e => max n e.args.length
      | .br _ _ _ _ t e => max n (max t.args.length e.args.length)
      | .ret _ | .trap => n) n ∧
    ∀ p ∈ bs, ∀ e ∈ p.2.term.edges, e.args.length ≤ bs.foldl (fun n (_, b) => match b.term with
      | .jmp e => max n e.args.length
      | .br _ _ _ _ t e => max n (max t.args.length e.args.length)
      | .ret _ | .trap => n) n
  | [], n => ⟨Nat.le_refl _, by simp⟩
  | (l, b) :: bs, n => by
    simp only [List.foldl_cons]
    generalize hm : (match b.term with
      | .jmp e => max n e.args.length
      | .br _ _ _ _ t e => max n (max t.args.length e.args.length)
      | .ret _ | .trap => n) = m
    obtain ⟨ih1, ih2⟩ := edgeCount_fold bs m
    have hnm : n ≤ m := by
      rw [← hm]; split <;> omega
    refine ⟨Nat.le_trans hnm ih1, fun p hp e he => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · refine Nat.le_trans ?_ ih1
      rw [← hm]
      have he' : e ∈ b.term.edges := he
      cases ht : b.term with
      | jmp e' =>
        rw [ht] at he'; change e ∈ [e'] at he'; rw [List.mem_singleton] at he'; subst he'
        simp only [ht]; omega
      | br w cc x y t f' =>
        rw [ht] at he'; change e ∈ [t, f'] at he'
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he'
        simp only [ht]; rcases he' with rfl | rfl <;> omega
      | ret v => rw [ht] at he'; change e ∈ [] at he'; cases he'
      | trap => rw [ht] at he'; change e ∈ [] at he'; cases he'
    · exact ih2 p hp e he

/-- An edge of a block of `f` passes at most `edgeCount f` arguments. -/
theorem edge_le_edgeCount {f : Mx.Func} {l : IR.Label} {b : Mx.Block} (hb : (l, b) ∈ f.blocks)
    {e : Mx.Edge} (he : e ∈ b.term.edges) : e.args.length ≤ edgeCount f :=
  (edgeCount_fold f.blocks 0).2 _ hb e he

/-- Under the allocator invariant, every virtual register of `f` has its
home above the edge buffer of `f`'s frame. -/
theorem homeAbove_of_safe {c : FCtx} {f : Mx.Func} (hfr : c.fr = Frame.ofFunc f c.a)
    (hs : HomesSafe c.a f.vregs) {v : Mx.VReg} (hv : v ∈ f.vregs) : HomeAbove c v := by
  refine ⟨fun S hS => ?_, fun k hk => ?_⟩
  · have := hs v hv S hS
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨this.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  · have hk' := spill_lt hv hk
    rw [hfr, (ofFunc_layout f c.a).edgeBase]
    omega

/-- Distinct virtual registers of `f` have distinct homes under a valid
assignment. -/
theorem locs_nodup {a : Assignment} {f : Mx.Func} (hval : a.Valid f) :
    ∀ (l : List (Mx.VReg × Mx.VReg)), (l.map (·.1)).Nodup → (∀ q ∈ l, q.1 ∈ f.vregs) →
      (l.map fun q => a.loc q.1).Nodup
  | [], _, _ => List.nodup_nil
  | q :: l, hn, hin => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn ⊢
    refine ⟨fun r hr e => hn.1 r hr (hval.inj _ (hin r (by simp [hr])) _ (hin q (by simp)) e),
      locs_nodup hval l hn.2 fun r hr => hin r (by simp [hr])⟩

/-- The edge buffer holds an edge of `f` (its frame is `Frame.ofFunc`). -/
theorem edge_fits {c : FCtx} {f : Mx.Func} (hfr : c.fr = Frame.ofFunc f c.a) {l : IR.Label} {b : Mx.Block}
    (hb : (l, b) ∈ f.blocks) {e : Mx.Edge} (he : e ∈ b.term.edges) (ps : List Mx.VReg) :
    c.fr.edgeBase + 8 * (ps.zip e.args).length ≤ c.fr.size := by
  have h1 := edge_le_edgeCount hb he
  have h2 := (ofFunc_layout f c.a).edgeEnd
  have h3 : (ps.zip e.args).length ≤ e.args.length := by simp; omega
  rw [hfr]; omega

/-! ### Returns -/

section ret
variable {Q : MachineState → Prop} {s : MachineData} {p : Std.Rco Int64}
  {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}

/-- `add R, k` (64 bits); flags arbitrary. -/
theorem wp_addImm {R : Reg64} {k : Nat} [Kraken.Labels] [SymbolResolver] (hp : I.canExec p)
    (hn : ∀ st, WpF I s.dmem F Q
      (next { s with regs := s.regs.set64 R (s.regs.get64 R + BitVec.ofNat 64 k), status := st })) :
    WpF I s.dmem F Q (Directive.interp (i64 (.add (.reg (r64 R)) (.imm (.int64 (Int64.ofNat k))))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, MachineData.setReg, r64, set_low64, get_low64, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  simpa [BitVec.add_comm] using hn _

end ret

/-- `shrink n` adds `n` to `rsp`, touching nothing else but the flags. -/
theorem seq_shrink : ∀ (n : Nat) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (shrink n)) →
    (∀ d, RegEffect s d [.rsp] → d.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 n → Q d) →
    SeqWp I F Q pc (sized (shrink n)) s
  | n, Q, pc, s, hS, hQ => by
    letI := I.exe.labels; letI := I.exe.resolver
    rw [shrink] at hS ⊢
    split
    · rename_i hle
      simp only [hle, dite_true] at hS
      split
      · rename_i h0
        subst h0
        exact SeqWp.nil (hQ s RegEffect.rfl' (by simp))
      · rename_i h0
        simp only [h0, ite_false] at hS
        exact SeqWp.one (wp_addImm hS.head fun st => ⟨rfl,
          hQ _ (RegEffect.setRegSt (by simp)) (by simp [get64_set64_same])⟩)
    · rename_i hle
      simp only [hle, dite_false] at hS
      refine SeqWp.head (wp_addImm hS.head fun st => ⟨rfl, ?_⟩)
      refine seq_shrink (n - shrinkMax) hS.tail fun d hd hdr => hQ d ?_ ?_
      · exact RegEffect.comp (rs₁ := [.rsp]) (rs := [.rsp]) (RegEffect.setRegSt (by simp)) hd (by simp) (by simp)
      · rw [hdr, get64_set64_same, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_sub_cancel' (Nat.le_of_lt (Nat.lt_of_not_le hle))]
termination_by n => n
decreasing_by unfold shrinkMax at *; omega

/-- Restoring saved registers: `r := [rsp + rspOff o]` for each save. -/
theorem seq_restore (fr : Frame) (val : Reg64 → BitVec 64) :
    ∀ (sv : List (Reg64 × Nat)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (sv.flatMap fun (r, o) => ldRsp r (fr.rspOff o))) →
    (∀ q ∈ sv, q.1 ≠ .rsp) →
    (∀ q ∈ sv, load64 s.dmem ((s.regs.get64 .rsp).toNat + fr.rspOff q.2) = some (val q.1)) →
    (∀ d, RegEffect s d (sv.map (·.1)) → (∀ q ∈ sv, d.regs.get64 q.1 = val q.1) → Q d) →
    SeqWp I F Q pc (sized (sv.flatMap fun (r, o) => ldRsp r (fr.rspOff o))) s
  | [], Q, pc, s, _, _, _, hQ => SeqWp.nil (hQ s RegEffect.rfl' (by simp))
  | (r, o) :: sv, Q, pc, s, hS, hsp, hl, hQ => by
    simp only [List.flatMap_cons] at hS ⊢
    have hl0 := hl (r, o) (by simp)
    rw [load64_cat8] at hl0
    cases hb : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + fr.rspOff o) 8 with
    | none => rw [hb] at hl0; cases hl0
    | some bs =>
    rw [hb] at hl0
    have hx : ofBytes bs = val r := Option.some.inj hl0
    have hr : r ≠ .rsp := hsp (r, o) (by simp)
    refine seq_then (P := fun d => d = { s with regs := s.regs.set64 r (val r) }) hS
      (fun hS' hk => seq_ldRsp hS' hr hb (by rw [hx]; exact hk _ rfl)) fun d1 hd1 hS2 => ?_
    subst hd1
    have hrsp : (s.regs.set64 r (val r)).get64 .rsp = s.regs.get64 .rsp := get64_set64_other _ (Ne.symm hr) _
    refine seq_restore fr val sv hS2 (fun q hq => hsp q (by simp [hq])) (fun q hq => ?_) fun d hd hdv => hQ d ?_ ?_
    · simp only [hrsp]; exact hl q (by simp [hq])
    · exact RegEffect.comp (RegEffect.setReg (rs := (r :: sv.map (·.1))) (by simp)) hd (by simp)
        (fun x hx => by simp at hx ⊢; exact .inr hx)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · by_cases hm : r ∈ sv.map (·.1)
        · obtain ⟨q', hq', he⟩ := List.mem_map.mp hm
          rw [← he]; exact hdv q' hq'
        · rw [hd.regs r hm, get64_set64_same]
      · exact hdv q hq

/-- **The epilogue** before its `ret`: the saves restored, the frame
popped. -/
theorem seq_epiPre {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    (val : Reg64 → BitVec 64)
    (hS : Spans I pc (sized (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8))))
    (hsp : ∀ q ∈ c.fr.saves, q.1 ≠ .rsp)
    (hl : ∀ q ∈ c.fr.saves, load64 s.dmem ((s.regs.get64 .rsp).toNat + c.fr.rspOff q.2) = some (val q.1))
    (hQ : ∀ d, RegEffect s d (.rsp :: c.fr.saves.map (·.1)) → (∀ q ∈ c.fr.saves, d.regs.get64 q.1 = val q.1) →
      d.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 (c.fr.size - 8) → Q d) :
    SeqWp I F Q pc (sized (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8))) s := by
  refine seq_then (P := fun d => RegEffect s d (c.fr.saves.map (·.1)) ∧ ∀ q ∈ c.fr.saves, d.regs.get64 q.1 = val q.1)
    hS (fun hS' hk => seq_restore c.fr val _ hS' hsp hl fun d h1 h2 => hk d ⟨h1, h2⟩) fun d1 ⟨he1, hv1⟩ hS2 => ?_
  have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := he1.regs .rsp fun hm => by
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm; exact hsp q hq he
  refine seq_shrink _ hS2 fun d hd hdr => hQ d ?_ (fun q hq => ?_) (by rw [hdr, hsp1])
  · exact RegEffect.comp he1 hd (fun x hx => by simp [hx]) (by simp)
  · rw [hd.regs q.1 (by simpa using hsp q hq)]; exact hv1 q hq

/-- `ret` as a jump: to the return address at `rsp`. -/
theorem jumpWp_ret {J : MachineState → Prop} {pc : Int64} {s : MachineData} {bs : List (BitVec 8)}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (i64 (w := .W64) .ret))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 8 = some bs)
    (hJ : J ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, Int64.ofBitVec (ofBytes bs)⟩) :
    JumpWp I F pc ⟨i64 (w := .W64) .ret, dirSize (i64 (w := .W64) .ret)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold JumpWp
  exact wp_ret (jmp := fun pc' d => .done ⟨d, pc'⟩)
    (next := fun d => .done ⟨d, pc + .ofNat (dirSize (i64 (w := .W64) .ret))⟩) (Q := J) (F := F) hp hr hJ

/-- `ret v`'s code: the result into `rax` (and an SSE one into `%xmm0`,
`retLd`), then the epilogue. -/
theorem term_ret (c : SCtx) (n : Nat) (v : Option (Bits × Mx.VReg)) :
    (c.term n (.ret v)).1 = (retLd c.toFCtx c.rflt v ++
      (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8))) ++
      [i64 (w := .W64) .ret] := by
  simp only [SCtx.term, epilogue, List.append_assoc]

/-- **A return.** From `rsp = B - size` (`B` the frame base) with the
saves' slots holding `val` and the return address `ra` at `B - 8`: the
result's home value into `rax` (and, of an SSE result, into `%xmm0`), the saved registers restored, `rsp = B`,
and control at `ra`. -/
theorem seq_ret {J : MachineState → Prop} {pc P0 : Int64} {s : MachineData} {c : SCtx}
    {v : Option (Bits × Mx.VReg)} {x : BitVec 64} {bs : List (BitVec 8)} (val : Reg64 → BitVec 64)
    (hS : Spans I pc (sized (retLd c.toFCtx c.rflt v ++
      (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8)))))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (i64 (w := .W64) .ret))⟩)
    (hv : ∀ w r, v = some (w, r) → HomeVal c.toFCtx s r x)
    (hsp : ∀ q ∈ c.fr.saves, q.1 ≠ .rsp ∧ q.1 ≠ .rax)
    (hl : ∀ q ∈ c.fr.saves, load64 s.dmem ((s.regs.get64 .rsp).toNat + c.fr.rspOff q.2) = some (val q.1))
    (h8 : 8 ≤ c.fr.size) (hov : (s.regs.get64 .rsp).toNat + c.fr.size ≤ 2 ^ 64)
    (hra : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + (c.fr.size - 8)) 8 = some bs)
    (hJ : ∀ d, d.dmem = s.dmem → d.df = s.df →
      RegsKeep s d (.rax :: .rsp :: c.fr.saves.map (·.1)) → (∀ q ∈ c.fr.saves, d.regs.get64 q.1 = val q.1) →
      d.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 c.fr.size →
      (v.isSome → d.regs.get64 .rax = x) → (v.isSome → c.rflt → xlo d .mm0 = x) →
      J ⟨d, Int64.ofBitVec (ofBytes bs)⟩) :
    SeqWp I F (JumpWp I F P0 ⟨i64 (w := .W64) .ret, dirSize (i64 (w := .W64) .ret)⟩ J) pc
      (sized (retLd c.toFCtx c.rflt v ++
        (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8)))) s := by
  refine seq_then (P := fun d => (RegsKeep s d [.rax] ∧ d.dmem = s.dmem ∧ d.df = s.df) ∧
      (v.isSome → d.regs.get64 .rax = x) ∧ (v.isSome → c.rflt → xlo d .mm0 = x)) hS
    (fun hS' hk => ?_) fun d1 ⟨⟨he1, hm1, hf1⟩, hx1, hz1⟩ hS2 => ?_
  · cases v with
    | none => exact SeqWp.nil (hk s ⟨⟨RegsKeep.refl _ _, rfl, rfl⟩, by simp, by simp⟩)
    | some p =>
      obtain ⟨w, r⟩ := p
      simp only [retLd] at hS' ⊢
      cases hfl : c.rflt
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hS' ⊢
        exact seq_ldV' hS' (by decide) (hv w r rfl) fun d hd hdx =>
          hk d ⟨⟨hd.regs, hd.dmem, hd.df⟩, fun _ => hdx, by simp [hfl]⟩
      · simp only [hfl, ↓reduceIte] at hS' ⊢
        refine seq_then (P := fun d => RegEffect s d [.rax] ∧ d.regs.get64 .rax = x) hS'
          (fun hS'' hk' => seq_ldV' hS'' (by decide) (hv w r rfl) fun d hd hdx => hk' d ⟨hd, hdx⟩)
          fun d ⟨hd, hdx⟩ hS3 => ?_
        exact seq_toX hS3 fun _ => SeqWp.nil (hk _ ⟨⟨hd.regs, hd.dmem, hd.df⟩, fun _ => hdx, fun _ _ => by
          simp only [xlo, get512_setLegacy_self, hdx, setWidth64_replaceLow_zext]⟩)
  have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := he1 .rsp (by simp)
  refine seq_epiPre (c := c.toFCtx) val hS2 (fun q hq => (hsp q hq).1)
    (fun q hq => by rw [hm1, hsp1]; exact hl q hq) fun d hd hdv hdr => ?_
  have hrsp : (d.regs.get64 .rsp).toNat = (s.regs.get64 .rsp).toNat + (c.fr.size - 8) := by
    have hlt : (s.regs.get64 .rsp).toNat < 2 ^ 64 := (s.regs.get64 .rsp).isLt
    rw [hdr, hsp1, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Width.bits]
    rw [Nat.mod_eq_of_lt (a := c.fr.size - 8) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrax : d.regs.get64 .rax = d1.regs.get64 .rax := hd.regs .rax (fun hm => by
      rcases List.mem_cons.mp hm with h | hm
      · exact absurd h (by decide)
      · obtain ⟨q, hq, he⟩ := List.mem_map.mp hm; exact (hsp q hq).2 he)
  refine jumpWp_ret hj (by rw [hrsp, hd.dmem, hm1]; exact hra) (hJ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact hd.dmem.trans hm1
  · exact hd.df.trans hf1
  · intro r hr
    simp only [List.mem_cons, not_or] at hr
    show (d.regs.set64 .rsp _).get64 r = _
    rw [get64_set64_other _ hr.2.1, hd.regs r (by simp [hr.2.1, hr.2.2]), he1 r (by simp [hr.1])]
  · intro q hq
    show (d.regs.set64 .rsp _).get64 q.1 = _
    rw [get64_set64_other _ (hsp q hq).1]; exact hdv q hq
  · show (d.regs.set64 .rsp _).get64 .rsp = _
    rw [get64_set64_same, hdr, hsp1, BitVec.add_assoc]
    congr 1
    rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  · intro hs
    show (d.regs.set64 .rsp _).get64 .rax = _
    rw [get64_set64_other _ (by decide), hrax]
    exact hx1 hs
  · intro hs hf
    show xlo d .mm0 = _
    rw [← hz1 hs hf]; unfold xlo; rw [hd.zmms _ (by simp [xmmRegs])]

/-! ### Agreement with `Mx`'s edges -/

theorem assignParams_nodup (ρ : Mx.Regs) : ∀ (ps : List Mx.VReg) (vs : List (BitVec 64)), ps.Nodup →
    ps.length = vs.length →
    (∀ i (h : i < ps.length) (h' : i < vs.length), Mx.assignParams ρ ps vs ps[i] = vs[i]) ∧
    ∀ r, r ∉ ps → Mx.assignParams ρ ps vs r = ρ r
  | [], [], _, _ => ⟨fun i h => absurd h (by simp), fun _ _ => rfl⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | p :: ps, v :: vs, hn, hl => by
    simp only [List.nodup_cons] at hn
    obtain ⟨ih1, ih2⟩ := assignParams_nodup ρ ps vs hn.2 (by simpa using hl)
    refine ⟨fun i h h' => ?_, fun r hr => ?_⟩
    · cases i with
      | zero => simp [Mx.assignParams, Mx.Regs.set]
      | succ i =>
        simp only [Mx.assignParams, Mx.Regs.set, List.getElem_cons_succ]
        have hne : ps[i]'(by simp at h; omega) ≠ p := fun e => hn.1 (e ▸ List.getElem_mem _)
        rw [if_neg hne]; exact ih1 i (by simp at h; omega) (by simp at h'; omega)
    · simp only [List.mem_cons, not_or] at hr
      simp only [Mx.assignParams, Mx.Regs.set, if_neg hr.1]; exact ih2 r hr.2

/-- `Mx.takeEdge`'s simultaneous assignment, for distinct parameters:
parameter `i` gets argument `i`'s value, every other register keeps its
value. -/
theorem assignParams_rev (ρ : Mx.Regs) (ps : List Mx.VReg) (vs : List (BitVec 64)) (hn : ps.Nodup)
    (hl : ps.length = vs.length) :
    (∀ i (h : i < ps.length) (h' : i < vs.length), Mx.assignParams ρ ps.reverse vs.reverse ps[i] = vs[i]) ∧
    ∀ r, r ∉ ps → Mx.assignParams ρ ps.reverse vs.reverse r = ρ r := by
  obtain ⟨h1, h2⟩ := assignParams_nodup ρ ps.reverse vs.reverse (by unfold List.Nodup at *; rw [List.pairwise_reverse]; exact hn.imp fun h e => h e.symm) (by simpa using hl)
  refine ⟨fun i h h' => ?_, fun r hr => h2 r (by simpa using hr)⟩
  have := h1 (ps.length - 1 - i) (by simp; omega) (by simp; omega)
  have e1 : ps.reverse[ps.length - 1 - i]'(by simp; omega) = ps[i] := by
    rw [List.getElem_reverse]; congr 1; omega
  have e2 : vs.reverse[ps.length - 1 - i]'(by simp; omega) = vs[i] := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [e1, e2] at this; exact this

/-! ### An edge: its moves, then the jump to the target block -/

theorem edge_eq (c : SCtx) (e : Mx.Edge) :
    c.edge e = (c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)]) ++ [jmpR .r11] := by
  simp [SCtx.edge, jumpTo_eq]

/-- **An edge** (`SCtx.edge`, also a trampoline's body): the moves, then
`r11` set to the target block's label, then the jump through it. -/
theorem seq_edge {J : MachineState → Prop} {pc P0 : Int64} {s : MachineData} {c : SCtx} {e : Mx.Edge}
    {xs : List (BitVec 64)}
    (hS : Spans I pc (sized (c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)])))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (jmpR .r11))⟩)
    (hxl : xs.length = ((c.params e.target).zip e.args).length)
    (hv : ∀ i (h : i < ((c.params e.target).zip e.args).length) (h' : i < xs.length),
      HomeVal c.toFCtx s ((c.params e.target).zip e.args)[i].2 xs[i])
    (hA : ∀ q ∈ (c.params e.target).zip e.args, HomeAbove c.toFCtx q.1 ∧ HomeAbove c.toFCtx q.2)
    (hnd : (((c.params e.target).zip e.args).map fun q => c.a.loc q.1).Nodup)
    (hsz : c.fr.edgeBase + 8 * ((c.params e.target).zip e.args).length ≤ c.fr.size)
    (hF : FrameOk I s c.fr)
    (hJ : ∀ d, EdgePost c.toFCtx s d ((c.params e.target).zip e.args) xs →
      J ⟨{ d with regs := d.regs.set64 .r11 (@Kraken.label! I.exe.labels (blockLabel c.o c.fi e.target)).toBitVec },
        @Kraken.label! I.exe.labels (blockLabel c.o c.fi e.target)⟩) :
    SeqWp I F (JumpWp I F P0 ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc
      (sized (c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)])) s :=
  seq_then (P := fun d => EdgePost c.toFCtx s d ((c.params e.target).zip e.args) xs) hS
    (fun hS' hk => seq_edgeMoves hS' hxl hv hA hnd hsz hF hk)
    fun d hd hS2 => seq_leaLabel hS2.head (jumpWp_jmpR hj (by simpa [get64_set64_same] using hJ d hd))


/-! ### Granted accesses (issue #998)

The `A` forms of this file's sequences: every access a directive is
granted satisfies `Av` (`SeqWpA`, and `JumpWpA` for the jump). The
frame's accesses (the edge buffer, the homes, the saves and the return
address, all between `rsp` and the frame base) meet `Av` under
`FrameAv`; the registers-only directives (the label loads, the jumps,
`shrink`, the comparisons) make no access (`NoAccDir`). -/

section Granted
variable {Av : DataAccess → Prop}

/-- `JumpWp` with every granted access satisfying `A`. -/
def JumpWpA (I : Image) (F : Fault → Prop) (A : DataAccess → Prop) (pc : Int64) (c : Kraken.Sized Directive)
    (J : MachineState → Prop) (s : MachineData) : Prop :=
  letI := I.exe.labels
  letI := I.exe.resolver
  WpA I s.dmem A F J
    (c.directive.interp s ⟨pc, pc + .ofNat c.size⟩ (fun d => .done ⟨d, pc + .ofNat c.size⟩)
      (fun pc' d => .done ⟨d, pc'⟩))

theorem JumpWpA.mono {J J' : MachineState → Prop} (hJ : ∀ t, J t → J' t) {pc : Int64} {c : Kraken.Sized Directive}
    {s : MachineData} (h : JumpWpA I F Av pc c J s) : JumpWpA I F Av pc c J' s :=
  WpA.mono hJ h

/-- A jump that makes no access: `JumpWp` is `JumpWpA`. -/
theorem JumpWp.toA_noAcc {J : MachineState → Prop} {pc : Int64} {c : Kraken.Sized Directive} {s : MachineData}
    (hn : NoAccDir c.directive) (h : JumpWp I F pc c J s) : JumpWpA I F Av pc c J s :=
  ⟨h, @NoAccDir.accA Av I.exe.labels I.exe.resolver _ hn _ s _ _ _⟩

theorem noAcc_jmpR (R : Reg64) : NoAccDir (jmpR R) := by
  unfold jmpR; simp only [i64, Directive.interp, Instr.interp, Operation.interp, RelRegOrMem.interp]; noacc

theorem noAcc_leaLabel (R : Reg64) (l : Kraken.Label) : NoAccDir (leaLabel R l) := by noacc

theorem jumpWpA_jmpR {J : MachineState → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (jmpR R))⟩)
    (hJ : J ⟨s, Int64.ofBitVec (s.regs.get64 R)⟩) :
    JumpWpA I F Av pc ⟨jmpR R, dirSize (jmpR R)⟩ J s :=
  JumpWp.toA_noAcc (noAcc_jmpR R) (jumpWp_jmpR hp hJ)

theorem seq_leaLabelA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {l : Kraken.Label} {cs : Code} (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (leaLabel R l))⟩)
    (hQ : SeqWpA I F Av Q (pc + .ofNat (dirSize (leaLabel R l))) (sized cs)
      { s with regs := s.regs.set64 R (@Kraken.label! I.exe.labels l).toBitVec }) :
    SeqWpA I F Av Q pc (sized (leaLabel R l :: cs)) s :=
  Step1.toA (noAcc_leaLabel R l) (seq_leaLabel (cs := []) (Q := SeqWpA I F Av Q _ (sized cs)) hp hQ)

theorem seq_jumpToA {J : MachineState → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label}
    (hS : Spans I pc (sized (jumpTo l)))
    (hJ : J ⟨{ s with regs := s.regs.set64 .r11 (@Kraken.label! I.exe.labels l).toBitVec },
      @Kraken.label! I.exe.labels l⟩) :
    SeqWpA I F Av (JumpWpA I F Av (pc + .ofNat (dirSize (leaLabel .r11 l))) ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc
      (sized [leaLabel .r11 l]) s :=
  SeqWp.toA_noAcc ⟨noAcc_leaLabel _ _, trivial⟩
    (SeqWp.mono (fun _ h => JumpWp.toA_noAcc (noAcc_jmpR _) h) (seq_jumpTo hS hJ))

/-- Every access of bytes between `rsp` and the end of the frame `fr`
satisfies `Av`. -/
def FrameAv (Av : DataAccess → Prop) (s : MachineData) (fr : Frame) : Prop :=
  ∀ lo n, (s.regs.get64 .rsp).toNat ≤ lo → lo + n ≤ (s.regs.get64 .rsp).toNat + fr.size → NatAv Av lo n

theorem FrameAv.keep {s d : MachineData} {fr : Frame} (h : FrameAv Av s fr)
    (hsp : d.regs.get64 .rsp = s.regs.get64 .rsp) : FrameAv Av d fr := by
  intro lo n h1 h2; rw [hsp] at h1 h2; exact h lo n h1 h2

theorem FrameAv.at {s : MachineData} {fr : Frame} (h : FrameAv Av s fr) {off n : Nat} (ho : off + n ≤ fr.size) :
    NatAv Av ((s.regs.get64 .rsp).toNat + off) n :=
  h _ _ (by omega) (by omega)

/-- A home whose spill slot (if any) is in the frame. -/
theorem FrameAv.home {s : MachineData} {c : FCtx} (h : FrameAv Av s c.fr) {v : Mx.VReg}
    (hv : ∀ k, c.a.loc v = .spill k → c.fr.spillOff k + 8 ≤ c.fr.size) : HomeAv c Av s v :=
  fun k hk => h.at (hv k hk)

theorem HomeAbove.fits {c : FCtx} {v : Mx.VReg} (hA : HomeAbove c v) (hle : c.fr.edgeBase ≤ c.fr.size) :
    ∀ k, c.a.loc v = .spill k → c.fr.spillOff k + 8 ≤ c.fr.size := fun k hk => by
  have := hA.2 k hk; unfold Frame.spillOff Frame.rspOff; omega

theorem seq_edgeInA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {v : Mx.VReg}
    {x : BitVec 64} {off : Nat} (hS : Spans I pc (sized (c.ldV .rax v ++ stRsp off .rax)))
    (hv : HomeVal c s v x)
    (hm : (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + off) 8).isSome)
    (hW : ∀ a, (s.regs.get64 .rsp).toNat + off ≤ a → a < (s.regs.get64 .rsp).toNat + off + 8 → ¬ I.ReadOnlyAt a)
    (hav : HomeAv c Av s v) (hao : NatAv Av ((s.regs.get64 .rsp).toNat + off) 8)
    (hQ : ∀ d, d.df = s.df → RegsKeep s d [.rax, .r11] →
      d.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + off)) 8 x.toInt → Q d) :
    SeqWpA I F Av Q pc (sized (c.ldV .rax v ++ stRsp off .rax)) s := by
  refine seq_thenA (P := fun d => d = { s with regs := s.regs.set64 .rax x }) hS
    (fun hS' hk => seq_ldVA hS' (by decide) hv hav (hk _ rfl)) fun d hd hS2 => ?_
  subst hd
  have hsp : (s.regs.set64 .rax x).get64 .rsp = s.regs.get64 .rsp := get64_set64_other _ (by decide) _
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm
  refine seq_stRspA (old := old) hS2 (by decide) (by simpa [hsp] using hold) (by simpa [hsp] using hW)
    (by show NatAv Av (((s.regs.set64 .rax x).get64 .rsp).toNat + off) 8; rw [hsp]; exact hao)
    fun r hr => hQ _ rfl ?_ ?_
  · intro r' hr'
    have h1 : r' ≠ .rax := fun e => hr' (by simp [e])
    have h2 : r' ≠ .r11 := fun e => hr' (by simp [e])
    rcases hr with rfl | rfl
    · exact get64_set64_other _ h1 _
    · simp only [get64_set64_other _ h2, get64_set64_other _ h1]
  · simp [hsp, get64_set64_same]

theorem seq_ph1A {c : FCtx} : ∀ (l : List (Mx.VReg × Mx.VReg)) (n : Nat) (xs : List (BitVec 64))
    {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ph1 c l n)) → xs.length = l.length →
    (∀ i (h : i < l.length) (h' : i < xs.length), HomeVal c s l[i].2 xs[i]) →
    (∀ i (h : i < l.length), HomeAbove c l[i].2) →
    c.fr.edgeBase + 8 * (n + l.length) ≤ c.fr.size → FrameOk I s c.fr → FrameAv Av s c.fr →
    (∀ d, Post1 c s d n l.length xs → Q d) → SeqWpA I F Av Q pc (sized (ph1 c l n)) s
  | [], n, xs, Q, pc, s, _, hl, _, _, _, _, _, hQ => by
    cases xs with
    | cons => cases hl
    | nil =>
      refine SeqWpA.nil (hQ s ⟨rfl, RegsKeep.refl _ _, fun _ _ => rfl, fun i h => absurd h (by simp)⟩)
  | (p, v) :: l, n, xs, Q, pc, s, hS, hl, hv, hA, hsz, hF, hFA, hQ => by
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
    refine seq_thenA (P := fun d => d.df = s.df ∧ RegsKeep s d [.rax, .r11] ∧
      d.dmem = Mem.storeInt s.dmem (BitVec.ofNat 64 ((s.regs.get64 .rsp).toNat + c.fr.edgeOff n)) 8 x.toInt) hS
      (fun hS' hk => seq_edgeInA hS' (hv 0 (by simp) (by simp)) hm hW
        (hFA.home (HomeAbove.fits (hA 0 (by simp)) (by omega))) (hFA.at hoff) fun d h1 h2 h3 => hk d ⟨h1, h2, h3⟩)
      fun d1 ⟨hd1f, hd1k, hd1m⟩ hS2 => ?_
    have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := hd1k .rsp (by simp)
    have hA8 : (s.regs.get64 .rsp).toNat + c.fr.edgeOff n + 8 ≤ 2 ^ 64 := by omega
    have hb1 : ∀ a, (a < (s.regs.get64 .rsp).toNat + c.fr.edgeOff n ∨
        (s.regs.get64 .rsp).toNat + c.fr.edgeOff n + 8 ≤ a) → byte d1.dmem a = byte s.dmem a := by
      intro a ha; rw [hd1m]; exact byte_storeInt8_out _ _ hA8 ha
    refine seq_ph1A l (n + 1) xs hS2 hl (fun i h h' => ?_) (fun i h => hA (i + 1) (by simp; omega))
      (by simp at hsz; rw [hsp1] at *; omega) (hF.keep hsp1 fun a ha => by
        rw [hd1m]; exact byte_storeInt8_isSome _ _ hA8 ha) (hFA.keep hsp1) fun d hd => hQ d ?_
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

theorem seq_edgeOutA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx} {p : Mx.VReg}
    {x : BitVec 64} {off : Nat} (hS : Spans I pc (sized (ldRsp .rax off ++ c.stV p .rax)))
    (hx : load64 s.dmem ((s.regs.get64 .rsp).toNat + off) = some x)
    (hmap : ∀ k, c.a.loc p = .spill k →
      (readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + c.fr.spillOff k) 8).isSome ∧
      ∀ a, (s.regs.get64 .rsp).toNat + c.fr.spillOff k ≤ a →
        a < (s.regs.get64 .rsp).toNat + c.fr.spillOff k + 8 → ¬ I.ReadOnlyAt a)
    (hao : NatAv Av ((s.regs.get64 .rsp).toNat + off) 8) (hav : HomeAv c Av s p)
    (hQ : ∀ d, StoredHome c { s with regs := s.regs.set64 .rax x } d p x → Q d) :
    SeqWpA I F Av Q pc (sized (ldRsp .rax off ++ c.stV p .rax)) s := by
  rw [load64_cat8] at hx
  cases hb : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + off) 8 with
  | none => rw [hb] at hx; cases hx
  | some bs =>
  rw [hb] at hx
  have hxe : ofBytes bs = x := Option.some.inj hx
  subst hxe
  refine seq_thenA (P := fun d => d = { s with regs := s.regs.set64 .rax (ofBytes bs) }) hS
    (fun hS' hk => seq_ldRspA hS' (by decide) hb hao (hk _ rfl)) fun d hd hS2 => ?_
  subst hd
  have hsp : (s.regs.set64 .rax (ofBytes bs)).get64 .rsp = s.regs.get64 .rsp := get64_set64_other _ (by decide) _
  refine seq_stVA hS2 (by decide) (fun k hk => by simpa [hsp] using hmap k hk) (HomeAv.of_rsp hsp hav)
    fun d hd => hQ d ?_
  simpa [get64_set64_same] using hd

theorem seq_ph2A {c : FCtx} : ∀ (l : List (Mx.VReg × Mx.VReg)) (n : Nat) (xs : List (BitVec 64))
    {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (ph2 c l n)) → xs.length = l.length →
    (∀ i (h : i < xs.length), load64 s.dmem ((s.regs.get64 .rsp).toNat + c.fr.edgeOff (n + i)) = some xs[i]) →
    (∀ q ∈ l, HomeAbove c q.1) → (l.map fun q => c.a.loc q.1).Nodup →
    c.fr.edgeBase + 8 * (n + l.length) ≤ c.fr.size → FrameOk I s c.fr → FrameAv Av s c.fr →
    (∀ d, Post2 c s d l xs → Q d) → SeqWpA I F Av Q pc (sized (ph2 c l n)) s
  | [], n, xs, Q, pc, s, _, hl, _, _, _, _, _, _, hQ => by
    cases xs with
    | cons => cases hl
    | nil =>
      exact SeqWpA.nil (hQ s ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ h => h,
        fun i h => absurd h (by simp)⟩)
  | (p, v) :: l, n, xs, Q, pc, s, hS, hl, hx, hA, hnd, hsz, hF, hFA, hQ => by
    cases xs with
    | nil => cases hl
    | cons x xs =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [ph2] at hS ⊢
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    obtain ⟨hnp, hnd⟩ := hnd
    have hpA := hA (p, v) (by simp)
    have hlA : ∀ q ∈ l, HomeAbove c q.1 := fun q hq => hA q (by simp [hq])
    have hle : c.fr.edgeBase ≤ c.fr.size := by simp at hsz; omega
    have hlen : c.fr.edgeBase + 8 * (n + 1) ≤ c.fr.size := by simp at hsz; omega
    have hoff : c.fr.edgeOff n + 8 ≤ c.fr.size := by unfold Frame.edgeOff Frame.rspOff; omega
    have hF1 := hF.1
    refine seq_thenA (P := fun d => StoredHome c { s with regs := s.regs.set64 .rax x } d p x) hS
      (fun hS' hk => seq_edgeOutA hS' (by have := hx 0 (by simp); simpa using this)
        (fun k hk' => hF.slot (by have := hpA.2 k hk'; unfold Frame.spillOff Frame.rspOff; omega))
        (hFA.at hoff) (hFA.home (HomeAbove.fits hpA hle)) fun d hd => hk d hd)
      fun d1 hd1 hS2 => ?_
    obtain ⟨hf1, hsp1, hr1, hb1, hs1, hp1, ho1⟩ := hd1.facts hpA hF hle
    have hlow : ∀ a, a < (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) → byte d1.dmem a = byte s.dmem a :=
      fun a ha => hb1 a fun k hk => .inl (by
        have := hpA.2 k hk; unfold Frame.spillOff Frame.rspOff; omega)
    refine seq_ph2A l (n + 1) xs hS2 hl (fun i h => ?_) hlA hnd (by simp at hsz; omega)
      (hF.keep hsp1 hs1) (hFA.keep hsp1) fun d hd => hQ d ?_
    · rw [hsp1, load64_congr (m' := s.dmem) fun j hj => hlow _ (by
        have : c.fr.edgeBase + 8 * (n + 1 + i + 1) ≤ c.fr.size := by simp at hsz; omega
        unfold Frame.edgeOff Frame.rspOff; omega)]
      have := hx (i + 1) (by simp; omega)
      simpa [show n + (i + 1) = n + 1 + i by omega] using this
    · obtain ⟨hdf, hdsp, hdr, hdb, hdo, hdv⟩ := hd
      rw [hsp1] at hdb
      refine ⟨hdf.trans hf1, hdsp.trans hsp1, fun r h1 h2 h3 => ?_, fun a ha => ?_,
        fun w y hw hne hwy => ?_, fun i h h' => ?_⟩
      · rw [hdr r h1 h2 fun q hq => h3 q (by simp [hq]), hr1 r h1 h2 (h3 (p, v) (by simp))]
      · rw [hdb a fun q hq => ha q (by simp [hq]), hb1 a (ha (p, v) (by simp))]
      · exact hdo w y hw (fun q hq => hne q (by simp [hq])) (ho1 w y hw (hne (p, v) (by simp)) hwy)
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          exact hdo p x hpA (fun q hq e => hnp q hq e.symm) hp1
        | succ i =>
          simp only [List.getElem_cons_succ]
          exact hdv i (by simp at h; omega) (by simp at h'; omega)


theorem seq_edgeMovesA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : SCtx} {e : Mx.Edge}
    {xs : List (BitVec 64)} (hS : Spans I pc (sized (c.edgeMoves e)))
    (hxl : xs.length = ((c.params e.target).zip e.args).length)
    (hv : ∀ i (h : i < ((c.params e.target).zip e.args).length) (h' : i < xs.length),
      HomeVal c.toFCtx s ((c.params e.target).zip e.args)[i].2 xs[i])
    (hA : ∀ q ∈ (c.params e.target).zip e.args, HomeAbove c.toFCtx q.1 ∧ HomeAbove c.toFCtx q.2)
    (hnd : (((c.params e.target).zip e.args).map fun q => c.a.loc q.1).Nodup)
    (hsz : c.fr.edgeBase + 8 * ((c.params e.target).zip e.args).length ≤ c.fr.size)
    (hF : FrameOk I s c.fr) (hFA : FrameAv Av s c.fr)
    (hQ : ∀ d, EdgePost c.toFCtx s d ((c.params e.target).zip e.args) xs → Q d) :
    SeqWpA I F Av Q pc (sized (c.edgeMoves e)) s := by
  rw [edgeMoves_eq] at hS ⊢
  generalize (c.params e.target).zip e.args = l at *
  have hle : c.fr.edgeBase ≤ c.fr.size := by omega
  refine seq_thenA (P := fun d => Post1 c.toFCtx s d 0 l.length xs) hS
    (fun hS' hk => seq_ph1A l 0 xs hS' hxl (fun i h h' => hv i h h') (fun i h => (hA _ (List.getElem_mem h)).2)
      (by simpa using hsz) hF hFA hk) fun d1 hd1 hS2 => ?_
  obtain ⟨hf1, hk1, hb1, hx1⟩ := hd1
  have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := hk1 .rsp (by simp)
  have hF1 : FrameOk I d1 c.fr := hF.keep hsp1 fun a ha => by
    by_cases h : (a < (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 8 * (0 + l.length) ∨
      (s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 8 * 0 ≤ a)
    · rw [hb1 a h]; exact ha
    · have hF' := hF.1
      have := (hF.2 a (by omega) (by omega)).1
      have hj : ∃ j, j < xs.length ∧ (s.regs.get64 .rsp).toNat + c.fr.edgeOff j ≤ a ∧
          a < (s.regs.get64 .rsp).toNat + c.fr.edgeOff j + 8 := by
        refine ⟨((s.regs.get64 .rsp).toNat + (c.fr.size - c.fr.edgeBase) - 1 - a) / 8, ?_, ?_, ?_⟩ <;>
          (try simp only [Frame.edgeOff, Frame.rspOff]) <;> omega
      obtain ⟨j, hj, h1, h2⟩ := hj
      have hl := hx1 j hj
      rw [load64_cat8] at hl
      cases hr : readBytes (byte d1.dmem) ((s.regs.get64 .rsp).toNat + c.fr.edgeOff (0 + j)) 8 with
      | none => rw [hr] at hl; cases hl
      | some bs =>
        obtain ⟨hlen, hk⟩ := mapM_range_some 8 bs hr
        have := hk (a - ((s.regs.get64 .rsp).toNat + c.fr.edgeOff j)) (by omega)
        rw [show (s.regs.get64 .rsp).toNat + c.fr.edgeOff (0 + j) + (a - ((s.regs.get64 .rsp).toNat + c.fr.edgeOff j)) = a
          by simp; omega] at this
        rw [this, List.getElem?_eq_getElem (by omega)]; rfl
  refine seq_ph2A l 0 xs hS2 hxl (fun i h => by rw [hsp1]; exact hx1 i h) (fun q hq => (hA q hq).1) hnd
    (by simpa using hsz) hF1 (hFA.keep hsp1) fun d hd => hQ d ?_
  obtain ⟨hdf, hdsp, hdr, hdb, hdo, hdv⟩ := hd
  rw [hsp1] at hdb
  refine ⟨hdf.trans hf1, hdsp.trans hsp1, fun r h1 h2 h3 => ?_, fun a ha ha' => ?_,
    fun v y hv' hne hvy => ?_, hdv⟩
  · rw [hdr r h1 h2 h3, hk1 r (by simp [h1, h2])]
  · rw [hdb a ha', hb1 a (by simpa using ha)]
  · refine hdo v y hv' hne (HomeVal.keepAbove hk1 hv' (fun a ha => hb1 a (.inr (by simpa using ha))) hle hvy)

/-- `seq_edge` with its granted accesses: all in the frame. -/
theorem seq_edgeA {J : MachineState → Prop} {pc P0 : Int64} {s : MachineData} {c : SCtx} {e : Mx.Edge}
    {xs : List (BitVec 64)}
    (hS : Spans I pc (sized (c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)])))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (jmpR .r11))⟩)
    (hxl : xs.length = ((c.params e.target).zip e.args).length)
    (hv : ∀ i (h : i < ((c.params e.target).zip e.args).length) (h' : i < xs.length),
      HomeVal c.toFCtx s ((c.params e.target).zip e.args)[i].2 xs[i])
    (hA : ∀ q ∈ (c.params e.target).zip e.args, HomeAbove c.toFCtx q.1 ∧ HomeAbove c.toFCtx q.2)
    (hnd : (((c.params e.target).zip e.args).map fun q => c.a.loc q.1).Nodup)
    (hsz : c.fr.edgeBase + 8 * ((c.params e.target).zip e.args).length ≤ c.fr.size)
    (hF : FrameOk I s c.fr) (hFA : FrameAv Av s c.fr)
    (hJ : ∀ d, EdgePost c.toFCtx s d ((c.params e.target).zip e.args) xs →
      J ⟨{ d with regs := d.regs.set64 .r11 (@Kraken.label! I.exe.labels (blockLabel c.o c.fi e.target)).toBitVec },
        @Kraken.label! I.exe.labels (blockLabel c.o c.fi e.target)⟩) :
    SeqWpA I F Av (JumpWpA I F Av P0 ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc
      (sized (c.edgeMoves e ++ [leaLabel .r11 (blockLabel c.o c.fi e.target)])) s :=
  seq_thenA (P := fun d => EdgePost c.toFCtx s d ((c.params e.target).zip e.args) xs) hS
    (fun hS' hk => seq_edgeMovesA hS' hxl hv hA hnd hsz hF hFA hk)
    fun d hd hS2 => seq_leaLabelA (cs := []) hS2.head (jumpWpA_jmpR hj (by simpa [get64_set64_same] using hJ d hd))

theorem noAcc_brSel (w : Bits) (cc : Mx.Cond) :
    NoAccCode (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))]) :=
  NoAccCode.append (by simp only [cmpCore]; noacc_code) (by noacc_code)

theorem seq_brTailA {J : MachineState → Prop} {pc P0 : Int64} {s0 s : MachineData} {c : SCtx} {w : Bits}
    {cc : Mx.Cond} {a : Mx.VReg} {b : Mx.Opnd} {x y T Fv : BitVec 64}
    (hS : Spans I pc (sized (c.ldOp w .rcx b ++ (c.ldV .rax a ++
      (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))])))))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (jmpR .r11))⟩)
    (he2 : RegEffect s0 s [.r11, .r10]) (h11 : s.regs.get64 .r11 = T) (h10 : s.regs.get64 .r10 = Fv)
    (hb : OpVal c I s w b y) (hok : OpOK c b)
    (ha : HomeVal c.toFCtx s a x) (hao : HomeOut c.toFCtx a [.rcx, .rdx])
    (hbA : OpAv c I Av s w b) (haA : HomeAv c.toFCtx Av s a)
    (hJ : ∀ d, RegEffect s0 d [.r11, .r10, .rax, .rcx, .rdx] →
      J ⟨d, Int64.ofBitVec (if Val.cond cc w x y then T else Fv)⟩) :
    SeqWpA I F Av (JumpWpA I F Av P0 ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc
      (sized (c.ldOp w .rcx b ++ (c.ldV .rax a ++
        (cmpCore w ++ [i64 (w := .W64) (.cmovcc (kcond (negCond cc)) (r64 .r11) (.reg (r64 .r10)))])))) s := by
  refine seq_thenA (P := fun d => RegEffect s d [.rcx, .rcx, .rdx] ∧ d.regs.get64 .rcx = y) hS
    (fun hS' hk => seq_ldOpA hS' (by decide) hb hok hbA fun d hd hdy => hk d ⟨hd, hdy⟩)
    fun d ⟨hd, hdy⟩ hS3 => ?_
  refine seq_thenA (P := fun e => RegEffect d e [.rax] ∧ e.regs.get64 .rax = x) hS3
    (fun hS' hk => seq_ldV'A hS' (by decide) (ha.keep hd (hao.mono (by simp))) (haA.keep hd (by simp))
      fun e he hex => hk e ⟨he, hex⟩)
    fun e ⟨he, hex⟩ hS4 => ?_
  have he11 : e.regs.get64 .r11 = T := by
    rw [he.regs .r11 (by simp), hd.regs .r11 (by simp), h11]
  have he10 : e.regs.get64 .r10 = Fv := by
    rw [he.regs .r10 (by simp), hd.regs .r10 (by simp), h10]
  have hey : e.regs.get64 .rcx = y := by rw [he.regs .rcx (by simp), hdy]
  refine SeqWpA.mono (fun g ⟨hg, hge⟩ => ?_)
    (SeqWp.toA_noAcc (noAcc_brSel w cc) (branchSel_ok cc w x y T Fv e _ hex hey he11 he10 hS4))
  refine jumpWpA_jmpR hj ?_
  have hall : RegEffect s0 g [.r11, .r10, .rax, .rcx, .rdx] :=
    RegEffect.comp (rs₁ := [.r11, .r10, .rax, .rcx, .rdx])
      (RegEffect.comp (rs₁ := [.r11, .r10, .rax, .rcx, .rdx])
        (RegEffect.comp (rs := [.r11, .r10, .rax, .rcx, .rdx]) he2 hd (by simp) (by simp)) he (by simp) (by simp))
      hge (by simp) (by simp)
  rw [hg]; exact hJ g hall

/-- `seq_br` with its granted accesses: the homes it reads (`HomeAv`)
and the operand's memory (`OpMemAv`). -/
theorem seq_brA {J : MachineState → Prop} {pc P0 : Int64} {s : MachineData} {c : SCtx} {w : Bits}
    {cc : Mx.Cond} {a : Mx.VReg} {b : Mx.Opnd} {lt lf : Kraken.Label} {x y : BitVec 64}
    (hS : Spans I pc (sized (brPre c w cc a b lt lf)))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (jmpR .r11))⟩)
    (hb : OpVal c I s w b y) (hok : OpOK c b) (hbo : OpOut c b [.r11, .r10])
    (ha : HomeVal c.toFCtx s a x) (hao : HomeOut c.toFCtx a [.r11, .r10, .rcx, .rdx])
    (hbv : ∀ v ∈ b.vregs, HomeAv c.toFCtx Av s v) (hbm : OpMemAv c I Av s w b) (haA : HomeAv c.toFCtx Av s a)
    (hJ : ∀ d, RegEffect s d [.r11, .r10, .rax, .rcx, .rdx] →
      J ⟨d, if Val.cond cc w x y then @Kraken.label! I.exe.labels lt else @Kraken.label! I.exe.labels lf⟩) :
    SeqWpA I F Av (JumpWpA I F Av P0 ⟨jmpR .r11, dirSize (jmpR .r11)⟩ J) pc (sized (brPre c w cc a b lt lf)) s := by
  letI := I.exe.labels
  unfold brPre at hS ⊢
  refine seq_leaLabelA hS.head (seq_leaLabelA hS.tail.head ?_)
  have he2 : RegEffect s { { s with regs := s.regs.set64 .r11 (Kraken.label! lt).toBitVec } with
      regs := (s.regs.set64 .r11 (Kraken.label! lt).toBitVec).set64 .r10 (Kraken.label! lf).toBitVec }
      [.r11, .r10] :=
    RegEffect.comp (RegEffect.setReg (R := .r11) (rs := [.r11]) (by simp))
      (RegEffect.setReg (R := .r10) (rs := [.r10]) (by simp)) (by simp) (by simp)
  refine seq_brTailA (T := (Kraken.label! lt).toBitVec) (Fv := (Kraken.label! lf).toBitVec)
    hS.tail.tail hj he2 (by simp [get64_set64]) (by simp [get64_set64])
    (hb.keep he2 hbo) hok (ha.keep he2 (hao.mono (by simp))) (hao.mono (by simp))
    (opAv_of (fun v hv => (hbv v hv).keep he2 (by simp)) (hbm.keep hb he2 hbo)) (haA.keep he2 (by simp)) fun d hd => ?_
  have := hJ d hd
  revert this; cases Val.cond cc w x y <;> simp

theorem seq_restoreA (fr : Frame) (val : Reg64 → BitVec 64) :
    ∀ (sv : List (Reg64 × Nat)) {Q : MachineData → Prop} {pc : Int64} {s : MachineData},
    Spans I pc (sized (sv.flatMap fun (r, o) => ldRsp r (fr.rspOff o))) →
    (∀ q ∈ sv, q.1 ≠ .rsp) →
    (∀ q ∈ sv, load64 s.dmem ((s.regs.get64 .rsp).toNat + fr.rspOff q.2) = some (val q.1)) →
    (∀ q ∈ sv, NatAv Av ((s.regs.get64 .rsp).toNat + fr.rspOff q.2) 8) →
    (∀ d, RegEffect s d (sv.map (·.1)) → (∀ q ∈ sv, d.regs.get64 q.1 = val q.1) → Q d) →
    SeqWpA I F Av Q pc (sized (sv.flatMap fun (r, o) => ldRsp r (fr.rspOff o))) s
  | [], Q, pc, s, _, _, _, _, hQ => SeqWpA.nil (hQ s RegEffect.rfl' (by simp))
  | (r, o) :: sv, Q, pc, s, hS, hsp, hl, hav, hQ => by
    simp only [List.flatMap_cons] at hS ⊢
    have hl0 := hl (r, o) (by simp)
    rw [load64_cat8] at hl0
    cases hb : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + fr.rspOff o) 8 with
    | none => rw [hb] at hl0; cases hl0
    | some bs =>
    rw [hb] at hl0
    have hx : ofBytes bs = val r := Option.some.inj hl0
    have hr : r ≠ .rsp := hsp (r, o) (by simp)
    refine seq_thenA (P := fun d => d = { s with regs := s.regs.set64 r (val r) }) hS
      (fun hS' hk => seq_ldRspA hS' hr hb (hav (r, o) (by simp)) (by rw [hx]; exact hk _ rfl)) fun d1 hd1 hS2 => ?_
    subst hd1
    have hrsp : (s.regs.set64 r (val r)).get64 .rsp = s.regs.get64 .rsp := get64_set64_other _ (Ne.symm hr) _
    refine seq_restoreA fr val sv hS2 (fun q hq => hsp q (by simp [hq])) (fun q hq => ?_) (fun q hq => ?_)
      fun d hd hdv => hQ d ?_ ?_
    · simp only [hrsp]; exact hl q (by simp [hq])
    · show NatAv Av (((s.regs.set64 r (val r)).get64 .rsp).toNat + fr.rspOff q.2) 8
      rw [hrsp]; exact hav q (by simp [hq])
    · exact RegEffect.comp (RegEffect.setReg (rs := (r :: sv.map (·.1))) (by simp)) hd (by simp)
        (fun x hx => by simp at hx ⊢; exact .inr hx)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · by_cases hm : r ∈ sv.map (·.1)
        · obtain ⟨q', hq', he⟩ := List.mem_map.mp hm
          rw [← he]; exact hdv q' hq'
        · rw [hd.regs r hm, get64_set64_same]
      · exact hdv q hq

theorem noAcc_addRsp (k : Int64) : NoAccDir (i64 (.add (.reg (r64 .rsp)) (.imm (.int64 k)))) := by noacc

theorem noAcc_shrink (n : Nat) : NoAccCode (shrink n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [shrink]
    split
    · split
      · trivial
      · exact ⟨noAcc_addRsp _, trivial⟩
    · rename_i hle
      exact NoAccCode.cons (noAcc_addRsp _) (ih _ (by unfold shrinkMax at *; omega))

theorem seq_epiPreA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {c : FCtx}
    (val : Reg64 → BitVec 64)
    (hS : Spans I pc (sized (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8))))
    (hsp : ∀ q ∈ c.fr.saves, q.1 ≠ .rsp)
    (hl : ∀ q ∈ c.fr.saves, load64 s.dmem ((s.regs.get64 .rsp).toNat + c.fr.rspOff q.2) = some (val q.1))
    (hav : ∀ q ∈ c.fr.saves, NatAv Av ((s.regs.get64 .rsp).toNat + c.fr.rspOff q.2) 8)
    (hQ : ∀ d, RegEffect s d (.rsp :: c.fr.saves.map (·.1)) → (∀ q ∈ c.fr.saves, d.regs.get64 q.1 = val q.1) →
      d.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 (c.fr.size - 8) → Q d) :
    SeqWpA I F Av Q pc (sized (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8))) s := by
  refine seq_thenA (P := fun d => RegEffect s d (c.fr.saves.map (·.1)) ∧ ∀ q ∈ c.fr.saves, d.regs.get64 q.1 = val q.1)
    hS (fun hS' hk => seq_restoreA c.fr val _ hS' hsp hl hav fun d h1 h2 => hk d ⟨h1, h2⟩) fun d1 ⟨he1, hv1⟩ hS2 => ?_
  have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := he1.regs .rsp fun hm => by
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm; exact hsp q hq he
  refine SeqWp.toA_noAcc (noAcc_shrink _) (seq_shrink _ hS2 fun d hd hdr => hQ d ?_ (fun q hq => ?_) (by rw [hdr, hsp1]))
  · exact RegEffect.comp he1 hd (fun x hx => by simp [hx]) (by simp)
  · rw [hd.regs q.1 (by simpa using hsp q hq)]; exact hv1 q hq

/-- `wp_ret` with the read of the return address granted satisfying `Av`. -/
theorem wpA_ret [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData}
    {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    {bs : List (BitVec 8)} (hp : I.canExec p)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 8 = some bs)
    (hS : Av (.read (accSpan (s.regs.get64 .rsp) 8)))
    (hn : WpA I s.dmem Av F Q (jmp (Int64.ofBitVec (ofBytes bs)) { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) })) :
    WpA I s.dmem Av F Q (Directive.interp (i64 (w := .W64) .ret) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, Operation.interp, MachineData.load]
  refine wpA_exec hp ?_
  refine wpA_read _ _ (by rw [uint64_ofNat_bytes, hr]; rfl) (by rw [uint64_ofNat_bytes]; exact hS) ?_
  have hl := (mapM_range_some 8 bs hr).1
  simp only [Width.bytes, loadInt_some' hr]
  rw [ofInt_ofBytes_list bs hl]
  simpa using hn

theorem jumpWpA_ret {J : MachineState → Prop} {pc : Int64} {s : MachineData} {bs : List (BitVec 8)}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (i64 (w := .W64) .ret))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp).toNat 8 = some bs)
    (hav : NatAv Av (s.regs.get64 .rsp).toNat 8)
    (hJ : J ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, Int64.ofBitVec (ofBytes bs)⟩) :
    JumpWpA I F Av pc ⟨i64 (w := .W64) .ret, dirSize (i64 (w := .W64) .ret)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  unfold JumpWpA
  exact wpA_ret (jmp := fun pc' d => .done ⟨d, pc'⟩)
    (next := fun d => .done ⟨d, pc + .ofNat (dirSize (i64 (w := .W64) .ret))⟩) (Q := J) (F := F) hp hr
    (hav.read rfl (add_le_of_readBytes (by rw [hr]; rfl))) ⟨hJ, trivial⟩


theorem noAcc_toX0 : NoAccDir (toX (.xmm .mm0) .rax) := by noacc

/-- `seq_ret` with its granted accesses: the result's home (`HomeAv`),
the saves and the return address (in the frame). -/
theorem seq_retA {J : MachineState → Prop} {pc P0 : Int64} {s : MachineData} {c : SCtx}
    {v : Option (Bits × Mx.VReg)} {x : BitVec 64} {bs : List (BitVec 8)} (val : Reg64 → BitVec 64)
    (hS : Spans I pc (sized (retLd c.toFCtx c.rflt v ++
      (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8)))))
    (hj : I.canExec ⟨P0, P0 + .ofNat (dirSize (i64 (w := .W64) .ret))⟩)
    (hv : ∀ w r, v = some (w, r) → HomeVal c.toFCtx s r x)
    (hsp : ∀ q ∈ c.fr.saves, q.1 ≠ .rsp ∧ q.1 ≠ .rax)
    (hl : ∀ q ∈ c.fr.saves, load64 s.dmem ((s.regs.get64 .rsp).toNat + c.fr.rspOff q.2) = some (val q.1))
    (h8 : 8 ≤ c.fr.size) (hov : (s.regs.get64 .rsp).toNat + c.fr.size ≤ 2 ^ 64)
    (hra : readBytes (byte s.dmem) ((s.regs.get64 .rsp).toNat + (c.fr.size - 8)) 8 = some bs)
    (hvA : ∀ w r, v = some (w, r) → HomeAv c.toFCtx Av s r)
    (hsA : ∀ q ∈ c.fr.saves, NatAv Av ((s.regs.get64 .rsp).toNat + c.fr.rspOff q.2) 8)
    (hraA : NatAv Av ((s.regs.get64 .rsp).toNat + (c.fr.size - 8)) 8)
    (hJ : ∀ d, d.dmem = s.dmem → d.df = s.df →
      RegsKeep s d (.rax :: .rsp :: c.fr.saves.map (·.1)) → (∀ q ∈ c.fr.saves, d.regs.get64 q.1 = val q.1) →
      d.regs.get64 .rsp = s.regs.get64 .rsp + BitVec.ofNat 64 c.fr.size →
      (v.isSome → d.regs.get64 .rax = x) → (v.isSome → c.rflt → xlo d .mm0 = x) →
      J ⟨d, Int64.ofBitVec (ofBytes bs)⟩) :
    SeqWpA I F Av (JumpWpA I F Av P0 ⟨i64 (w := .W64) .ret, dirSize (i64 (w := .W64) .ret)⟩ J) pc
      (sized (retLd c.toFCtx c.rflt v ++
        (c.fr.saves.flatMap (fun (r, o) => ldRsp r (c.fr.rspOff o)) ++ shrink (c.fr.size - 8)))) s := by
  refine seq_thenA (P := fun d => (RegsKeep s d [.rax] ∧ d.dmem = s.dmem ∧ d.df = s.df) ∧
      (v.isSome → d.regs.get64 .rax = x) ∧ (v.isSome → c.rflt → xlo d .mm0 = x)) hS
    (fun hS' hk => ?_) fun d1 ⟨⟨he1, hm1, hf1⟩, hx1, hz1⟩ hS2 => ?_
  · cases v with
    | none => exact SeqWpA.nil (hk s ⟨⟨RegsKeep.refl _ _, rfl, rfl⟩, by simp, by simp⟩)
    | some p =>
      obtain ⟨w, r⟩ := p
      simp only [retLd] at hS' ⊢
      cases hfl : c.rflt
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hS' ⊢
        exact seq_ldV'A hS' (by decide) (hv w r rfl) (hvA w r rfl) fun d hd hdx =>
          hk d ⟨⟨hd.regs, hd.dmem, hd.df⟩, fun _ => hdx, by simp [hfl]⟩
      · simp only [hfl, ↓reduceIte] at hS' ⊢
        refine seq_thenA (P := fun d => RegEffect s d [.rax] ∧ d.regs.get64 .rax = x) hS'
          (fun hS'' hk' => seq_ldV'A hS'' (by decide) (hv w r rfl) (hvA w r rfl) fun d hd hdx => hk' d ⟨hd, hdx⟩)
          fun d ⟨hd, hdx⟩ hS3 => ?_
        exact SeqWp.toA_noAcc (code := [toX (.xmm .mm0) .rax]) ⟨noAcc_toX0, trivial⟩
          (seq_toX hS3 fun _ => SeqWp.nil (hk _ ⟨⟨hd.regs, hd.dmem, hd.df⟩, fun _ => hdx, fun _ _ => by
            simp only [xlo, get512_setLegacy_self, hdx, setWidth64_replaceLow_zext]⟩))
  have hsp1 : d1.regs.get64 .rsp = s.regs.get64 .rsp := he1 .rsp (by simp)
  refine seq_epiPreA (c := c.toFCtx) val hS2 (fun q hq => (hsp q hq).1)
    (fun q hq => by rw [hm1, hsp1]; exact hl q hq) (fun q hq => by rw [hsp1]; exact hsA q hq)
    fun d hd hdv hdr => ?_
  have hrsp : (d.regs.get64 .rsp).toNat = (s.regs.get64 .rsp).toNat + (c.fr.size - 8) := by
    have hlt : (s.regs.get64 .rsp).toNat < 2 ^ 64 := (s.regs.get64 .rsp).isLt
    rw [hdr, hsp1, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [Width.bits]
    rw [Nat.mod_eq_of_lt (a := c.fr.size - 8) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrax : d.regs.get64 .rax = d1.regs.get64 .rax := hd.regs .rax (fun hm => by
      rcases List.mem_cons.mp hm with h | hm
      · exact absurd h (by decide)
      · obtain ⟨q, hq, he⟩ := List.mem_map.mp hm; exact (hsp q hq).2 he)
  refine jumpWpA_ret hj (by rw [hrsp, hd.dmem, hm1]; exact hra) (by rw [hrsp]; exact hraA) (hJ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact hd.dmem.trans hm1
  · exact hd.df.trans hf1
  · intro r hr
    simp only [List.mem_cons, not_or] at hr
    show (d.regs.set64 .rsp _).get64 r = _
    rw [get64_set64_other _ hr.2.1, hd.regs r (by simp [hr.2.1, hr.2.2]), he1 r (by simp [hr.1])]
  · intro q hq
    show (d.regs.set64 .rsp _).get64 q.1 = _
    rw [get64_set64_other _ (hsp q hq).1]; exact hdv q hq
  · show (d.regs.set64 .rsp _).get64 .rsp = _
    rw [get64_set64_same, hdr, hsp1, BitVec.add_assoc]
    congr 1
    rw [show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  · intro hs
    show (d.regs.set64 .rsp _).get64 .rax = _
    rw [get64_set64_other _ (by decide), hrax]
    exact hx1 hs
  · intro hs hf
    show xlo d .mm0 = _
    rw [← hz1 hs hf]; unfold xlo; rw [hd.zmms _ (by simp [xmmRegs])]

end Granted

end VerifiedCC.Proof.Emit
