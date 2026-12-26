/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimCallIn
import VerifiedCC.Proof.Emit.SimEntry
import VerifiedCC.Proof.Emit.VaCall
import VerifiedCC.Bridge.Access

/-!
# Calls

* **Kraken's `call`** (`jumpWp_callRel`, `jumpWp_callReg`): the address of
  the next instruction pushed at `rsp - 8`, control at the target; if
  the push is refused, its fault is the implicit stack access of `call`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open scoped VerifiedCC.Backend.X64.Mx.FuncEq

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Kraken's `call` -/

/-- `call l` (`rel32`). -/
def callRel (l : Kraken.Label) : Directive := i64 (w := .W64) (.call (relTo l) false)

/-- `call R`. -/
def callReg (R : Reg64) : Directive := i64 (w := .W64) (.call (.reg (r64 R)) false)

/-! ## `%al := 0` before a call (`alZero`) -/

section AlZero

variable {I : Image} {F : Fault → Prop}

/-- `xor eax, eax` (`alZero`): `rax` is `0` (the 32-bit write zeroes its
upper half too) and the status flags are whatever the instruction leaves
(`ZF` set, for one); `hn` holds for any of them. -/
theorem wp_alZero [Kraken.Labels] [SymbolResolver] {Q : MachineState → Prop} {s : MachineData}
    {p : Std.Rco Int64} {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects} (hp : I.canExec p)
    (hn : ∀ st, WpF I s.dmem F Q (next { s with regs := s.regs.set64 .rax 0, status := st })) :
    WpF I s.dmem F Q (Directive.interp alZero s p next jmp) := by
  simp only [alZero, i64, Directive.interp, Instr.interp, WpF, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  refine ⟨hp, fun _ => ?_⟩
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate Width.W32.bits (s.regs.get64 Reg64.rax) ^^^
      BitVec.truncate Width.W32.bits (s.regs.get64 Reg64.rax)) = 0 := by simp
  rw [h0]
  exact hn _

/-- `alZero` as a sequence: `rax`, set to `0`, is the only general-purpose
register it writes (any `rs` holding it); `RegEffect` leaves out the
status flags, which it also changes. -/
theorem seq_alZero {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {rs : List Reg64}
    (hr : Reg64.rax ∈ rs) (hS : Spans I pc (sized [alZero]))
    (hQ : ∀ d, RegEffect s d rs → d.regs.get64 .rax = 0 → Q d) : SeqWp I F Q pc (sized [alZero]) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  exact SeqWp.one (wp_alZero hS.head fun st =>
    ⟨rfl, SeqWp.nil (hQ _ (RegEffect.setRegSt hr) (get64_set64_same s.regs .rax 0))⟩)

/-- `alSet n` as a sequence: `rax := n % 256`, the only general-purpose
register it writes. -/
theorem seq_alSet {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {n : Nat}
    (hS : Spans I pc (sized [alSet n]))
    (hQ : ∀ d, RegEffect s d [.rax] → d.regs.get64 .rax = BitVec.ofNat 64 (n % 256) → Q d) :
    SeqWp I F Q pc (sized [alSet n]) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  by_cases hn : n = 0
  · subst hn
    simp only [alSet, ↓reduceIte] at hS ⊢
    exact seq_alZero (by simp) hS fun d he h0 => hQ d he (by rw [h0]; rfl)
  · simp only [alSet, hn, ↓reduceIte] at hS ⊢
    exact SeqWp.one (wp_imm hS.head ⟨rfl, SeqWp.nil (hQ _ (RegEffect.setReg (by simp))
      (get64_set64_same s.regs .rax _))⟩)

theorem noAcc_alSet (n : Nat) : NoAccCode [alSet n] := by
  by_cases hn : n = 0
  · subst hn; simp only [alSet, ↓reduceIte, alZero]; noacc_code
  · simp only [alSet, hn, ↓reduceIte]; noacc_code

/-- `seq_alSet`, every access granted satisfying `Av` (it makes none). -/
theorem seq_alSetA {Av : DataAccess → Prop} {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {n : Nat}
    (hS : Spans I pc (sized [alSet n]))
    (hQ : ∀ d, RegEffect s d [.rax] → d.regs.get64 .rax = BitVec.ofNat 64 (n % 256) → Q d) :
    SeqWpA I F Av Q pc (sized [alSet n]) s :=
  SeqWp.toA_noAcc (noAcc_alSet n) (seq_alSet hS hQ)

end AlZero

/-- **`%al` at a call** (for the ABI relation's `Abi.AlOk`, decision 50):
with `rax = n`, as `alSet n` leaves it at every `call` the emitter makes,
`n` the call's number of SSE arguments (`CallState.al` records it at the
call instruction, and `CallState.al_pushed` gives it at the linked call
target, which for an import can be a PLT entry), the low 8 bits of `rax`
are `n`. -/
theorem al_of_rax {d : MachineData} {n : Nat} (h : d.regs.get64 .rax = BitVec.ofNat 64 (n % 256)) (hn : n < 256) :
    (d.regs.rax.toBitVec.setWidth 8).toNat = n := by
  have h' : d.regs.rax.toBitVec = BitVec.ofNat 64 n := by rw [← Nat.mod_eq_of_lt hn]; exact h
  rw [h', BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hn (by decide)),
    Nat.mod_eq_of_lt hn]

section KrakenCall

variable {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop}

/-- The machine data after `call` pushed `v` from `s`. -/
def pushed (s : MachineData) (v : BitVec 64) : MachineData :=
  { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8),
           dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8) 8 v.toInt }

theorem jumpWp_callRel {J : MachineState → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label}
    {old : List (BitVec 8)}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callRel l))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = some old)
    (hW : ∀ x, (s.regs.get64 .rsp - 8).toNat ≤ x → x < (s.regs.get64 .rsp - 8).toNat + 8 → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rsp - 8).toNat 8)
    (hJ : J ⟨pushed s (pc + .ofNat (dirSize (callRel l))).toBitVec, @Kraken.label! I.exe.labels l⟩) :
    JumpWpA I F Av pc ⟨callRel l, dirSize (callRel l)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWpA, callRel, relTo, i64, Directive.interp, Instr.interp, Operation.interp,
    RelRegOrMem.interp, ConstExpr.interp!]
  refine wpA_exec hp ?_
  refine wpA_mstore (s := { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - Width.W64.bytesv) })
    (w := .W64) hr hW (hav.write rfl (add_le_of_readBytes (by rw [hr]; rfl))) ⟨?_, trivial⟩
  simp only [WpF]
  refine (congrArg J ?_).mp hJ
  simp only [pushed, callRel, relTo, i64]
  congr 1
  generalize pc + Int64.ofNat _ = q
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rfl

theorem jumpWp_callReg {J : MachineState → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {old : List (BitVec 8)}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callReg R))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = some old)
    (hW : ∀ x, (s.regs.get64 .rsp - 8).toNat ≤ x → x < (s.regs.get64 .rsp - 8).toNat + 8 → ¬ I.ReadOnlyAt x)
    (hav : NatAv Av (s.regs.get64 .rsp - 8).toNat 8)
    (hJ : J ⟨pushed s (pc + .ofNat (dirSize (callReg R))).toBitVec, Int64.ofBitVec (s.regs.get64 R)⟩) :
    JumpWpA I F Av pc ⟨callReg R, dirSize (callReg R)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWpA, callReg, i64, Directive.interp, Instr.interp, Operation.interp,
    RelRegOrMem.interp, r64, get_low64]
  refine wpA_exec hp ?_
  refine wpA_mstore (s := { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - Width.W64.bytesv) })
    (w := .W64) hr hW (hav.write rfl (add_le_of_readBytes (by rw [hr]; rfl))) ⟨?_, trivial⟩
  simp only [WpF]
  exact hJ

/-- `call l` whose push reaches an unmapped byte: the refused write of the
return address's span. -/
theorem jumpWp_callRel_none {J : MachineState → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callRel l))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hF : F (.noWrite (accSpan (s.regs.get64 .rsp - 8) 8))) :
    JumpWpA I F Av pc ⟨callRel l, dirSize (callRel l)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWpA, callRel, relTo, i64, Directive.interp, Instr.interp, Operation.interp,
    RelRegOrMem.interp, ConstExpr.interp!, MachineData.store]
  exact wpA_exec hp (wpA_write_none _ _ hr htop hF _)

theorem jumpWp_callReg_none {J : MachineState → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callReg R))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hF : F (.noWrite (accSpan (s.regs.get64 .rsp - 8) 8))) :
    JumpWpA I F Av pc ⟨callReg R, dirSize (callReg R)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWpA, callReg, i64, Directive.interp, Instr.interp, Operation.interp,
    RelRegOrMem.interp, r64, get_low64, MachineData.store]
  exact wpA_exec hp (wpA_write_none _ _ hr htop hF _)

end KrakenCall

/-! ## The argument moves -/

section ArgMoves

variable {I : Image} {F : Fault → Prop} {p : Std.Rco Int64} {next : MachineData → Effects}
  {jmp : Int64 → MachineData → Effects} {Q : MachineState → Prop} {s : MachineData}
  [Kraken.Labels] [SymbolResolver]

/-- `movsx R32, S8`. -/
theorem wp_movsx8r32 {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((((s.regs.get64 S).truncate 8).signExtend 32).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 R)) (.reg (.low S .W8)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  exact ⟨hp, hn⟩

/-- `movsx R32, S16`. -/
theorem wp_movsx16r32 {R S : Reg64} (hp : I.canExec p)
    (hn : WpF I s.dmem F Q (next { s with regs := s.regs.set64 R ((((s.regs.get64 S).truncate 16).signExtend 32).zeroExtend 64) })) :
    WpF I s.dmem F Q (Directive.interp (i64 (w := .W32) (.movsx (w' := .W16) (.reg (r32 R)) (.reg (.low S .W16)))) s p next jmp) := by
  simp only [i64, Directive.interp, Instr.interp, WpF, Operation.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, r32, set_low32, get_low]
  exact ⟨hp, hn⟩

end ArgMoves

section ArgSeq

variable {I : Image} {F : Fault → Prop} {Av : DataAccess → Prop}

theorem low8_sext32 (x : BitVec 64) : Mx.low .b8 (((x.truncate 8).signExtend 32).zeroExtend 64) = Mx.low .b8 x := by
  simp only [Mx.low, Bits.n]; bv_decide

theorem low16_sext32 (x : BitVec 64) : Mx.low .b16 (((x.truncate 16).signExtend 32).zeroExtend 64) = Mx.low .b16 x := by
  simp only [Mx.low, Bits.n]; bv_decide

/-- `argExt a R` keeps the low `a.w` bits of `R`. -/
theorem seq_argExt {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {a : Mx.Arg} {R : Reg64}
    (hS : Spans I pc (sized (argExt a R)))
    (hQ : ∀ d, RegEffect s d [R] → Mx.low a.w (d.regs.get64 R) = Mx.low a.w (s.regs.get64 R) → Q d) :
    SeqWp I F Q pc (sized (argExt a R)) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  obtain ⟨w, sg, v⟩ := a
  cases w <;> cases sg <;> simp only [argExt] at hS ⊢
  · exact seq_zext hS fun d h1 h2 => hQ d h1 (by rw [h2, low_zext])
  · exact SeqWp.one (wp_movsx8r32 hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp))
      (by rw [get64_set64_same]; exact low8_sext32 _)⟩)
  · exact seq_zext hS fun d h1 h2 => hQ d h1 (by rw [h2, low_zext])
  · exact SeqWp.one (wp_movsx16r32 hS.head ⟨rfl, hQ _ (RegEffect.setReg (by simp))
      (by rw [get64_set64_same]; exact low16_sext32 _)⟩)
  · exact SeqWp.nil (hQ _ RegEffect.rfl' rfl)
  · exact SeqWp.nil (hQ _ RegEffect.rfl' rfl)
  · exact SeqWp.nil (hQ _ RegEffect.rfl' rfl)
  · exact SeqWp.nil (hQ _ RegEffect.rfl' rfl)

theorem noAcc_argExt (a : Mx.Arg) (R : Reg64) : NoAccCode (argExt a R) := by
  obtain ⟨w, sg, v⟩ := a
  cases w <;> cases sg <;> simp only [argExt] <;> first | exact noAcc_zext _ _ | trivial | noacc_code

/-- `seq_argExt`, every access granted satisfying `Av` (it makes none). -/
theorem seq_argExtA {Q : MachineData → Prop} {pc : Int64} {s : MachineData} {a : Mx.Arg} {R : Reg64}
    (hS : Spans I pc (sized (argExt a R)))
    (hQ : ∀ d, RegEffect s d [R] → Mx.low a.w (d.regs.get64 R) = Mx.low a.w (s.regs.get64 R) → Q d) :
    SeqWpA I F Av Q pc (sized (argExt a R)) s :=
  SeqWp.toA_noAcc (noAcc_argExt a R) (seq_argExt hS hQ)

/-- The moves of the argument/register pairs `ps`. -/
def argMovesOf (c : FCtx) (ps : List (Mx.Arg × Reg64)) : Code :=
  ps.flatMap (fun (a, r) => c.ldV r a.reg ++ argExt a r)

theorem argMoves_eq (c : FCtx) (args : List Mx.Arg) :
    argMoves c args = argMovesOf c ((intArgs args).zip Backend.X64.argRegs) := rfl

/-- **The argument moves**: each argument register holds, in its low
bits, its argument's value. -/
theorem seq_argMovesOf {Q : MachineData → Prop} {c : FCtx} (val : Mx.VReg → BitVec 64) :
    ∀ (ps : List (Mx.Arg × Reg64)) {pc : Int64} {s : MachineData},
      Spans I pc (sized (argMovesOf c ps)) → (ps.map (·.2)).Nodup → (∀ q ∈ ps, q.2 ≠ .rsp) →
      (∀ q ∈ ps, HomeVal c s q.1.reg (val q.1.reg) ∧ HomeOut c q.1.reg (ps.map (·.2))) →
      (∀ q ∈ ps, HomeAv c Av s q.1.reg) →
      (∀ d, RegEffect s d (ps.map (·.2)) →
        (∀ q ∈ ps, Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (val q.1.reg)) → Q d) →
      SeqWpA I F Av Q pc (sized (argMovesOf c ps)) s
  | [], _, s, _, _, _, _, _, hQ => SeqWpA.nil (hQ s RegEffect.rfl' (fun _ h => absurd h List.not_mem_nil))
  | (a, r) :: ps, pc, s, hS, hnd, hrsp, hv, hav, hQ => by
    simp only [argMovesOf, List.flatMap_cons] at hS ⊢
    rw [List.map_cons, List.nodup_cons] at hnd
    have hr : r ≠ .rsp := hrsp (a, r) (List.mem_cons_self ..)
    refine seq_thenA (P := fun d => RegEffect s d [r] ∧ Mx.low a.w (d.regs.get64 r) = Mx.low a.w (val a.reg)) hS
      (fun {Q'} hS1 hQ' => ?_) (fun d ⟨hd1, hd2⟩ hS2 => ?_)
    · refine seq_thenA (P := fun d => RegEffect s d [r] ∧ d.regs.get64 r = val a.reg) hS1
        (fun {Q''} hS1' hQ'' => seq_ldV'A hS1' hr (hv (a, r) (List.mem_cons_self ..)).1
          (hav (a, r) (List.mem_cons_self ..)) (fun d h1 h2 => hQ'' d ⟨h1, h2⟩)) ?_
      · rintro d ⟨he, hd⟩ hS2
        refine seq_argExtA hS2 fun d' he' hd' => hQ' d' ⟨he.comp he' (by simp) (by simp), by rw [hd', hd]⟩
    · refine seq_argMovesOf val ps hS2 hnd.2 (fun q hq => hrsp q (List.mem_cons_of_mem _ hq)) (fun q hq => ?_)
        (fun q hq => HomeAv.keep hd1 (by simp [Ne.symm hr]) (hav q (List.mem_cons_of_mem _ hq))) ?_
      · obtain ⟨h1, h2⟩ := hv q (List.mem_cons_of_mem _ hq)
        refine ⟨h1.keep hd1 (h2.mono fun x hx => by simp at hx ⊢; exact .inl hx), h2.mono fun x hx => by simp [hx]⟩
      · intro e he hall
        refine hQ e (hd1.comp he (by simp) (fun x hx => by rw [List.map_cons]; exact List.mem_cons_of_mem _ hx))
          fun q hq => ?_
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [he.regs r hnd.1, hd2]
        · exact hall q hq

/-- The SSE moves of the argument/register pairs `ps`. -/
def sseMovesOf (c : FCtx) (ps : List (Mx.Arg × RegMm)) : Code :=
  ps.flatMap fun (a, r) => c.ldV .rax a.reg ++ [toX (.xmm r) .rax]

theorem sseMoves_eq (c : FCtx) (args : List Mx.Arg) :
    sseMoves c args = sseMovesOf c ((sseArgs args).zip xmmRegs) := rfl

theorem HomeVal.keepR {c : FCtx} {s d : MachineData} {v : Mx.VReg} {x : BitVec 64} {rs : List Reg64}
    (hr : RegsKeep s d rs) (hm : d.dmem = s.dmem) (ho : HomeOut c v rs) (h : HomeVal c s v x) : HomeVal c d v x := by
  unfold HomeVal at h ⊢; unfold HomeOut at ho
  split at h
  · rename_i S hS
    simp only [hS] at ho; rw [hr S ho]; exact h
  · rename_i k hk
    simp only [hk] at ho; rw [hr .rsp ho, hm]; exact h

/-- **The SSE argument moves**: each vector register holds, in its low 64
bits, its argument's value; `rax` is the only general-purpose register
written, and of `%xmm0`-`%xmm7` only the moves' registers change. -/
theorem seq_sseMovesOf {Q : MachineData → Prop} {c : FCtx} (val : Mx.VReg → BitVec 64) :
    ∀ (ps : List (Mx.Arg × RegMm)) {pc : Int64} {s : MachineData},
      Spans I pc (sized (sseMovesOf c ps)) → (ps.map (·.2)).Nodup → (∀ q ∈ ps, q.2 ∈ xmmRegs) →
      (∀ q ∈ ps, HomeVal c s q.1.reg (val q.1.reg) ∧ HomeOut c q.1.reg [.rax]) →
      (∀ q ∈ ps, HomeAv c Av s q.1.reg) →
      (∀ d, RegsKeep s d [.rax] → d.dmem = s.dmem → d.df = s.df →
        (∀ r ∈ xmmRegs, r ∉ ps.map (·.2) → d.zmms.get512 r = s.zmms.get512 r) →
        (∀ q ∈ ps, xlo d q.2 = val q.1.reg) → Q d) →
      SeqWpA I F Av Q pc (sized (sseMovesOf c ps)) s
  | [], _, s, _, _, _, _, _, hQ =>
    SeqWpA.nil (hQ s (RegsKeep.refl _ _) rfl rfl (fun _ _ _ => rfl) (fun _ h => absurd h List.not_mem_nil))
  | (x, r) :: ps, pc, s, hS, hnd, hxm, hv, hav, hQ => by
    simp only [sseMovesOf, List.flatMap_cons] at hS ⊢
    rw [List.map_cons, List.nodup_cons] at hnd
    have hrx : r ∈ xmmRegs := hxm (x, r) (List.mem_cons_self ..)
    refine seq_thenA (P := fun d => RegsKeep s d [.rax] ∧ d.dmem = s.dmem ∧ d.df = s.df ∧
        (∀ r' ∈ xmmRegs, r' ≠ r → d.zmms.get512 r' = s.zmms.get512 r') ∧ xlo d r = val x.reg) hS
      (fun {Q'} hS1 hQ' => ?_) (fun d ⟨hd1, hd2, hd3, hd4, hd5⟩ hS2 => ?_)
    · refine seq_thenA (P := fun d => RegEffect s d [.rax] ∧ d.regs.get64 .rax = val x.reg) hS1
        (fun {Q''} hS1' hQ'' => seq_ldV'A hS1' (by decide) (hv (x, r) (List.mem_cons_self ..)).1
          (hav (x, r) (List.mem_cons_self ..)) (fun d h1 h2 => hQ'' d ⟨h1, h2⟩)) ?_
      rintro d ⟨he, hd⟩ hS2
      refine SeqWp.toA_noAcc (code := [toX (.xmm r) .rax]) (NoAccCode.cons (by noacc) trivial)
        (seq_toX hS2 fun _ => SeqWp.nil (hQ' _ ⟨he.regs, he.dmem, he.df, fun r' hr' hne => ?_, ?_⟩))
      · show (d.zmms.setLegacy (AvxReg.xmm r) _).get512 r' = _
        rw [get512_setLegacy_ne _ _ (Ne.symm hne)]; exact he.zmms r' hr'
      · show ((d.zmms.setLegacy (AvxReg.xmm r) ((d.regs.get64 .rax).zeroExtend 128)).get512 r).setWidth 64 = _
        rw [get512_setLegacy_self, setWidth64_replaceLow_zext, hd]
    · refine seq_sseMovesOf val ps hS2 hnd.2 (fun q hq => hxm q (List.mem_cons_of_mem _ hq)) (fun q hq => ?_)
        (fun q hq => HomeAv.of_rsp (hd1 .rsp (by simp)) (hav q (List.mem_cons_of_mem _ hq))) ?_
      · obtain ⟨h1, h2⟩ := hv q (List.mem_cons_of_mem _ hq)
        exact ⟨h1.keepR hd1 hd2 h2, h2⟩
      · intro e he1 he2 he3 he4 he5
        refine hQ e (hd1.trans he1) (he2.trans hd2) (he3.trans hd3) (fun r' hr' hn => ?_) fun q hq => ?_
        · simp only [List.map_cons, List.mem_cons, not_or] at hn
          rw [he4 r' hr' hn.2]; exact hd4 r' hr' hn.1
        · rcases List.mem_cons.mp hq with rfl | hq
          · show (e.zmms.get512 r).setWidth 64 = _
            rw [he4 r hrx hnd.1]; exact hd5
          · exact he5 q hq

end ArgSeq

/-! ## The `call` step in the open process -/

section OpenCall

variable {I : Open.Image} {R : List (Nat × Nat)} {ctl : List Open.Ctl} {h : Open.Heap}

/-- One instruction of the open process, as `OStepsIn.instrA`, whose faults
are guard faults by a stack access of the instruction at its address
(`StackFaultAt`: for `call`, its implicit push). -/
theorem OStepsIn.instrF {P : MachineState → Prop} {k : Nat} {i : _root_.Instr} {s : MachineState} {F : Fault → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hpc : s.pc = I.base.exe.addrOf k)
    (hF : ∀ f, F f → GuardFault I.base s.data.dmem f ∧ StackFaultAt I.base s.pc s.data.regs f)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpA I.base s.data.dmem (SpanAvoid R) F P
        (Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    OStepsIn I R ctl h P s := by
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step I.base.exe s .done = (letI := I.base.exe.labels; letI := I.base.exe.resolver
      Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz s hpc, hi]
  rw [← hstep] at hw
  have hours : Open.OurCode I s.pc := hpc ▸ hk.ours
  have hnr : ¬ Open.InnerRet ctl s.pc := hpc ▸ hk.notRet
  refine ⟨fun l t' ht => ?_, fun l s' ht => ?_, ?_⟩
  · obtain ⟨hl, h'⟩ := open_steps_allA hours hnr hw l t' ht
    refine ⟨hl, ?_⟩
    rcases h' with h' | ⟨f, hf, hn, rfl⟩ | ⟨s', h1, _⟩
    · exact Or.inl h'
    · exact absurd (hF f hf) hn
    · exact Or.inr ⟨s', h1⟩
  · obtain ⟨-, h'⟩ := open_steps_allA (h := h) hours hnr hw l _ ht
    rcases h' with h' | ⟨_, _, _, h'⟩ | ⟨s'', h1, h2⟩
    · cases h'
    · cases h'
    · cases h1; exact h2
  · obtain ⟨o, ho⟩ := Out.exists (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done)
    obtain ⟨accs, ho⟩ := ho.outA
    have hsz : Fetch I.base s.pc := hpc ▸ fetch_at hG hk.at_
    have := WpF.out hw.1 ho.out
    match o, this with
    | .next s', _ => exact ⟨_, _, .exec hours hnr hsz ho⟩
    | .fault f, h' => exact ⟨_, _, .guard hours hnr hsz ho (hF f (h'.2.1 f rfl)).1 (hF f (h'.2.1 f rfl)).2⟩
    | .unimplemented m, h' => exact absurd rfl (h'.2.2 m)

/-- Under its premises (see the statement), an instruction whose `JumpWp`
has no faults takes one step of the open process, with the label of its
data accesses, to a state satisfying `P` (a witness of that step). -/
theorem OSteps.instr_run {P : MachineState → Prop} {k : Nat} {c : Kraken.Sized Directive} {i : _root_.Instr}
    {s : MachineState} (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hc' : I.base.exe.program[k]? = some c)
    (hi' : c.directive = .instr i) (hpc : s.pc = I.base.exe.addrOf k)
    (hw : JumpWp I.base (fun _ => False) (I.base.exe.addrOf k) c P s.data) :
    ∃ l s', Open.Step I (.run s ctl h) l (.run s' ctl h) ∧ Quiet l ∧ P s' := by
  replace hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpF I.base s.data.dmem (fun _ => False) P
        (Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [← hi', hpc, ← addrOf_succ_eq hc']; exact hw
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step I.base.exe s .done = (letI := I.base.exe.labels; letI := I.base.exe.resolver
      Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz s hpc, hi]
  rw [← hstep] at hw
  have hours : Open.OurCode I s.pc := hpc ▸ hk.ours
  have hnr : ¬ Open.InnerRet ctl s.pc := hpc ▸ hk.notRet
  obtain ⟨o, ho⟩ := Out.exists (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done)
  obtain ⟨accs, ho⟩ := ho.outA
  have hsz : Fetch I.base s.pc := hpc ▸ fetch_at hG hk.at_
  have := WpF.out hw ho.out
  match o, this with
  | .next s', hP => exact ⟨_, s', .exec hours hnr hsz ho, memLabel_quiet .., hP.1 s' rfl⟩
  | .fault f, h' => exact (h'.2.1 f rfl).elim
  | .unimplemented m, h' => exact absurd rfl (h'.2.2 m)

variable {σ : Type} {EM : Abi.X64Event → List C.Event → Prop} {S : LTS σ C.Event} {M : Open.OState → σ → Prop}
  {s₀ : σ}

/-- **The call instruction**: placed at `kc`, its effects (`JumpWpA`) land
in `J`, from where every state completes the source step or runs it in
`k` more steps. -/
theorem ev_jumpAt {J : MachineState → Prop} {k kc : Nat} {c : Kraken.Sized Directive} {i : _root_.Instr}
    {t : MachineState} {F : Fault → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl kc i) (hc : I.base.exe.program[kc]? = some c)
    (hi : c.directive = .instr i) (hpc : t.pc = I.base.exe.addrOf kc)
    (hF : ∀ f, F f → GuardFault I.base t.data.dmem f ∧ StackFaultAt I.base t.pc t.data.regs f)
    (hw : JumpWpA I.base F (SpanAvoid R) (I.base.exe.addrOf kc) c J t.data)
    (hq : ∀ {l}, QuietIn R l → LblBy EM l [])
    (hJ : ∀ t', J t' → (∃ s', Plus S s₀ [] s' ∧ M (.run t' ctl h) s') ∨ Ev EM (Open.lts I) S M s₀ k (.run t' ctl h)) :
    Ev EM (Open.lts I) S M s₀ (k + 1) (.run t ctl h) := by
  have hs : OStepsIn I R ctl h J t := by
    refine OStepsIn.instrF hG hk hpc hF ?_
    rw [← hi, hpc, ← addrOf_succ_eq hc]
    exact hw
  refine ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ?_, fun l t' hst => ?_⟩
  · obtain ⟨l, t', ht'⟩ := hs.2.2; exact ⟨l, t', ht'⟩
  · obtain ⟨hl, ht'⟩ := hs.1 l t' hst
    rcases ht' with rfl | ⟨s', rfl⟩
    · exact .inr ⟨hq hl, .inl trivial⟩
    · rcases hJ s' (hs.2.1 l s' hst) with ⟨s'', hp, hm⟩ | he
      · exact .inl ⟨[], s'', hq hl, hp, hm⟩
      · exact .inr ⟨hq hl, .inr he⟩

/-- `ev_jumpAt` without a bound: from `J`, every state completes the
source step or runs it (`EvI`). -/
theorem evI_jumpAt {J : MachineState → Prop} {kc : Nat} {c : Kraken.Sized Directive} {i : _root_.Instr}
    {t : MachineState} {F : Fault → Prop}
    (hG : ExeGood I.base) (hk : OInstrAt I ctl kc i) (hc : I.base.exe.program[kc]? = some c)
    (hi : c.directive = .instr i) (hpc : t.pc = I.base.exe.addrOf kc)
    (hF : ∀ f, F f → GuardFault I.base t.data.dmem f ∧ StackFaultAt I.base t.pc t.data.regs f)
    (hw : JumpWpA I.base F (SpanAvoid R) (I.base.exe.addrOf kc) c J t.data)
    (hq : ∀ {l}, QuietIn R l → LblBy EM l [])
    (hJ : ∀ t', J t' → (∃ s', Plus S s₀ [] s' ∧ M (.run t' ctl h) s') ∨ EvI EM (Open.lts I) S M s₀ (.run t' ctl h)) :
    EvI EM (Open.lts I) S M s₀ (.run t ctl h) := by
  have hs : OStepsIn I R ctl h J t := by
    refine OStepsIn.instrF hG hk hpc hF ?_
    rw [← hi, hpc, ← addrOf_succ_eq hc]
    exact hw
  refine EvI.mk (fun hf => by simp [Open.lts] at hf) (fun _ => .inl ?_) fun l t' hst => ?_
  · obtain ⟨l, t', ht'⟩ := hs.2.2; exact ⟨l, t', ht'⟩
  · obtain ⟨hl, ht'⟩ := hs.1 l t' hst
    rcases ht' with rfl | ⟨s', rfl⟩
    · exact .inr ⟨hq hl, .inl trivial⟩
    · rcases hJ s' (hs.2.1 l s' hst) with ⟨s'', hp, hm⟩ | he
      · exact .inl ⟨[], s'', hq hl, hp, hm⟩
      · exact .inr ⟨hq hl, .inr he⟩

/-- **A run whose arrival completes the source step**: from a state that
reaches `Q` (`OReachIn`), where every `Q` state matches a silent source
run from `s₀`, the source step completes now or is run (`EvI`). -/
theorem evI_of_oreach_fin (hq : ∀ {l}, QuietIn R l → LblBy EM l []) {Q : MachineState → Prop}
    (hQ : ∀ t, Q t → ∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') :
    ∀ {n : Nat} {t : MachineState}, OReachIn I R ctl h Q n t →
      (∃ s', Plus S s₀ [] s' ∧ M (.run t ctl h) s') ∨ EvI EM (Open.lts I) S M s₀ (.run t ctl h)
  | _, _, .done hq' => .inl (hQ _ hq')
  | _, t, .step h₁ h₂ h₃ => by
    refine .inr (EvI.mk (fun hf => by simp [Open.lts] at hf) (fun _ => .inl ?_) fun l t' hs => ?_)
    · obtain ⟨l, t', ht'⟩ := h₃; exact ⟨l, t', ht'⟩
    · obtain ⟨hl, ht'⟩ := h₁ l t' hs
      rcases ht' with rfl | ⟨s', rfl⟩
      · exact .inr ⟨hq hl, .inl trivial⟩
      · rcases evI_of_oreach_fin hq hQ (h₂ l s' hs) with ⟨s'', hp, hm⟩ | he
        · exact .inl ⟨[], s'', hq hl, hp, hm⟩
        · exact .inr ⟨hq hl, .inr he⟩

end OpenCall

/-! ## The callee's registers -/

/-- The registers of a new activation: the parameters `ps` (number `j`
of width `w` holding `vf j w`), `ρ` elsewhere. -/
def paramRegs : List (Bits × Mx.VReg) → (Nat → Bits → BitVec 64) → Mx.Regs → Mx.Regs
  | [], _, ρ => ρ
  | (w, r) :: ps, vf, ρ => (paramRegs ps (fun j => vf (j + 1)) ρ).set r (vf 0 w)

theorem paramRegs_param : ∀ (ps : List (Bits × Mx.VReg)) (vf : Nat → Bits → BitVec 64) (ρ : Mx.Regs)
    (j : Nat) (w : Bits) (r : Mx.VReg), (ps.map (·.2)).Nodup → ps[j]? = some (w, r) → paramRegs ps vf ρ r = vf j w
  | [], _, _, _, _, _, _, h => by simp at h
  | (w', r') :: ps, vf, ρ, 0, w, r, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [paramRegs, Mx.Regs.set]
  | (w', r') :: ps, vf, ρ, j + 1, w, r, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : r ≠ r' := by
      intro e; subst e
      exact hnd.1 (List.mem_map.mpr ⟨(w, r), List.mem_of_getElem? h, rfl⟩)
    simp only [paramRegs, Mx.Regs.set, hne, ↓reduceIte]
    exact paramRegs_param ps _ ρ j w r hnd.2 h

theorem paramRegs_other : ∀ (ps : List (Bits × Mx.VReg)) (vf : Nat → Bits → BitVec 64) (ρ : Mx.Regs)
    (v : Mx.VReg), (∀ p ∈ ps, p.2 ≠ v) → paramRegs ps vf ρ v = ρ v
  | [], _, _, _, _ => rfl
  | (w', r') :: ps, vf, ρ, v, h => by
    have hne : v ≠ r' := fun e => h (w', r') (List.mem_cons_self ..) e.symm
    simp only [paramRegs, Mx.Regs.set, hne, ↓reduceIte]
    exact paramRegs_other ps _ ρ v fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- `ArgsIn` of a call's arguments (`Mx.abiArgs`), index by index: each
parameter's low bits are its argument's. -/
theorem argsIn_abi : ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool) (args : List Mx.Arg) (ρ' ρ : Mx.Regs),
    Mx.argsFit ps fl (Mx.abiArgs ρ' args) = true →
    (∀ (j : Nat) (w : Bits) (r : Mx.VReg) (y : Mx.Arg), ps[j]? = some (w, r) → args[j]? = some y →
      Mx.low w (ρ r) = Mx.low w (ρ' y.reg)) → Mx.ArgsIn ps (Mx.abiArgs ρ' args) ρ
  | [], [], [], _, _, _, _ => trivial
  | (w, r) :: ps, b :: fl, y :: args, ρ', ρ, hf, h => by
    have ih := fun hf' => argsIn_abi ps fl args ρ' ρ hf' fun j w r y h1 h2 => h (j + 1) w r y h1 h2
    have h0 := h 0 w r y rfl rfl
    obtain ⟨yw, ys, yr, yf⟩ := y
    simp only [Mx.abiArgs, List.map_cons] at hf
    cases b <;> cases yf <;>
      simp only [Mx.abiOf, Mx.argsFit, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
        reduceCtorEq] at hf
    · have := bits_n_inj hf.1; subst this
      exact ⟨rfl, h0, ih hf.2⟩
    · have := bits_n_inj hf.1; subst this
      exact ⟨rfl, h0, ih hf.2⟩
  | [], [], _ :: _, _, _, hf, _ => by simp [Mx.abiArgs, Mx.argsFit] at hf
  | [], _ :: _, args, _, _, hf, _ => by cases args <;> simp [Mx.abiArgs, Mx.argsFit] at hf
  | _ :: _, [], args, _, _, hf, _ => by cases args <;> simp [Mx.abiArgs, Mx.argsFit] at hf
  | _ :: _, _ :: _, [], _, _, hf, _ => by simp [Mx.abiArgs, Mx.argsFit] at hf

/-- Fitting arguments have the parameters' classes. -/
theorem argsFit_cls : ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool) (args : List Mx.Arg) (ρ : Mx.Regs),
    Mx.argsFit ps fl (Mx.abiArgs ρ args) = true → fl = args.map (·.flt)
  | [], [], [], _, _ => rfl
  | (w, r) :: ps, b :: fl, y :: args, ρ, hf => by
    have key : b = y.flt ∧ Mx.argsFit ps fl (Mx.abiArgs ρ args) = true := by
      obtain ⟨yw, ys, yr, yf⟩ := y
      simp only [Mx.abiArgs, List.map_cons] at hf
      cases b <;> cases yf <;> simp_all [Mx.abiOf, Mx.argsFit, Mx.abiArgs]
    rw [argsFit_cls ps fl args ρ key.2, key.1]; rfl
  | [], [], _ :: _, _, hf => by simp [Mx.abiArgs, Mx.argsFit] at hf
  | [], _ :: _, args, _, hf => by cases args <;> simp [Mx.abiArgs, Mx.argsFit] at hf
  | _ :: _, [], args, _, hf => by cases args <;> simp [Mx.abiArgs, Mx.argsFit] at hf
  | _ :: _, _ :: _, [], _, hf => by simp [Mx.abiArgs, Mx.argsFit] at hf

/-- Fitting arguments have the parameters' widths. -/
theorem argsFit_width : ∀ (ps : List (Bits × Mx.VReg)) (fl : List Bool) (args : List Mx.Arg) (ρ : Mx.Regs),
    Mx.argsFit ps fl (Mx.abiArgs ρ args) = true →
    ps.length = args.length ∧
      ∀ (j : Nat) (p : Bits × Mx.VReg) (x : Mx.Arg), ps[j]? = some p → args[j]? = some x → x.w = p.1
  | [], [], [], _, _ => ⟨rfl, fun j p x h => by simp at h⟩
  | (w, r) :: ps, b :: fl, x :: args, ρ, hf => by
    have key : x.w.n = w.n ∧ Mx.argsFit ps fl (Mx.abiArgs ρ args) = true := by
      obtain ⟨xw, xs, xr, xf⟩ := x
      simp only [Mx.abiArgs, List.map_cons] at hf
      cases b <;> cases xf <;> simp_all [Mx.abiOf, Mx.argsFit, Mx.abiArgs]
    obtain ⟨ih1, ih2⟩ := argsFit_width ps fl args ρ key.2
    refine ⟨by simp [ih1], fun j p y h1 h2 => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2
      exact bits_n_inj key.1
    | succ j => exact ih2 j p y (by simpa using h1) (by simpa using h2)
  | [], [], _ :: _, _, hf => by simp [Mx.abiArgs, Mx.argsFit] at hf
  | [], _ :: _, args, _, hf => by cases args <;> simp [Mx.abiArgs, Mx.argsFit] at hf
  | _ :: _, [], args, _, hf => by cases args <;> simp [Mx.abiArgs, Mx.argsFit] at hf
  | _ :: _, _ :: _, [], _, hf => by simp [Mx.abiArgs, Mx.argsFit] at hf

/-! ## What the call obligations assume -/


/-- The call `i` is instruction `k` of a block of a function of unit `u`. -/
def CallIn (E : ECtx) (u : Nat) (i : Mx.Instr) : Prop :=
  ∃ (un : Mx.Unit) (fn : Mx.Func) (l : IR.Label) (b : Mx.Block) (k : Nat), E.P[u]? = some un ∧ fn ∈ un.funcs ∧ fn.block l = some b ∧ b.body[k]? = some i

/-- **The units' foreign calls leave our code** (hypotheses on the link): a
direct call of a function no unit defines, with outside linkage, goes to
the address of its name, outside our code
and no return address of the environment's (`Open.ForeignRet`); so does
an indirect call to the address of a function symbol with outside linkage
that no unit defines, when the call fits the function's declarations
(`Mx.declFits`; otherwise `Mx.Step.callIndWrong`). There the open process
calls out (`Open.Step.callOut`), and the ABI relation reads the call's
target through the link's addresses (`addr`: `Abi.Ctx.addr`).

The indirect call's widths are its pointer type's (and, through a
variadic type, its trailing arguments', C17 6.5.2.2p7); when they fail
the fixed-prefix or result check against the declaration, which
compares both widths and classes (`Mx.declFits`; a `double` result
expected of a `long` prototype fails it at the same width), the
call is undefined in C (6.5.2.2p9). `C.ExtDefOK` checks
every declaration against the environment's definition type `t`, with or
without a contract (C17 6.2.7p2), and `ExtTypeOK` the call's type
against `t` (6.5.2.2p9); the slice's calls of an external function are
prototyped or pass no argument through a declaration with no parameter
list (`Slice.unprotoDeclOk`, lowered as variadic, `Lower.declVariadic`), and
compatible prototyped types lower to one signature
(`Proof.Common.sigOf?_compat`; at the IR, `Mx.declFits` asks the call's
widths to be the declaration's, or, for a variadic one, to start with
them, with its result width), so the call has no `C.CallStep` and
`Step.callUB` applies. The intermediate languages check it as
`Lc.ExtSigOK` and `Mx.declFits` (lane E6). -/
structure ExtIntercepted (E : ECtx) : Prop where
  direct : ∀ u f args ret, CallIn E u (.call f args ret) → f.internal = false → Mx.findDirect E.P u f = none →
    ∃ pc, E.I.base.addr f.name = some pc ∧ ¬ Open.OurCode E.I pc ∧
      ∀ ra, Open.ForeignRet E.I ra → pc.toBitVec ≠ ra
  indirect : ∀ u g args ret (x : BitVec 64) sym, CallIn E u (.callInd g args ret) →
    Mx.symAt E.P E.FL x.toNat = some sym → Mx.findDef E.P sym = none → sym.unit = none →
    Mx.declFits E.P sym.name args ret = true →
    E.I.base.addr sym.name = some (Int64.ofBitVec x) ∧ ¬ Open.OurCode E.I (Int64.ofBitVec x) ∧
      ∀ ra, Open.ForeignRet E.I ra → x ≠ ra
  /-- The ABI relation's addresses are the image's. -/
  addr : ∀ l pc, E.I.base.addr l = some pc → E.abiAddr l = some pc.toBitVec.toNat

/-- **What the call obligations assume of the link and of `Mx.Ok`** (owed
by `placed_ctxOf`). -/
structure CallPlaced (E : ECtx) : Prop where
  /-- A direct call's callee of the units is a function of its unit, and
  the call's label resolves to its entry. -/
  direct : ∀ u f u' fn, Mx.findDirect E.P u f = some (u', fn) →
    ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧
      E.I.base.exe.labels.label? (callLabel (E.opts u) (E.fns u) f) = some (E.addr (E.pl.entry u' (un.funcs.idxOf fn)))
  /-- An indirect call's callee of the units is a function of its unit,
  and the address is its entry's. -/
  indirect : ∀ (x : BitVec 64) sym u' fn, Mx.symAt E.P E.FL x.toNat = some sym →
    Mx.findDef E.P sym = some (u', fn) →
    ∃ un, E.P[u']? = some un ∧ fn ∈ un.funcs ∧ Int64.ofBitVec x = E.addr (E.pl.entry u' (un.funcs.idxOf fn))
  /-- No direct call of a function with internal linkage that no unit
  defines (the link would not resolve its label). -/
  noUndefInternal : ∀ u f args ret, CallIn E u (.call f args ret) → Mx.findDirect E.P u f = none → f.internal = false
  /-- The layout's frames are emission's (`Emit.layout`). -/
  frame : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
    E.FL.frame (Cfg.symOfRef u fn.name) = some (frameOf fn (E.al fn))
  /-- Every function has its entry block, and distinct parameters
  (`Mx.Ok`). -/
  entry : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs → ∃ b, fn.block fn.entry = some b
  paramsNodup : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs → (fn.params.map (·.2)).Nodup
  /-- The layout's stack is the image's. -/
  stackLo : E.FL.stackLo = E.I.base.stackLo
  top : E.FL.top = E.I.base.top
  /-- No byte of the guard is read-only (a refused push into it is a
  guard fault). -/
  guardRW : ∀ x, E.I.base.guardLo ≤ x → x < E.I.base.stackLo → ¬ E.I.base.ReadOnlyAt x
  /-- The prologue's facts (`entry_reach`), for a variadic callee's
  entry, which the call runs to the body. -/
  termInv : TermInv E
  paramsFit : ParamsFit E
  /-- A variadic function's offsets are those past its named parameters
  (`Emit.vaFixedOk`, `unitChecks_vaFixed`). -/
  vaFixed : ∀ (u : Nat) (un : Mx.Unit) (fn : Mx.Func), E.P[u]? = some un → fn ∈ un.funcs →
    ∀ v, fn.va = some v → v = IR.fvaFix 0 C.vaGpEnd 0 fn.sig.params

/-! ## The push -/

theorem rsp_sub8 {r : BitVec 64} {A : Nat} (h : r.toNat = A + 8) : r - 8 = BitVec.ofNat 64 A := by
  apply BitVec.eq_of_toNat_eq
  have : r.toNat < 2 ^ 64 := BitVec.isLt _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, h, show (8 : BitVec 64).toNat = 8 from rfl]; omega

theorem pushed_rsp (d : MachineData) (v : BitVec 64) {A : Nat} (h : (d.regs.get64 .rsp).toNat = A + 8) :
    ((pushed d v).regs.get64 .rsp).toNat = A := by
  have : (d.regs.get64 .rsp).toNat < 2 ^ 64 := BitVec.isLt _
  simp only [pushed, get64_set64_same, rsp_sub8 h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 64 = 2 ^ Width.W64.bits := rfl; omega)

theorem pushed_reg (d : MachineData) (v : BitVec 64) {R : Reg64} (hR : R ≠ .rsp) :
    (pushed d v).regs.get64 R = d.regs.get64 R := get64_set64_other _ hR _

theorem pushed_dmem (d : MachineData) (v : BitVec 64) {A : Nat} (h : (d.regs.get64 .rsp).toNat = A + 8) :
    (pushed d v).dmem = Mem.storeInt d.dmem (BitVec.ofNat 64 A) 8 v.toInt := by
  simp only [pushed, rsp_sub8 h]

theorem pushed_load (d : MachineData) (v : BitVec 64) {A : Nat} (h : (d.regs.get64 .rsp).toNat = A + 8) :
    load64 (pushed d v).dmem A = some v := by
  have : (d.regs.get64 .rsp).toNat < 2 ^ 64 := BitVec.isLt _
  rw [pushed_dmem d v h]; exact load64_storeInt_same _ _ (by omega)

theorem pushed_out (d : MachineData) (v : BitVec 64) {A : Nat} (h : (d.regs.get64 .rsp).toNat = A + 8) {x : Nat}
    (hx : x < A ∨ A + 8 ≤ x) : byte (pushed d v).dmem x = byte d.dmem x := by
  have : (d.regs.get64 .rsp).toNat < 2 ^ 64 := BitVec.isLt _
  rw [pushed_dmem d v h]; exact byte_storeInt8_out _ _ (by omega) hx

theorem pushed_isSome (d : MachineData) (v : BitVec 64) {A : Nat} (h : (d.regs.get64 .rsp).toNat = A + 8) {x : Nat}
    (hx : (byte d.dmem x).isSome) : (byte (pushed d v).dmem x).isSome := by
  have : (d.regs.get64 .rsp).toNat < 2 ^ 64 := BitVec.isLt _
  rw [pushed_dmem d v h]; exact byte_storeInt8_isSome _ _ (by omega) hx

theorem pushed_df (d : MachineData) (v : BitVec 64) : (pushed d v).df = d.df := rfl

/-! ## The callee's entry -/

/-- The value of the argument at zero-based index `j` (the `j + 1`-th),
of width `w`, for the callee: its
argument register's (`argSrcs` of the arguments' classes, read by
`srcVal`), zero-extended (as the prologue stores it); for an INTEGER one
past the sixth, the source's own, zero-extended (as the prologue loads
it from its stack slot). -/
def argVal (d : MachineData) (a : Mx.Act) (args : List Mx.Arg) (j : Nat) (w : Bits) : BitVec 64 :=
  match (argSrcs (args.map (·.flt)))[j]? with
  | some (some q) => Val.zext w (srcVal d q)
  | _ => Val.zext w (((args[j]?).map fun x => a.regs x.reg).getD 0)

/-- A home outside registers `rs` that are neither `rsp` nor
allocatable. -/
theorem homeOut_nonAlloc {E : ECtx} (hV : AlValid E) {a : Mx.Act} (hok : FrameOK E a) {v : Mx.VReg}
    (hv : v ∈ a.fn.vregs) {rs : List Reg64} (hrs : ∀ r ∈ rs, r ≠ .rsp ∧ r ∉ allocatable) :
    HomeOut (fctx E a) v rs := by
  unfold HomeOut
  split
  · rename_i S hS; exact fun hm => (hrs S hm).2 ((hV.of hok).regs v hv S hS)
  · exact fun hm => (hrs _ hm).1 rfl

theorem mem_zip_of_getElem? {α β : Type _} {xs : List α} {ys : List β} {j : Nat} {x : α} {y : β}
    (hx : xs[j]? = some x) (hy : ys[j]? = some y) : (x, y) ∈ xs.zip ys := by
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hx, hy⟩)

theorem argRegs_ne_rsp {j : Nat} {R : Reg64} (h : Backend.X64.argRegs[j]? = some R) : R ≠ .rsp := by
  have := List.mem_of_getElem? h
  simp [Backend.X64.argRegs] at this; rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem argRegs_ne_rsp' {R : Reg64} (h : R ∈ Backend.X64.argRegs) : R ≠ .rsp := by
  simp [Backend.X64.argRegs] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem argRegs_not_allocatable {R : Reg64} (h : R ∈ allocatable) : R ∉ Backend.X64.argRegs := by
  simp [allocatable] at h; simp [Backend.X64.argRegs]; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Each argument's register holds its value's low bits: an INTEGER
argument's (`CallState.low`), an SSE one's (`CallState.xlow`). -/
theorem argSrc_low {d : MachineData} {ρ : Mx.Regs} {args : List Mx.Arg}
    (hlow : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs, Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (ρ q.1.reg))
    (hxlow : ∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = ρ q.1.reg)
    {j : Nat} {y : Mx.Arg} {q : ArgSrc} (hy : args[j]? = some y)
    (hq : (argSrcs (args.map (·.flt)))[j]? = some (some q)) :
    Mx.low y.w (srcVal d q) = Mx.low y.w (ρ y.reg) := by
  rw [argSrcs_getElem?, List.getElem?_map, hy] at hq
  cases hf : y.flt
  · simp only [Option.map_some, Option.some.injEq, hf, Bool.false_eq_true, ↓reduceIte] at hq
    obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hq
    exact hlow (y, R) (mem_zip_of_getElem? (intArgs_getElem? hy hf) hR)
  · simp only [Option.map_some, Option.some.injEq, hf, ↓reduceIte] at hq
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hq
    show Mx.low y.w (xlo d r) = _
    rw [hxlow (y, r) (mem_zip_of_getElem? (sseArgs_getElem? hy hf) hr)]

theorem savedView_of (r : Reg64s) : ∀ R ∈ allocatable, savedView (Saved.of r) R = r.get64 R := by
  intro R hR
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The callee's entry**: after the push of `RA` (the continuation's
address) at a call of an internal function, at its entry `T`, with the
caller suspended at any overflow size `n` its outgoing area holds
(`Mx.Act.vaOut`): the parameters bound (`ArgsIn`), `HeapOK`, memory as
before the call outside the bytes the callee and the caller as before
the call reserve, and `EntryCore`. -/
theorem entry_core {E : ECtx} (hC : CallPlaced E) (hN : SlotsNodup E) (hV : AlValid E) {d : MachineData}
    {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {k : Nat} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {t : Mx.Term}
    {u : Nat} {un : Mx.Unit} {fn : Mx.Func} {fr : Bridge.FrameLayout} {b' : Mx.Block} {args : List Mx.Arg}
    {RA : BitVec 64} {T : Int64}
    (hshape : MemShape E.I d.dmem) (hdf : d.df = false) (hhp : HeapOK E a stk h)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) d.dmem m)
    (hsp : (d.regs.get64 .rsp).toNat = a.sp) (hhomes : ActHomes E a d.regs.get64 d.dmem)
    (hrest : Rest E d.dmem a (callerView E a d.regs.get64 d.dmem) stk ctl)
    (hcs : CallSite a l k ret is t) (hRA : RA = contAddr E a l k)
    (hu : E.P[u]? = some un) (hfn : fn ∈ un.funcs) (hfr : E.FL.frame (Cfg.symOfRef u fn.name) = some fr)
    (hfit : E.FL.stackLo + fr.size ≤ Bridge.Flat.frameBase a.sp) (hb' : fn.block fn.entry = some b')
    (hargs : Mx.argsFit fn.params fn.pflt (Mx.abiArgs a.regs args) = true)
    (hlow : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
      Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg))
    (hxlow : ∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = a.regs q.1.reg)
    (hstk : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
      StackParam (pushed d RA).dmem (a.sp + 8 * j) x.w (Val.zext x.w (a.regs x.reg)))
    (hstkT : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x → a.sp + 8 * j + 8 ≤ E.I.base.top)
    (hT : T = E.addr (E.pl.entry u (un.funcs.idxOf fn))) {n : Nat} (hn : n ≤ outAreaOf a.fn) :
    ∃ ρ, Mx.ArgsIn fn.params (Mx.abiArgs a.regs args) ρ ∧
      HeapOK E (Mx.enter u fn fr (Bridge.Flat.frameBase a.sp) 0 ρ a.heap)
        (.internal { a with vaOut := n } ret is t :: stk) h ∧
      MemAgree E h (Mx.accReserved E.FL (Mx.enter u fn fr (Bridge.Flat.frameBase a.sp) 0 ρ a.heap)
        (.internal a ret is t :: stk)) (pushed d RA).dmem m ∧
      EntryCore E ⟨pushed d RA, T⟩ (Mx.enter u fn fr (Bridge.Flat.frameBase a.sp) 0 ρ a.heap) fn.entry 0
        (.internal { a with vaOut := n } ret is t :: stk) ctl := by
  have hok := hrest.frameOK
  have hin := hok.frameIn
  have hB : Bridge.Flat.frameBase a.sp = a.sp := sp_aligned hok
  have hfr' : fr = frameOf fn (E.al fn) := Option.some.inj ((hfr.symm.trans (hC.frame u un fn hu hfn)))
  have hsz : fr.size = (Frame.ofFunc fn (E.al fn)).size := by rw [hfr']; rfl
  have h16 := size_ge16 fn (E.al fn)
  have hlo := hC.stackLo
  have hsp8 : (d.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by rw [hB] at hfit; omega
  have htop : a.sp ≤ E.I.base.top := by have := hin.2.2.1; rw [hok.sp]; omega
  have hnd := hC.paramsNodup u un fn hu hfn
  have hpf : fn.pflt = args.map (·.flt) := argsFit_cls _ _ _ _ hargs
  generalize hM' : (pushed d RA).dmem = M'
  let sp' := a.sp - fr.size
  let ρ := paramRegs fn.params (argVal d a args) (homeRegs fn (E.al fn) (pushed d RA).regs.get64 M' sp')
  -- the callee
  generalize ha' : Mx.enter u fn fr (Bridge.Flat.frameBase a.sp) 0 ρ a.heap = a'
  have ha'b : a'.base = a.sp := by rw [← ha']; exact hB
  have ha'sp : a'.sp = sp' := by rw [← ha']; show Bridge.Flat.frameBase a.sp - fr.size = a.sp - fr.size; rw [hB]
  have ha'fn : a'.fn = fn := by rw [← ha']; rfl
  have hok' : FrameOK E a' := by
    refine ⟨⟨un, by rw [← ha']; exact hu, by rw [ha'fn]; exact hfn⟩, by rw [← ha', ha'fn.symm.trans (by rw [← ha'])]; exact hfr', ?_, ?_⟩
    · exact ⟨by rw [ha'b]; rw [← hB]; exact Nat.mul_mod_left _ _, by rw [← ha']; exact Nat.zero_le _,
        by rw [← ha']; exact ⟨rfl, rfl⟩⟩
    · refine ⟨?_, ?_, ?_, hin.2.2.2⟩
      · rw [ha'sp]; rw [hB] at hfit; omega
      · rw [ha'b]; rw [← ha']; simp only [Mx.enter]; rw [hB] at hfit; omega
      · rw [ha'b]; exact htop
  -- the callee's spill slots are mapped
  have hslot : ∀ v ∈ fn.vregs, ∀ k, (E.al fn).loc v = .spill k →
      load64 M' (sp' + (Frame.ofFunc fn (E.al fn)).spillOff k) =
        some (homeRegs fn (E.al fn) (pushed d RA).regs.get64 M' sp' v) := by
    intro v hv k hk
    have hlt : k < (Frame.ofFunc fn (E.al fn)).spills := spill_lt (a := E.al fn) hv hk
    have hin8 := spill_in (a := E.al fn) hlt
    have hmap : ∀ i < 8, (byte M' (sp' + (Frame.ofFunc fn (E.al fn)).spillOff k + i)).isSome := by
      intro i hi
      rw [← hM']
      refine pushed_isSome d RA hsp8 (hshape.2.1 _ ?_ ?_)
      · simp only [sp']; rw [hB] at hfit; omega
      · simp only [sp', Frame.spillOff, Frame.rspOff]; rw [hB] at hfit; omega
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (readBytes_isSome (m := byte M') hmap)
    have : homeRegs fn (E.al fn) (pushed d RA).regs.get64 M' sp' v =
        (load64 M' (sp' + (Frame.ofFunc fn (E.al fn)).spillOff k)).getD 0 := by simp only [homeRegs, hk]
    rw [this, load64_cat8, hbs]; rfl
  refine ⟨ρ, argsIn_abi fn.params fn.pflt args a.regs ρ hargs fun j w r y h1 h2 => ?_, ?_⟩
  · have hw : y.w = w := (argsFit_width _ _ _ _ hargs).2 j (w, r) y h1 h2
    subst hw
    show Mx.low y.w (ρ r) = _
    simp only [ρ]
    rw [paramRegs_param _ _ _ j y.w r hnd h1]
    unfold argVal
    split
    · next q hq => rw [low_zext]; exact argSrc_low hlow hxlow h2 hq
    · rw [h2]; simp only [Option.map_some, Option.getD_some]; rw [low_zext]
  have hab := sp_le_ra hok
  have hHO : HeapOK E a' (.internal { a with vaOut := n } ret is t :: stk) h :=
    hhp.push (c := a') (n := n) (ret := ret) (is := is) (t := t) (by rw [← ha']; rfl) (by rw [ha'b]; omega)
      (by rw [ha'sp]; simp only [sp']; rw [hB] at hfit; omega) (by rw [← ha']; rfl)
  subst ha'
  refine ⟨hHO, ?_, ?_⟩
  · refine hMA.mono fun x hx => ?_
    rw [← hM']
    show byte (pushed d RA).dmem x = m x
    rcases accReserved_false hx with hx | ⟨hxh, hxw⟩
    · simp only [Mx.stkReserved, Bool.or_eq_false_iff] at hx
      by_cases hxr : a.sp - 8 ≤ x ∧ x < a.sp
      · have := ra_reserved hN hok' (x := x) (by rw [ha'b]; omega) (by rw [ha'b]; omega)
        rw [this] at hx; simp at hx
      · rw [pushed_out d RA hsp8 (by omega)]
        exact hMA x (by simp [Mx.accReserved, hx.2.1, hx.2.2])
    · have hxw' : Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) x = true := hxw
      have hxh' : Bridge.Flat.inHeap a.heap x = true := hxh
      have hxa := Rest.win_above hrest hxw'
      rw [pushed_out d RA hsp8 (by omega)]
      exact hMA x (by simp [Mx.accReserved, hxh', hxw'])
  -- each stack parameter's argument, its source and its stack slot
  have hlook : ∀ j (p : Bits × Mx.VReg), (stackParams fn.params fn.pflt)[j]? = some p →
      ∃ (i : Nat) (x : Mx.Arg), fn.params[i]? = some p ∧ args[i]? = some x ∧ x.w = p.1 ∧
        (argSrcs (args.map (·.flt)))[i]? = some none ∧
        (intArgs args)[Backend.X64.argRegs.length + j]? = some x := by
    rintro j ⟨w, v⟩ hp
    obtain ⟨i, hpi, hbi, hci⟩ := stackParams_getElem?.mp hp
    replace hpi : fn.params[i]? = some (w, v) := hpi
    replace hbi : fn.pflt[i]? = some false := hbi
    replace hci : (fn.pflt.take i).count false = Backend.X64.argRegs.length + j := hci
    have hfw := argsFit_width _ _ _ _ hargs
    have hil : i < args.length := by rw [← hfw.1]; exact (List.getElem?_eq_some_iff.mp hpi).1
    obtain ⟨x, hx⟩ : ∃ x, args[i]? = some x := ⟨_, List.getElem?_eq_getElem hil⟩
    have hxw : x.w = w := hfw.2 _ (w, v) x hpi hx
    rw [hpf] at hbi hci
    have hxf : x.flt = false := by
      simp only [List.getElem?_map, hx, Option.map_some, Option.some.injEq] at hbi; exact hbi
    have hia := intArgs_getElem? hx hxf
    rw [hci] at hia
    exact ⟨i, x, hpi, hx, hxw, argSrcs_of_stack hbi hci, hia⟩
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show T = E.addr (E.pl.entry u (fidx E _))
    rw [hT]; simp [fidx, Mx.enter, hu]
  · show ((pushed d RA).regs.get64 .rsp).toNat + 8 = _
    rw [pushed_rsp d RA hsp8, ha'b]; omega
  · rintro ⟨⟨w, v⟩, src⟩ hq
    obtain ⟨j, hpj, hsj⟩ := mem_paramSrcs.mp hq
    show ρ v = Val.zext w (srcVal (pushed d RA) src)
    simp only [ρ]
    rw [paramRegs_param _ _ _ j w v hnd hpj]
    have hsj' : (argSrcs (args.map (·.flt)))[j]? = some (some src) := by rw [← hpf]; exact hsj
    have hsrc : srcVal (pushed d RA) src = srcVal d src := by
      cases src with
      | gpr R => exact pushed_reg _ _ (argRegs_ne_rsp' (argSrcs_gpr hsj'))
      | xmm r => rfl
    simp only [argVal, hsj', hsrc]
  · rintro j ⟨w, v⟩ hp
    obtain ⟨i, x, hpi, hx, hxw, hsrc, hia⟩ := hlook j (w, v) hp
    show StackParam (pushed d RA).dmem (Bridge.Flat.frameBase a.sp + 8 * j) w (ρ v)
    rw [hB]
    simp only [ρ]
    rw [paramRegs_param _ _ _ _ w v hnd hpi]
    unfold argVal
    simp only [hsrc, hx, Option.map_some, Option.getD_some]
    have := hstk j x (by rw [List.getElem?_drop]; exact hia)
    rwa [hxw] at this
  · rintro j ⟨w, v⟩ hp
    obtain ⟨i, x, -, -, -, -, hia⟩ := hlook j (w, v) hp
    have := hstkT j x (by rw [List.getElem?_drop]; exact hia)
    have hw8 : w.bytes ≤ 8 := by cases w <;> decide
    show Bridge.Flat.frameBase a.sp + 8 * j + w.bytes ≤ _
    rw [hB]; omega
  · intro v hv hne
    have hρv : ρ v = homeRegs fn (E.al fn) (pushed d RA).regs.get64 M' sp' v := paramRegs_other fn.params _ _ v hne
    refine homeIn_of (fun S hS => ?_) (fun k hk => ?_)
    · have hS' : (E.al fn).loc v = .reg S := hS
      show (pushed d RA).regs.get64 S = ρ v
      rw [hρv]; simp only [homeRegs, hS']
    · rw [ha'sp, hM']
      show load64 M' (sp' + (Frame.ofFunc fn (E.al fn)).spillOff k) = some (ρ v)
      rw [hρv]; exact hslot v hv k hk
  · rw [hM']
    refine .internal hok' ?_ hcs hRA rfl ?_ ?_
    · rw [ha'b, ← hM']; exact pushed_load d RA hsp8
    · rw [← hM']
      have : ActHomes E a (pushed d RA).regs.get64 (pushed d RA).dmem :=
        actHomes_congr (hV.of hok) (fun y hy => pushed_out d RA hsp8 (by omega))
          (fun r hr => pushed_reg _ _ (by rintro rfl; simp [allocatable] at hr)) hhomes
      exact this
    · rw [← hM']
      have := sp_le_ra hok
      exact Rest.withVa hn (hrest.step hV (fun y hy => pushed_out d RA hsp8 (by omega))
        (fun y hy => pushed_out d RA hsp8 (by have := hy.range hok; omega))
        (fun r hr _ => pushed_reg _ _ (by rintro rfl; simp [allocatable] at hr)))

/-- **The callee's entry matches**: after the push of `RA` (the
continuation's address) at a call of an internal function that is not
variadic, at its entry `T`. -/
theorem entry_match {E : ECtx} (hC : CallPlaced E) (hN : SlotsNodup E) (hV : AlValid E) {d : MachineData}
    {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {k : Nat} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {t : Mx.Term}
    {u : Nat} {un : Mx.Unit} {fn : Mx.Func} {fr : Bridge.FrameLayout} {b' : Mx.Block} {args : List Mx.Arg}
    {RA : BitVec 64} {T : Int64}
    (hshape : MemShape E.I d.dmem) (hdf : d.df = false) (hhp : HeapOK E a stk h)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) d.dmem m)
    (hsp : (d.regs.get64 .rsp).toNat = a.sp) (hhomes : ActHomes E a d.regs.get64 d.dmem)
    (hrest : Rest E d.dmem a (callerView E a d.regs.get64 d.dmem) stk ctl)
    (hcs : CallSite a l k ret is t) (hRA : RA = contAddr E a l k)
    (hu : E.P[u]? = some un) (hfn : fn ∈ un.funcs) (hfr : E.FL.frame (Cfg.symOfRef u fn.name) = some fr)
    (hfit : E.FL.stackLo + fr.size ≤ Bridge.Flat.frameBase a.sp) (hb' : fn.block fn.entry = some b')
    (hargs : Mx.argsFit fn.params fn.pflt (Mx.abiArgs a.regs args) = true)
    (hlow : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
      Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg))
    (hxlow : ∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = a.regs q.1.reg)
    (hstk : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
      StackParam (pushed d RA).dmem (a.sp + 8 * j) x.w (Val.zext x.w (a.regs x.reg)))
    (hstkT : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x → a.sp + 8 * j + 8 ≤ E.I.base.top)
    (hT : T = E.addr (E.pl.entry u (un.funcs.idxOf fn))) (hva : fn.va = none) :
    ∃ ρ, Mx.ArgsIn fn.params (Mx.abiArgs a.regs args) ρ ∧
      Match E (.run ⟨pushed d RA, T⟩ ctl h)
        (.run (Mx.enter u fn fr (Bridge.Flat.frameBase a.sp) 0 ρ a.heap) b'.body b'.term
          (.internal a ret is t :: stk) m) := by
  obtain ⟨ρ, hρ, hHO, hMA', hE⟩ := entry_core hC hN hV hshape hdf hhp hMA hsp hhomes hrest hcs hRA hu hfn hfr hfit
    hb' hargs hlow hxlow hstk hstkT hT (n := 0) (Nat.zero_le _)
  rw [Mx.Act.with_vaOut_self hhp.va0] at hHO hE
  exact ⟨ρ, hρ, hHO, by rw [pushed_df]; exact hdf, hMA', fn.entry, b', 0, hb', (List.drop_zero).symm, rfl,
    Nat.zero_le _, .inr (.inl ⟨hE, hva⟩)⟩

/-- **The pending foreign call matches**: after the push of `RA` at a
call of a foreign function, the environment has control. -/
theorem pend_match {E : ECtx} (hV : AlValid E) (hstl : E.FL.stackLo = E.I.base.stackLo) {d : MachineData}
    {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {k : Nat} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {t : Mx.Term}
    {RA : BitVec 64} {T : Int64}
    (hshape : MemShape E.I d.dmem) (hhp : HeapOK E a stk h)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) d.dmem m)
    (hsp : (d.regs.get64 .rsp).toNat = a.sp) (hlo : E.I.base.stackLo + 8 ≤ a.sp)
    (hhomes : ActHomes E a d.regs.get64 d.dmem) (hrest : Rest E d.dmem a (callerView E a d.regs.get64 d.dmem) stk ctl)
    (hcs : CallSite a l k ret is t) (hRA : RA = contAddr E a l k) (hco : callsOut a.fn = true) :
    Match E (.wait ⟨pushed d RA, T⟩ (.ext (Saved.of (pushed d RA).regs) RA (.at T) :: ctl) h)
      (.wait (.pending a ret is t :: stk) m a.sp a.heap) := by
  have hok := hrest.frameOK
  have hin := hok.frameIn
  have hsp8 : (d.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by omega
  have htop : a.sp ≤ E.I.base.top := by have := hin.2.2.1; rw [hok.sp]; omega
  have hrsp : (Saved.of (pushed d RA).regs).rsp.toNat = a.sp - 8 := pushed_rsp d RA hsp8
  have hB : Bridge.Flat.frameBase a.sp = a.sp := sp_aligned hok
  refine ⟨.pending hok hcs hRA (by rw [hrsp]; omega) hco hhp.va0 ?_ ?_, ?_, by rw [bound_ext, hrsp]; omega, hhp.sub⟩
  · exact actHomes_congr (hV.of hok) (fun y hy => pushed_out d RA hsp8 (by omega)) (fun r hr => by
      rw [savedView_of _ r hr, pushed_reg _ _ (by rintro rfl; simp [allocatable] at hr)]) hhomes
  · have := sp_le_ra hok
    exact hrest.step hV (fun y hy => pushed_out d RA hsp8 (by omega))
      (fun y hy => pushed_out d RA hsp8 (by have := hy.range hok; omega)) fun r hr _ => by
        rw [savedView_of _ r hr, pushed_reg _ _ (by rintro rfl; simp [allocatable] at hr)]
  · refine ⟨fun x hx => ?_, hMA.mapped⟩
    have hab := sp_le_ra hok
    have hbase := hhp.base
    have hco' := outAreaOf_of_callsOut hco
    have hle := hok.out_le
    have L := ofFunc_layout a.fn (E.al a.fn)
    have := L.slotEnd; have := L.spillBase; have := L.edgeBase
    have haw : Bridge.Flat.argWindow = Open.argWindow := rfl
    have hcw : a.sp + Open.argWindow ≤ a.base - 8 := by omega
    -- no allocation of the source lies in the running chain's stack
    have hnh : ∀ x, E.I.base.stackLo ≤ x → x < a.base → Bridge.Flat.inHeap a.heap x = false := by
      intro x h1 h2
      cases hx' : Bridge.Flat.inHeap a.heap x
      · rfl
      · exact (hhp.clear x hx' (by omega) (by omega)).elim
    have hmapT : ∀ x, E.I.base.stackLo ≤ x → x < E.I.base.top →
        (byte (pushed d RA).dmem x).isSome = (m x).isSome := by
      intro x h1 h2
      rw [pushed_isSome d RA hsp8 (hshape.2.1 x h1 h2), hMA.mapped x h1 h2]
    by_cases hacc : Mx.accReserved E.FL a stk x = false
    · have hm := hMA x hacc
      by_cases hxr : a.sp - 8 ≤ x ∧ x < a.sp
      · have hF : E.O.free (.pending a ret is t :: stk) a.sp a.heap x := by
          simp only [ECtx.O, Mx.EnvStack.windows_free, Bridge.Flat.EnvFree, Bridge.Flat.below, hstl]
          exact ⟨.inl ⟨by omega, hxr.2⟩, hnh x (by omega) (by omega)⟩
        exact ⟨fun _ => hmapT x (by omega) (by omega), fun hn => absurd hF hn⟩
      · have := pushed_out d RA hsp8 (x := x) (by omega)
        exact ⟨fun _ => by rw [this, hm], fun _ => by rw [this, hm]⟩
    · -- a reserved byte the environment may use: in an argument window, and free
      have hacc' : Mx.accReserved E.FL a stk x = true := by simpa using hacc
      simp only [Mx.accReserved, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hacc'
      obtain ⟨h1, h2⟩ := hacc'
      have hbd : E.I.base.stackLo ≤ x ∧ x < E.I.base.top := by
        simp only [Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · have := reserved_frame hok h1; omega
        · have := Rest.reserved_above hrest x h1; omega
      have hs : Mx.stkReserved (.pending a ret is t :: stk) x = true := by
        simp only [Mx.stkReserved, Bool.or_eq_true] at h1 ⊢
        rcases h1 with h1 | h1 <;> simp [h1]
      have hw : Bridge.Flat.inWindows E.FL.top (Mx.pendSps (.pending a ret is t :: stk)) x = true := by
        simpa [Mx.envReserved, hs] using hx
      have hw2 : (Bridge.Flat.inWindow E.FL.top a.sp x || Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) x) = true := by
        simpa only [Mx.pendSps, Bridge.Flat.inWindows, List.any_cons] using hw
      have hnh' : Bridge.Flat.inHeap a.heap x = false := by
        rcases Nat.lt_or_ge x a.base with hlt | hge
        · exact hnh x hbd.1 hlt
        · rcases h2 with h2 | h2
          · exact h2
          · rw [h2, Bool.or_false] at hw2
            simp only [Bridge.Flat.inWindow, Bool.and_eq_true, decide_eq_true_eq] at hw2
            omega
      have hF : E.O.free (.pending a ret is t :: stk) a.sp a.heap x := by
        simp only [ECtx.O, Mx.EnvStack.windows_free, Bridge.Flat.EnvFree]
        exact ⟨.inr hw, hnh'⟩
      exact ⟨fun _ => hmapT x hbd.1 hbd.2, fun hn => absurd hF hn⟩

/-- **A call whose callee's frame does not fit faults**: after the push,
at the callee's entry. -/
theorem pfault_match {E : ECtx} {d : MachineData} {ctl : List Open.Ctl} {a : Mx.Act} {stk : List Mx.Frame}
    {u : Nat} {un : Mx.Unit} {fn : Mx.Func} {RA : BitVec 64} {T : Int64} {ρ : Reg64 → BitVec 64}
    (hsp : (d.regs.get64 .rsp).toNat = a.sp) (hlo : E.I.base.stackLo + 8 ≤ a.sp) (htop : a.sp ≤ E.I.base.top)
    (hrest : Rest E d.dmem a ρ stk ctl)
    (hu : E.P[u]? = some un) (hfn : fn ∈ un.funcs)
    (hnofit : a.sp < E.I.base.stackLo + (Frame.ofFunc fn (E.al fn)).size)
    (hT : T = E.addr (E.pl.entry u (un.funcs.idxOf fn))) :
    PFault E ⟨pushed d RA, T⟩ ctl := by
  have hsp8 : (d.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by omega
  have hlt := List.idxOf_lt_length_of_mem hfn
  refine ⟨u, un, un.funcs.idxOf fn, fn, hu, by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt], hT,
    hrest.envForeign, ?_, ?_⟩
  · show E.I.base.stackLo ≤ ((pushed d RA).regs.get64 .rsp).toNat
    rw [pushed_rsp d RA hsp8]; omega
  · show ((pushed d RA).regs.get64 .rsp).toNat + 8 ≤ _ ∧ ((pushed d RA).regs.get64 .rsp).toNat + 8 < _
    rw [pushed_rsp d RA hsp8]; omega

/-! ## The call instruction's cases -/

/-- A silent step to `wrong`. -/
theorem simAt_wrong_step {E : ECtx} {t : Open.OState} {s : Mx.State} (hs : E.src.step s none .wrong) :
    SimAt E t s := by
  have := Star.step hs (Star.refl (L := E.src) .wrong)
  exact .inl ⟨.wrong, by simpa using this, .inl trivial⟩

/-- The call instruction (any target) at index `jc`, with `rsp` the
caller's `a.sp` just above the stack's bottom: its push faults in the
guard. -/
theorem ev_call_pushFault {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hGB : GuardBig E)
    {σ : Type} {S : LTS σ C.Event} {M : Open.OState → σ → Prop} {s₀ : σ}
    {ctl : List Open.Ctl} {h : Open.Heap} {t : MachineState} {jc : Nat} {c : Kraken.Sized Directive}
    {tg : RelRegOrMem} {nt : Bool} {sp : Nat}
    (hk : OInstrAt E.I ctl jc (.regular .W64 .W64 (.call tg nt) false)) (hc : E.I.base.exe.program[jc]? = some c)
    (hi : c.directive = .instr (.regular .W64 .W64 (.call tg nt) false)) (hpc : t.pc = E.I.base.exe.addrOf jc)
    (hshape : MemShape E.I t.data.dmem) (hsp : (t.data.regs.get64 .rsp).toNat = sp)
    (hlo : E.I.base.stackLo ≤ sp) (hhi : sp < E.I.base.stackLo + 8) (htopsp : sp ≤ E.I.base.top)
    (hw : ∀ (F : Fault → Prop), readBytes (byte t.data.dmem) (t.data.regs.get64 .rsp - 8).toNat 8 = none →
      byte t.data.dmem (2 ^ 64 - 1) = none → F (.noWrite (accSpan (t.data.regs.get64 .rsp - 8) 8)) →
      JumpWpA E.I.base F (SpanAvoid E.X.volRanges) (E.I.base.exe.addrOf jc) c (fun _ => False) t.data) :
    Ev E.EM (Open.lts E.I) S M s₀ 1 (.run t ctl h) := by
  have hg : E.I.base.guardLo + 4096 ≤ E.I.base.stackLo := hGB
  have hlt : (t.data.regs.get64 .rsp).toNat < 2 ^ 64 := BitVec.isLt _
  have h8 : 8 ≤ sp := by omega
  have hsp8 : (t.data.regs.get64 .rsp).toNat = (sp - 8) + 8 := by omega
  have hA : (t.data.regs.get64 .rsp - 8).toNat = sp - 8 := by
    rw [rsp_sub8 hsp8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnone : byte t.data.dmem (sp - 8) = none := hshape.1 _ (by omega) (by omega)
  refine ev_jumpAt (k := 0) (F := fun f => f = .noWrite (accSpan (t.data.regs.get64 .rsp - 8) 8)) hP.good hk hc hi hpc
    ?_ (hw _ (by rw [hA]; exact mapM_none_of (k := 0) (by omega) (by simpa using hnone)) hshape.2.2 rfl)
    (fun h => ECtx.quiet h) (fun _ h => h.elim)
  rintro f rfl
  have hl : (accSpan (t.data.regs.get64 .rsp - 8) 8).lower.val = sp - 8 := by rw [accSpan_lower, hA]
  have hu : (accSpan (t.data.regs.get64 .rsp - 8) 8).upper.val = sp := by
    rw [accSpan_upper, hA, Nat.min_eq_left (by omega)]; exact Nat.sub_add_cancel h8
  refine ⟨⟨⟨sp - 8, by rw [hl]; exact Nat.le_refl _, by rw [hu]; omega, hnone, fun b h1 h2 => by rw [hl] at h1; omega, by omega, by omega⟩,
    ?_⟩, ?_⟩
  · intro x h1 h2
    rw [hl] at h1; rw [hu] at h2
    by_cases hx : x < E.I.base.stackLo
    · exact hC.guardRW x (by omega) hx
    · exact hP.stackRW x (by omega) (by omega)
  · intro d hd i' hi'
    obtain ⟨c', hc', hic, hz, -⟩ := hk.at_.at_
    rw [hc] at hc'; cases hc'
    rw [hpc] at hd
    rw [instrs_at hP.good hc hic hz hd hi']
    exact .inr (by show (accSpan _ 8).lower.val = _; rw [accSpan_lower]; rfl)

/-- The `i`-th argument register (`Backend.X64.argRegs`) is the
classifier's `i`-th INTEGER register (`AbiClassify.argGpr`). -/
theorem argGpr_of_argRegs (d : MachineData) : ∀ (i : Nat) (R : Reg64), Backend.X64.argRegs[i]? = some R →
    AbiClassify.argGpr d i = (d.regs.get64 R).toNat
  | 0, R, h | 1, R, h | 2, R, h | 3, R, h | 4, R, h | 5, R, h => by
    simp [Backend.X64.argRegs] at h; subst h; rfl
  | i + 6, R, h => by simp [Backend.X64.argRegs] at h

/-- The outgoing area lies below the return address. -/
theorem FrameOK.out_le_ra {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) : a.sp + outAreaOf a.fn + 8 ≤ a.base := by
  have hle := hok.out_le
  have L := ofFunc_layout a.fn (E.al a.fn)
  have := L.slotEnd; have := L.spillBase; have := L.edgeBase
  unfold Frame.saveBase at *
  omega

/-- The eightbyte at `A` holds a 64-bit number whose low `w` bits are
`v`'s, in little-endian order. -/
def SlotHolds (M : DataMem) (A : Nat) (w : Bits) (v : BitVec 64) : Prop :=
  ∃ X : BitVec 64, Mx.low w X = Mx.low w v ∧ ∀ k < 8, byte M (A + k) = some (BitVec.ofNat 8 (X.toNat / 256 ^ k))

theorem SlotHolds.congr {M M' : DataMem} {A : Nat} {w : Bits} {v : BitVec 64} (h : SlotHolds M A w v)
    (hM : ∀ k < 8, byte M' (A + k) = byte M (A + k)) : SlotHolds M' A w v :=
  let ⟨X, hX, hb⟩ := h
  ⟨X, hX, fun k hk => by rw [hM k hk]; exact hb k hk⟩

theorem extractLsb'_byte (X : BitVec 64) (k : Nat) :
    X.extractLsb' (8 * k) 8 = BitVec.ofNat 8 (X.toNat / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem slotHolds_store (m : DataMem) {A : Nat} (X : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) {w : Bits} {v : BitVec 64}
    (hl : Mx.low w X = Mx.low w v) : SlotHolds (Mem.storeInt m (BitVec.ofNat 64 A) 8 X.toInt) A w v := by
  refine ⟨X, hl, fun k hk => ?_⟩
  rw [byte_storeInt8 _ _ _ hA, ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), show A + k - A = k by omega]
  simp [bytesOf, hk, extractLsb'_byte]

/-- INTEGER arguments' ABI values. -/
theorem abiArgs_int {ρ : Mx.Regs} {args : List Mx.Arg} (h : ∀ x ∈ args, x.flt = false) :
    Mx.abiArgs ρ args = args.map fun x => .mk x.w.n (Mx.low x.w (ρ x.reg)) :=
  List.map_congr_left fun x hx => by simp [Mx.abiOf, h x hx]

/-- A call of the units passes at most `maxArgs` INTEGER and `maxSse`
SSE arguments, each of an ABI width (`callArgsOk`, through
`Placed.callsOk`). -/
theorem callArgsOk_args {args : List Mx.Arg} {ret : Option (Bits × Bool × Option Mx.VReg)} {i : Mx.Instr}
    (hi : (∃ f, i = .call f args ret) ∨ ∃ g, i = .callInd g args ret) (h : callArgsOk i = true) :
    (intArgs args).length ≤ maxArgs ∧ (sseArgs args).length ≤ maxSse ∧ ∀ x ∈ args, sseWidthOk x.flt x.w = true := by
  rcases hi with ⟨f, rfl⟩ | ⟨g, rfl⟩ <;>
  · simp only [callArgsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem callIn_ok {E : ECtx} (hP : Placed E) {u : Nat} {i : Mx.Instr} (h : CallIn E u i) :
    callArgsOk i = true := by
  obtain ⟨un, fn, l, b, k, hu, hf, hb, hk⟩ := h
  exact hP.callsOk _ _ _ hu hf _ (block_mem hb) _ (List.mem_of_getElem? hk)

theorem callIn_args {E : ECtx} (hP : Placed E) {u : Nat} {f : SymRef} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} (h : CallIn E u (.call f args ret)) :
    (intArgs args).length ≤ maxArgs ∧ (sseArgs args).length ≤ maxSse ∧ ∀ x ∈ args, sseWidthOk x.flt x.w = true :=
  callArgsOk_args (.inl ⟨f, rfl⟩) (callIn_ok hP h)

theorem callIndIn_args {E : ECtx} (hP : Placed E) {u : Nat} {g : Mx.VReg} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} (h : CallIn E u (.callInd g args ret)) :
    (intArgs args).length ≤ maxArgs ∧ (sseArgs args).length ≤ maxSse ∧ ∀ x ∈ args, sseWidthOk x.flt x.w = true :=
  callArgsOk_args (.inr ⟨g, rfl⟩) (callIn_ok hP h)

theorem clsOf_abiArgs (ρ : Mx.Regs) (args : List Mx.Arg) :
    AbiClassify.clsOf (Mx.abiArgs ρ args) = args.map (·.flt) := by
  simp only [AbiClassify.clsOf, Mx.abiArgs, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  cases h : x.flt <;> simp [Mx.abiOf, h, AbiClassify.isSse]

/-- Each argument of a call is a scalar of the classifier: SSE ones are
32 or 64 bits (`sseWidthOk`). -/
theorem abiArgs_scalar {ρ : Mx.Regs} {args : List Mx.Arg} (hw : ∀ x ∈ args, sseWidthOk x.flt x.w = true) :
    ∀ v ∈ Mx.abiArgs ρ args, AbiClassify.ScalarArg v := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  have h := hw x hx
  cases hf : x.flt
  · simp only [Mx.abiOf, hf, Bool.false_eq_true, ↓reduceIte]; exact .inl (bits_n_abi x.w)
  · simp only [Mx.abiOf, hf, ↓reduceIte]
    refine .inr ?_
    show x.w.n = 32 ∨ x.w.n = 64
    cases hxw : x.w <;> simp_all [sseWidthOk, Bits.n]

theorem abiArgs_get {ρ : Mx.Regs} {args : List Mx.Arg} {i : Nat} {v : C.AbiVal}
    (h : (Mx.abiArgs ρ args)[i]? = some v) :
    ∃ y : Mx.Arg, args[i]? = some y ∧ v = Mx.abiOf y.flt y.w (Mx.low y.w (ρ y.reg)) := by
  simp only [Mx.abiArgs, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨y, hy, rfl⟩

/-- **A call's arguments where the psABI puts them**: the source's
arguments (`Mx.abiArgs`) are, by class, the low bits of the INTEGER
argument registers and past the sixth of their eightbyte slots from the
caller's `rsp` (`sp`, the callee's `rsp + 8`), within the window, and the
low bits of `%xmm0`-`%xmm7`. -/
theorem argsAt_abiArgs (ρ : Mx.Regs) (d : MachineData) (top : Nat) (args : List Mx.Arg) {sp : Nat}
    (hw : ∀ x ∈ args, sseWidthOk x.flt x.w = true) (hsse : (sseArgs args).length ≤ maxSse)
    (hsp : (d.regs.get64 .rsp).toNat + 8 = sp)
    (hq : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
      Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (ρ q.1.reg))
    (hx : ∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = ρ q.1.reg)
    (hstk : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
      sp + 8 * j + 8 ≤ top ∧ SlotHolds d.dmem (sp + 8 * j) x.w (ρ x.reg)) :
    Abi.ArgsAt (Mx.abiArgs ρ args) d top ∧ (∀ v ∈ Mx.abiArgs ρ args, AbiClassify.ScalarArg v) := by
  have hall := abiArgs_scalar (ρ := ρ) hw
  have hcls := clsOf_abiArgs ρ args
  have hs8 : (args.map (·.flt)).count true ≤ 8 := by
    rw [← sseArgs_length]; simpa [maxSse, xmmRegs] using hsse
  refine ⟨AbiClassify.argsAt_of_scalars hall (by rw [hcls]; exact hs8) (fun i w x hv hi => ?_)
    (fun i w x hv => ?_) (fun i w x hv hi => ?_), hall⟩
  · rw [hcls] at hi ⊢
    obtain ⟨y, hy, he⟩ := abiArgs_get hv
    cases hf : y.flt
    · simp only [Mx.abiOf, hf, Bool.false_eq_true, ↓reduceIte, C.AbiVal.mk.injEq] at he
      obtain ⟨rfl, hxe⟩ := he
      rw [eq_of_heq hxe]
      obtain ⟨R, hR⟩ : ∃ R, Backend.X64.argRegs[((args.map (·.flt)).take i).count false]? = some R :=
        ⟨_, List.getElem?_eq_getElem (by simp only [Backend.X64.argRegs, List.length_cons, List.length_nil]; omega)⟩
      rw [argGpr_of_argRegs d _ R hR, ← hq (y, R) (mem_zip_of_getElem? (intArgs_getElem? hy hf) hR)]
      simp [Mx.low, BitVec.toNat_setWidth]
    · simp [Mx.abiOf, hf] at he
  · rw [hcls]
    obtain ⟨y, hy, he⟩ := abiArgs_get hv
    cases hf : y.flt
    · simp [Mx.abiOf, hf] at he
    · simp only [Mx.abiOf, hf, ↓reduceIte, C.AbiVal.sse.injEq] at he
      obtain ⟨rfl, hxe⟩ := he
      rw [eq_of_heq hxe]
      have hlt := AbiClassify.count_take_lt (l := args.map (·.flt)) (i := i) (b := true) (by simp [hy, hf])
      obtain ⟨r, hr⟩ : ∃ r, xmmRegs[((args.map (·.flt)).take i).count true]? = some r :=
        ⟨_, List.getElem?_eq_getElem (by simp only [xmmRegs, List.length_cons, List.length_nil]; omega)⟩
      rw [xmmVal_xlo_at d hr _ (by cases y.w <;> simp [Bits.n]),
        hx (y, r) (mem_zip_of_getElem? (sseArgs_getElem? hy hf) hr)]
      rfl
  · rw [hcls] at hi ⊢
    obtain ⟨y, hy, he⟩ := abiArgs_get hv
    cases hf : y.flt
    · simp only [Mx.abiOf, hf, Bool.false_eq_true, ↓reduceIte, C.AbiVal.mk.injEq] at he
      obtain ⟨rfl, hxe⟩ := he
      rw [eq_of_heq hxe]
      generalize hg : ((args.map (·.flt)).take i).count false = g at hi ⊢
      have hy' : ((intArgs args).drop Backend.X64.argRegs.length)[g - 6]? = some y := by
        rw [List.getElem?_drop, show Backend.X64.argRegs.length + (g - 6) = g by simp [Backend.X64.argRegs]; omega,
          ← hg]
        exact intArgs_getElem? hy hf
      obtain ⟨htop, X, hX, hb⟩ := hstk (g - 6) y hy'
      have hsp' : d.regs.rsp.toNat + 8 = sp := hsp
      refine ⟨by omega, X.toNat, ?_, fun k hk => by rw [hsp']; exact hb k hk⟩
      have := congrArg BitVec.toNat hX
      simpa [Mx.low, BitVec.toNat_setWidth] using this
    · simp [Mx.abiOf, hf] at he

/-- **At a foreign function's address**: the boundary's call out, the
source's foreign call. -/
theorem ev_extAt {E : ECtx} (hX : ExtIntercepted E) {t : MachineState}
    {ctl : List Open.Ctl} {h : Open.Heap} {g : String} {vs : List C.AbiVal} {ra : BitVec 64}
    {s₀ s' : Mx.State}
    (hours : ¬ Open.OurCode E.I t.pc) (hnr : ∀ ra, Open.ForeignRet E.I ra → t.pc.toBitVec ≠ ra)
    (haddr : E.I.base.addr g = some t.pc)
    (hargs : Abi.ArgsAt vs t.data E.I.base.top) (hal : Abi.AlOk vs t.data)
    (halign : (t.data.regs.rsp.toNat + 8) % 16 = 0) (hdf : t.data.df = false)
    (hra : load64 t.data.dmem t.data.regs.rsp.toNat = some ra)
    (hlo : E.I.base.stackLo ≤ t.data.regs.rsp.toNat) (hhi : t.data.regs.rsp.toNat + 8 ≤ E.I.base.top)
    (henv : EnvForeign E.I ctl)
    (hsrc : Plus E.src s₀ [.extCall g vs (Abi.outWitness t.data E.I.base.top)] s')
    (hm : Match E (.wait t (.ext (Saved.of t.data.regs) ra (.at t.pc) :: ctl) h) s') :
    Ev E.EM (Open.lts E.I) E.src (Match E) s₀ 1 (.run t ctl h) := by
  have hin : ¬ Open.InnerRet ctl t.pc := by
    rintro ⟨sv, ra', ctl', rfl, hpc⟩
    exact hnr ra' (henv sv ra' ctl' rfl) hpc
  refine ⟨fun hf => by simp [Open.lts] at hf, fun _ => .inl ⟨_, _, Open.Step.callOut hours hin hra hlo hhi⟩,
    fun l t' hst => ?_⟩
  cases hst with
  | exec hn => exact absurd hn hours
  | guard hn => exact absurd hn hours
  | trap hn => exact absurd hn hours
  | hwFault hn => exact absurd hn hours
  | unimpl hn => exact absurd hn hours
  | @callOut _ _ _ ra' _ _ hra' _ _ =>
    rw [hra] at hra'; cases hra'
    exact .inl ⟨[.extCall g vs _], _, Abi.EvMatch.one ⟨hX.addr g t.pc haddr, hargs, hal, hdf, halign, rfl⟩, hsrc, hm⟩
  | retOut hpc => exact absurd ⟨_, _, _, rfl, hpc⟩ hin

/-- **Straight-line code, then a call instruction**: if every state at the
call instruction (after `pre`, in `Q`) runs the source step (`EvI`), the
start state does. -/
theorem simAt_seqCall {E : ECtx} (hP : Placed E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {s₀ : Mx.State} {j : Nat} {pre : Code} {c1 : Directive} {i1 : _root_.Instr}
    {X : List (Kraken.Sized Directive)} (hi1 : c1 = .instr i1)
    (hpl : PlacedAt E.I.base j (sized pre ++ ⟨c1, dirSize c1⟩ :: X))
    (hrun : ORunnable E.I ctl j (sized pre ++ ⟨c1, dirSize c1⟩ :: X)) (hpc : s.pc = E.I.base.exe.addrOf j)
    {Q : MachineData → Prop}
    (hw : SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q (E.I.base.exe.addrOf j) (sized pre) s.data)
    (hfin : ∀ t : MachineState, OInstrAt E.I ctl (j + (sized pre).length) i1 →
      E.I.base.exe.program[j + (sized pre).length]? = some ⟨c1, dirSize c1⟩ →
      t.pc = E.I.base.exe.addrOf (j + (sized pre).length) → Q t.data →
      EvI E.EM (Open.lts E.I) E.src (Match E) s₀ (.run t ctl h)) :
    SimAtI E (.run s ctl h) s₀ := by
  obtain ⟨hc, -⟩ := hpl.append.2.cons
  obtain ⟨hk0, -⟩ := hrun.append.2.cons
  have hk : OInstrAt E.I ctl (j + (sized pre).length) i1 := by
    rcases hk0 with ⟨i', hi', hk⟩ | hz
    · rw [hi1] at hi'; cases hi'; exact hk
    · have := hP.good.instrSized _ (List.mem_of_getElem? hc) i1 hi1; omega
  exact .inr (evI_of_oreach (Inv := fun _ => True) (fun h => ECtx.quiet h) (fun _ _ _ _ _ => trivial)
    (fun t ht _ => hfin t hk hc ht.1 ht.2)
    (oreach_of_seqWpA hP.good _ j s hpl.append.1 hrun.append.1 hpc hw) trivial)

theorem rsp_sub8_toNat {r : BitVec 64} {sp : Nat} (h : r.toNat = sp) (h8 : 8 ≤ sp) : (r - 8).toNat = sp - 8 := by
  have : r.toNat < 2 ^ 64 := BitVec.isLt _
  rw [rsp_sub8 (A := sp - 8) (by omega), BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- What holds at the call instruction: `rsp` the caller's, the direction
flag as at the body position, memory as there outside the outgoing
argument area, the caller's homes and the frames below, the arguments in
their registers and stack slots. -/
structure CallState (E : ECtx) (h : Open.Heap) (a : Mx.Act) (stk : List Mx.Frame) (ctl : List Open.Ctl)
    (m : Mx.FMem) (args : List Mx.Arg) (d : MachineData) : Prop where
  rsp : (d.regs.get64 .rsp).toNat = a.sp
  shape : MemShape E.I d.dmem
  df : d.df = false
  agree : MemAgree E h (Mx.accReserved E.FL a stk) d.dmem m
  homes : ActHomes E a d.regs.get64 d.dmem
  rest : Rest E d.dmem a (callerView E a d.regs.get64 d.dmem) stk ctl
  /-- The INTEGER arguments in their registers (`argMoves`). -/
  low : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
    Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg)
  /-- The SSE arguments in the low 64 bits of `%xmm0`-`%xmm7`
  (`sseMoves`). -/
  xlow : ∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = a.regs q.1.reg
  /-- The INTEGER arguments past the sixth in their eightbyte slots at
  `rsp`, the outgoing argument area (`stackArgs`). -/
  stack : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
    SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg)
  /-- `rax` is the number of SSE arguments modulo 256 (the exact count
  under `callArgsOk`, at most eight): `alSet` runs last, so `%al`
  is that number at the call instruction and at the linked call target,
  after the push (`hst.al_pushed`). -/
  al : d.regs.get64 .rax = BitVec.ofNat 64 ((sseArgs args).length % 256)
  /-- The stack arguments' slots end in the stack (in the outgoing area). -/
  stackTop : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
    a.sp + 8 * j + 8 ≤ E.I.base.top

/-- **`%al` at the call target**: the push of the return address
leaves `rax`, so in the state after it, at the linked call target (for a
call out the import's address, which can be a PLT entry), the low 8 bits
of `rax` are the number of SSE arguments (`Abi.AlOk`, `CallState.argsAt`). -/
theorem CallState.al_pushed {E : ECtx} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    {m : Mx.FMem} {args : List Mx.Arg} {d : MachineData} (hst : CallState E h a stk ctl m args d) (v : BitVec 64)
    (hsse : (sseArgs args).length ≤ maxSse) :
    ((pushed d v).regs.rax.toBitVec.setWidth 8).toNat = (sseArgs args).length :=
  al_of_rax (by rw [pushed_reg _ _ (by simp)]; exact hst.al) (by simp only [maxSse, xmmRegs] at hsse; simp at hsse; omega)

/-- The push succeeds: the bytes below `rsp` are the stack's. -/
theorem push_ok {E : ECtx} (hP : Placed E) {d : MachineData} {sp : Nat} (hsp : (d.regs.get64 .rsp).toNat = sp)
    (hshape : MemShape E.I d.dmem) (hlo : E.I.base.stackLo + 8 ≤ sp) (htop : sp ≤ E.I.base.top) :
    (∃ old, readBytes (byte d.dmem) (d.regs.get64 .rsp - 8).toNat 8 = some old) ∧
      ∀ x, (d.regs.get64 .rsp - 8).toNat ≤ x → x < (d.regs.get64 .rsp - 8).toNat + 8 → ¬ E.I.base.ReadOnlyAt x := by
  rw [rsp_sub8_toNat hsp (by omega)]
  refine ⟨Option.isSome_iff_exists.mp (readBytes_isSome fun i hi => hshape.2.1 _ (by omega) (by omega)),
    fun x h1 h2 => hP.stackRW x (by omega) (by omega)⟩

/-- The push's bytes, below `rsp` in the stack, avoid the volatile ranges. -/
theorem push_av {E : ECtx} (hP : Placed E) {d : MachineData} {sp : Nat} (hsp : (d.regs.get64 .rsp).toNat = sp)
    (hlo : E.I.base.stackLo + 8 ≤ sp) (htop : sp ≤ E.I.base.top) :
    NatAv (SpanAvoid E.X.volRanges) (d.regs.get64 .rsp - 8).toNat 8 := by
  rw [rsp_sub8_toNat hsp (by omega)]; exact natAv_stack hP (by omega) (by omega)

/-- A stack argument's slot lies in the outgoing area, below the top of
the stack. -/
theorem stack_window {E : ECtx} {a : Mx.Act} (hok : FrameOK E a) (hco : callsOut a.fn = true) {args : List Mx.Arg}
    (hlen : args.length ≤ maxArgs) {j : Nat} {x : Mx.Arg}
    (hj : (args.drop Backend.X64.argRegs.length)[j]? = some x) : a.sp + 8 * j + 8 ≤ E.I.base.top := by
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hra := hok.out_le_ra
  rw [outAreaOf_of_callsOut hco] at hra
  have := hok.frameIn.2.2.1
  have : maxArgs = Backend.X64.argRegs.length + 16 := rfl
  simp at hjl; show _ ≤ _; unfold Open.argWindow at hra; omega

/-- **The arguments at the callee's first instruction**, after the push
of the return address `RA` (the stack arguments below the top,
`CallState.stackTop`). -/
theorem CallState.argsAt {E : ECtx} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    {m : Mx.FMem} {args : List Mx.Arg} {d : MachineData} (hst : CallState E h a stk ctl m args d)
    (hlo : E.I.base.stackLo + 8 ≤ a.sp) (hsse : (sseArgs args).length ≤ maxSse)
    (hw : ∀ x ∈ args, sseWidthOk x.flt x.w = true) (RA : BitVec 64) :
    Abi.ArgsAt (Mx.abiArgs a.regs args) (pushed d RA) E.I.base.top ∧
      Abi.AlOk (Mx.abiArgs a.regs args) (pushed d RA) := by
  have hsp8 : (d.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by rw [hst.rsp]; omega
  have hrsp' : ((pushed d RA).regs.get64 .rsp).toNat = a.sp - 8 := pushed_rsp _ _ hsp8
  obtain ⟨hargs, hall⟩ := argsAt_abiArgs a.regs (pushed d RA) E.I.base.top args (sp := a.sp) hw hsse
    (by rw [hrsp']; omega)
    (fun q hq => by rw [pushed_reg _ _ (argRegs_ne_rsp' (List.of_mem_zip hq).2)]; exact hst.low q hq)
    (fun q hq => hst.xlow q hq)
    fun j x hj => ⟨hst.stackTop j x hj,
      (hst.stack j x hj).congr fun i hi => pushed_out _ _ hsp8 (.inr (by omega))⟩
  refine ⟨hargs, AbiClassify.alOk_of_al hall ?_ ?_⟩
  · rw [clsOf_abiArgs, ← sseArgs_length]; simpa [maxSse, xmmRegs] using hsse
  · rw [clsOf_abiArgs, ← sseArgs_length]; exact hst.al_pushed RA hsse

theorem frameBase_mod16 (sp : Nat) : Bridge.Flat.frameBase sp % 16 = 0 := Nat.mul_mod_left _ _

/-- No function a unit defines has the symbol `s` that `Mx.findDef` finds
no definition of. -/
theorem findDef_none {P : List Mx.Unit} {s : C.Sym} (h : Mx.findDef P s = none) :
    ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), P[u]? = some un → f ∈ un.funcs → Cfg.symOfRef u f.name ≠ s := by
  intro u un f hu hf heq
  have hmem : (u, f) ∈ Mx.funcsOf P := by
    simp only [Mx.funcsOf, List.mem_flatMap, List.mem_map]
    exact ⟨(un, u), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hu), f, hf, rfl⟩
  have := List.find?_eq_none.mp h _ hmem
  simp [heq] at this

/-- A function of the units calls no `f` that `Mx.findDirect` finds no
definition of under its own name. -/
theorem findDirect_none_ne {E : ECtx} {a : Mx.Act} (hu : ∃ un, E.P[a.unit]? = some un ∧ a.fn ∈ un.funcs)
    {f : SymRef} (h : Mx.findDirect E.P a.unit f = none) : f ≠ a.fn.name := by
  rintro rfl
  obtain ⟨un, hu, hf⟩ := hu
  exact findDef_none h _ _ _ hu hf rfl

/-- **A direct call of an external function no unit defines uses its
name** (`callLabel`: no alias). -/
theorem callLabel_foreign {E : ECtx} {u : Nat} {f : SymRef} (h : Mx.findDirect E.P u f = none)
    (hint : f.internal = false) : callLabel (E.opts u) (E.fns u) f = f.name := by
  unfold callLabel
  split
  · next hc =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases hU : E.P[u]? with
    | none => have := hc.2; simp [ECtx.fns, fnsOf, hU] at this
    | some uu =>
      have hm := hc.2
      rw [ECtx.fns_of hU] at hm
      obtain ⟨f', hget, hname⟩ := funcNames_idxOf hm
      exact absurd (by rw [hname]) (findDef_none h _ _ _ hU (List.mem_of_getElem? hget))
  · simp [symLabel, hint]

/-- **An import call's effect** (`ev_call_direct`'s foreign case), under
its premises (see the statement): the call's label
is `f.name`; `ExtIntercepted.direct` gives `f.name` an address `pc`
outside our code that is no foreign return address (the call's argument
placement is `CallState.argsAt`'s); and the
call's `JumpWp` pushes the return address and jumps to `pc`. -/
theorem importCall_wp {E : ECtx} (hX : ExtIntercepted E) {t : MachineState} {ctl : List Open.Ctl}
    {u : Nat} {f : SymRef} {args : List Mx.Arg} {ret : Option (Bits × Bool × Option Mx.VReg)} {jc : Nat}
    {old : List (BitVec 8)} {Av : DataAccess → Prop}
    (hcall : CallIn E u (.call f args ret)) (hint : f.internal = false) (hfd : Mx.findDirect E.P u f = none)
    (hk : OInstrAt E.I ctl jc (.regular .W64 .W64 (.call (relTo (callLabel (E.opts u) (E.fns u) f)) false) false))
    (hc : E.I.base.exe.program[jc]? = some ⟨callRel (callLabel (E.opts u) (E.fns u) f), dirSize (callRel (callLabel (E.opts u) (E.fns u) f))⟩)
    (hold : readBytes (byte t.data.dmem) (t.data.regs.get64 .rsp - 8).toNat 8 = some old)
    (hW : ∀ x, (t.data.regs.get64 .rsp - 8).toNat ≤ x → x < (t.data.regs.get64 .rsp - 8).toNat + 8 →
      ¬ E.I.base.ReadOnlyAt x)
    (hav : NatAv Av (t.data.regs.get64 .rsp - 8).toNat 8) :
    callLabel (E.opts u) (E.fns u) f = f.name ∧ ∃ pc, E.I.base.addr f.name = some pc ∧ ¬ Open.OurCode E.I pc ∧
      (∀ ra, Open.ForeignRet E.I ra → pc.toBitVec ≠ ra) ∧
      JumpWpA E.I.base (fun _ => False) Av (E.I.base.exe.addrOf jc)
        ⟨callRel (callLabel (E.opts u) (E.fns u) f), dirSize (callRel (callLabel (E.opts u) (E.fns u) f))⟩
        (· = ⟨pushed t.data (E.I.base.exe.addrOf (jc + 1)).toBitVec, pc⟩) t.data := by
  have hLf := callLabel_foreign hfd hint
  obtain ⟨pc, haddr, hours, hnr⟩ := hX.direct _ _ _ _ hcall hint hfd
  refine ⟨hLf, pc, haddr, hours, hnr, ?_⟩
  have hc' := hc
  rw [hLf] at hk hc' ⊢
  have hex := hk.at_.exec
  rw [← addrOf_succ_eq hc'] at hex
  simp only [] at hex
  have e := addrOf_succ_eq hc'
  dsimp only at e
  rw [← e, ← Kraken.Labels.label!_of_label? haddr]
  exact jumpWp_callRel hex hold hW hav rfl

/-- **An import call's lowering**, under its premises (see the
statement): the call's label
is `f.name`; under `ExtIntercepted`, `Image.addr f.name = some pc`, an
address outside our code; and the call is one `Open.Step` to `pc`,
with the return address pushed. The call out that follows at `pc` is
`ev_extAt`'s, whose arguments `Abi.AbiMatch` places.
The step that follows, `Open`'s `extCall`, is `ev_extAt`'s, under its own
premises. For a checked ELF image that gives the import a PLT symbol,
that `Image.addr f.name` is its PLT entry is the image model's fact
(`Elf.File.pltSymbols`), not this theorem's. -/
theorem importCall_lowering {E : ECtx} (hP : Placed E) (hX : ExtIntercepted E) {t : MachineState}
    {ctl : List Open.Ctl} {h : Open.Heap} {u : Nat} {f : SymRef} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} {jc : Nat} {old : List (BitVec 8)}
    (hcall : CallIn E u (.call f args ret)) (hint : f.internal = false) (hfd : Mx.findDirect E.P u f = none)
    (hk : OInstrAt E.I ctl jc (.regular .W64 .W64 (.call (relTo (callLabel (E.opts u) (E.fns u) f)) false) false))
    (hc : E.I.base.exe.program[jc]? = some ⟨callRel (callLabel (E.opts u) (E.fns u) f), dirSize (callRel (callLabel (E.opts u) (E.fns u) f))⟩)
    (hpc : t.pc = E.I.base.exe.addrOf jc)
    (hold : readBytes (byte t.data.dmem) (t.data.regs.get64 .rsp - 8).toNat 8 = some old)
    (hW : ∀ x, (t.data.regs.get64 .rsp - 8).toNat ≤ x → x < (t.data.regs.get64 .rsp - 8).toNat + 8 →
      ¬ E.I.base.ReadOnlyAt x) :
    callLabel (E.opts u) (E.fns u) f = f.name ∧ ∃ pc, E.I.base.addr f.name = some pc ∧ ¬ Open.OurCode E.I pc ∧
      ∃ l, Quiet l ∧ Open.Step E.I (.run t ctl h) l
        (.run ⟨pushed t.data (E.I.base.exe.addrOf (jc + 1)).toBitVec, pc⟩ ctl h) := by
  obtain ⟨hLf, pc, haddr, hours, -, hw⟩ := importCall_wp hX hcall hint hfd hk hc hold hW (NatAv.true _ _)
  obtain ⟨l, s', hst, hl, rfl⟩ := OSteps.instr_run (h := h) hP.good hk hc rfl hpc hw.1
  exact ⟨hLf, pc, haddr, hours, l, hl, hst⟩

/-- A stack argument's slot holds a value: it lies in the address space. -/
theorem SlotHolds.lt {M : DataMem} {A : Nat} {w : Bits} {v : BitVec 64} (h : SlotHolds M A w v) : A + 8 ≤ 2 ^ 64 := by
  obtain ⟨X, -, hb⟩ := h
  have h7 := hb 7 (by omega)
  unfold byte at h7
  split at h7
  · omega
  · cases h7

theorem natOfBytes_leBytes : ∀ (n x : Nat), C.natOfBytes (Abi.leBytes x n) = x % 2 ^ (8 * n)
  | 0, x => by simp [Abi.leBytes, C.natOfBytes, Nat.mod_one]
  | n + 1, x => by
    have e : Abi.leBytes x (n + 1) = BitVec.ofNat 8 x :: Abi.leBytes (x / 256) n := by
      simp only [Abi.leBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one,
        List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [e, C.natOfBytes, natOfBytes_leBytes n, BitVec.toNat_ofNat,
      show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, Nat.mod_mul]

/-- **A stack argument's slot holds the parameter's value at its width**,
zero-extended (`StackParam`, as the callee's prologue loads it). -/
theorem SlotHolds.stackParam {M : DataMem} {A : Nat} {w : Bits} {v : BitVec 64} (h : SlotHolds M A w v) :
    StackParam M A w (Val.zext w v) := by
  have hA := h.lt
  obtain ⟨X, hX, hb⟩ := h
  have h8 : w.bytes ≤ 8 := by cases w <;> decide
  refine ⟨by omega, Abi.leBytes X.toNat w.bytes, AbiClassify.mapM_range_some _ fun k hk => hb k (by omega), ?_⟩
  have hX' : X.toNat % 2 ^ w.n = v.toNat % 2 ^ w.n := by
    have := congrArg BitVec.toNat hX; simpa [Mx.low, BitVec.toNat_setWidth] using this
  apply BitVec.eq_of_toNat_eq
  simp only [Mx.ofBytes, Bridge.Flat.ofBytes, natOfBytes_leBytes, Val.zext, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, ← bits_n_eq, hX']

/-- **The stack arguments at the callee's first instruction**, after the
push of the return address, which is below them. -/
theorem CallState.stackParams {E : ECtx} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {ctl : List Open.Ctl}
    {m : Mx.FMem} {args : List Mx.Arg} {d : MachineData} (hst : CallState E h a stk ctl m args d)
    (hlo : 8 ≤ a.sp) (RA : BitVec 64) :
    ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
      StackParam (pushed d RA).dmem (a.sp + 8 * j) x.w (Val.zext x.w (a.regs x.reg)) := by
  intro j x hj
  have hsp8 : (d.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by rw [hst.rsp]; omega
  exact ((hst.stack j x hj).congr fun i hi => pushed_out _ _ hsp8 (.inr (by omega))).stackParam

/-! ## The entry of a variadic callee -/

theorem pushed_shape {E : ECtx} {d : MachineData} (v : BitVec 64) {A : Nat} (hsp : (d.regs.get64 .rsp).toNat = A + 8)
    (hlo : E.I.base.stackLo ≤ A) (hsh : MemShape E.I d.dmem) : MemShape E.I (pushed d v).dmem := by
  have : (d.regs.get64 .rsp).toNat < 2 ^ 64 := BitVec.isLt _
  refine ⟨fun x h1 h2 => ?_, fun x h1 h2 => pushed_isSome d v hsp (hsh.2.1 x h1 h2), ?_⟩
  · rw [pushed_out d v hsp (.inl (by omega))]; exact hsh.1 x h1 h2
  · rw [pushed_out d v hsp (.inr (by omega))]; exact hsh.2.2

theorem writeBytes_isSome' {f f' : Mx.FMem} {A : Nat} {ws : List (BitVec 8)} (h : Bridge.Flat.writeBytes f A ws = some f')
    {j : Nat} (hj : (f j).isSome) : (f' j).isSome := by
  rw [writeBytes_isSome h j]; exact hj

theorem _root_.VerifiedCC.Backend.X64.Mx.Act.reserved_withVa {a : Mx.Act} (h0 : a.vaOut = 0) (n x : Nat) :
    ({ a with vaOut := n } : Mx.Act).reserved x =
      (a.reserved x && !(decide (Bridge.Flat.frameBase a.sp ≤ x ∧ x < Bridge.Flat.frameBase a.sp + n))) := by
  have h1 : a.inOut x = false := by simp [Mx.Act.inOut, h0]
  show (decide (a.sp ≤ x) && decide (x < a.base) && !a.inSlot x && !a.inDyn x && !a.inVa x &&
      !decide (Bridge.Flat.frameBase a.sp ≤ x ∧ x < Bridge.Flat.frameBase a.sp + n)) =
    ((decide (a.sp ≤ x) && decide (x < a.base) && !a.inSlot x && !a.inDyn x && !a.inVa x && !a.inOut x) &&
      !decide (Bridge.Flat.frameBase a.sp ≤ x ∧ x < Bridge.Flat.frameBase a.sp + n))
  rw [h1, Bool.not_false, Bool.and_true]

/-- Outside the overflow area, the caller suspended at a variadic call
reserves what it reserves at the call. -/
theorem accReserved_withVa {FL : Bridge.FlatLayout} {c a : Mx.Act} {stk : List Mx.Frame}
    {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {t : Mx.Term} (h0 : a.vaOut = 0) {n x : Nat}
    (hx : ¬ (Bridge.Flat.frameBase a.sp ≤ x ∧ x < Bridge.Flat.frameBase a.sp + n)) :
    Mx.accReserved FL c (.internal { a with vaOut := n } ret is t :: stk) x =
      Mx.accReserved FL c (.internal a ret is t :: stk) x := by
  unfold Mx.accReserved Mx.stkReserved Mx.pendSps
  rw [Mx.Act.reserved_withVa h0, decide_eq_false hx, Bool.not_false, Bool.and_true]

/-- **The entry of a variadic callee, run to its body**: after the push
of `RA` at a call of a variadic function of the units from a caller with
an outgoing area (`callsOut`), the prologue (`entry_reach`) runs to the
entry block's first instruction, which matches the source's call
(`hstep`), whose variadic entry (`Cfg.AVaEntry`) is chosen there: the
register save area's bytes the spill left (`VaImage`), the overflow
area's those the caller's `stackArgs` stored at its `rsp`. -/
theorem entry_va {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hN : SlotsNodup E) {d : MachineData}
    {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {k : Nat} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {t : Mx.Term}
    {u : Nat} {un : Mx.Unit} {fn : Mx.Func} {fr : Bridge.FrameLayout} {b' : Mx.Block} {args : List Mx.Arg}
    {RA : BitVec 64} {T : Int64} {s₀ : Mx.State} {gp fp o : Nat}
    (hhp : HeapOK E a stk h) (hst : CallState E h a stk ctl m args d) (hlo : E.I.base.stackLo + 8 ≤ a.sp)
    (hcs : CallSite a l k ret is t) (hRA : RA = contAddr E a l k)
    (hu : E.P[u]? = some un) (hfn : fn ∈ un.funcs) (hfr : E.FL.frame (Cfg.symOfRef u fn.name) = some fr)
    (hfit : E.FL.stackLo + fr.size ≤ Bridge.Flat.frameBase a.sp) (hb' : fn.block fn.entry = some b')
    (hva : fn.va = some (gp, fp, o))
    (hargs : Mx.argsFit fn.params fn.pflt (Mx.abiArgs a.regs (args.take fn.params.length)) = true)
    (hco : callsOut a.fn = true) (hlenI : (intArgs args).length ≤ maxArgs) (hlenS : (sseArgs args).length ≤ maxSse)
    (hT : T = E.addr (E.pl.entry u (un.funcs.idxOf fn)))
    (hstep : ∀ ρ m', Mx.ArgsIn fn.params (Mx.abiArgs a.regs (args.take fn.params.length)) ρ →
      Cfg.AVaEntry fr (Bridge.Flat.frameBase a.sp) (some (gp, fp, o))
        ((Mx.abiArgs a.regs args).drop fn.params.length) m m' →
      E.src.step s₀ none (.run (Mx.enter u fn fr (Bridge.Flat.frameBase a.sp) 0 ρ a.heap) b'.body b'.term
        (.internal { a with vaOut := (Cfg.avaSize (some (gp, fp, o))
          ((Mx.abiArgs a.regs args).drop fn.params.length)) } ret is t :: stk) m')) :
    (∃ s', Plus E.src s₀ [] s' ∧ Match E (.run ⟨pushed d RA, T⟩ ctl h) s') ∨
      EvI E.EM (Open.lts E.I) E.src (Match E) s₀ (.run ⟨pushed d RA, T⟩ ctl h) := by
  have hok := hst.rest.frameOK
  have hin := hok.frameIn
  have hB : Bridge.Flat.frameBase a.sp = a.sp := sp_aligned hok
  have hcap := hok.out_le_ra
  have hout : outAreaOf a.fn = 128 := by simp [outAreaOf, hco, Bridge.outAreaFor, Bridge.Flat.argWindow]
  have htop : a.base ≤ E.I.base.top := hin.2.2.1
  have hsp8 : (d.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by rw [hst.rsp]; omega
  have hI22 : (intArgs args).length ≤ 22 := hlenI
  have hS8 : (sseArgs args).length ≤ 8 := hlenS
  have hfr' : fr = frameOf fn (E.al fn) := Option.some.inj ((hfr.symm.trans (hC.frame u un fn hu hfn)))
  -- the layout
  have hts : fn.sig.params.map Sty.isFlt = (args.map (·.flt)).take fn.params.length := by
    have := argsFit_cls _ _ _ _ hargs
    rw [← List.map_take]; exact this
  obtain ⟨hplaces, hsize⟩ := va_layout (ρ := a.regs) hts hS8 (hC.vaFixed u un fn hu hfn _ hva)
  generalize hosz : Cfg.avaSize (some (gp, fp, o)) ((Mx.abiArgs a.regs args).drop fn.params.length) = osz at hsize hstep
  have hosz8 : osz ≤ 128 := by rw [hsize]; omega
  -- the callee's entry
  have hlow' : ∀ q ∈ (intArgs (args.take fn.params.length)).zip Backend.X64.argRegs,
      Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg) :=
    fun q hq => hst.low q (mem_zip_of_prefix (intArgs_take args _) _ hq)
  have hxlow' : ∀ q ∈ (sseArgs (args.take fn.params.length)).zip xmmRegs, xlo d q.2 = a.regs q.1.reg :=
    fun q hq => hst.xlow q (mem_zip_of_prefix (sseArgs_take args _) _ hq)
  have hdrop : ∀ (j : Nat) (x : Mx.Arg), ((intArgs (args.take fn.params.length)).drop Backend.X64.argRegs.length)[j]? = some x →
      ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x := by
    intro j x hj
    rw [List.getElem?_drop] at hj ⊢
    exact getElem?_of_prefix (intArgs_take args _) hj
  obtain ⟨ρ, hρ, hHO, hMA0, hE⟩ := entry_core hC hN hP.valid hst.shape hst.df hhp hst.agree hst.rsp hst.homes
    hst.rest hcs hRA hu hfn hfr hfit hb' hargs hlow' hxlow'
    (fun j x hj => hst.stackParams (by omega) RA j x (hdrop j x hj))
    (fun j x hj => hst.stackTop j x (hdrop j x hj)) hT (n := osz) (by rw [hout]; exact hosz8)
  generalize ha' : Mx.enter u fn fr (Bridge.Flat.frameBase a.sp) 0 ρ a.heap = a' at hHO hMA0 hE hstep
  have ha'b : a'.base = a.sp := by rw [← ha']; exact hB
  have ha'fn : a'.fn = fn := by rw [← ha']; rfl
  have hok' : FrameOK E a' := hE.2.2.2.2.2.2.2.2.frameOK
  obtain ⟨r, hr⟩ := va_some (f := fn) (a := E.al fn) (p := false) (by rw [hva]; rfl)
  have hr' : (fctx E a').fr.va = some r := by show (Frame.ofFunc a'.fn (E.al a'.fn)).va = some r; rw [ha'fn]; exact hr
  obtain ⟨r₂, hr₂, -, -, -, -, hrS, -, hr184, hSb⟩ := VaByte.range hok' (x := a'.base - r) ⟨r, hr', Nat.le_refl _, by
    show _ < _ + 176; omega⟩
  rw [ha'fn] at hrS hSb hr₂
  have e : r = r₂ := Option.some.inj (hr.symm.trans hr₂)
  subst e
  rw [ha'b] at hSb
  have hsz : fr.size = (Frame.ofFunc fn (E.al fn)).size := by rw [hfr']; rfl
  rw [hB] at hfit
  have hlo' := hC.stackLo
  generalize hA : a.sp - r = A
  have hAlo : E.I.base.stackLo ≤ A := by omega
  have hA176 : A + 176 + 8 ≤ a.sp := by omega
  -- the overflow area: the caller's stores at its `rsp`
  generalize hM0 : (pushed d RA).dmem = M0
  have hobS : ∀ i < osz, (byte M0 (a.sp + i)).isSome := fun i hi => by
    rw [← hM0]; exact pushed_isSome d RA hsp8 (hst.shape.2.1 _ (by omega) (by omega))
  generalize hob : (List.range osz).map (fun i => (byte M0 (a.sp + i)).getD 0) = ob
  have hobl : ob.length = osz := by rw [← hob]; simp
  have hobi : ∀ i < osz, ob[i]? = byte M0 (a.sp + i) := fun i hi => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hobS i hi)
    rw [← hob]; simp [List.getElem?_range hi, hv]
  have hmS : StackMapped E m := hMA0.mapped
  obtain ⟨m₁, hw0⟩ := Bridge.writeBytes_some (f := m) (a := a.sp) (ws := ob) fun i hi =>
    hmS _ (by omega) (by rw [hobl] at hi; omega)
  -- the mask: the callee's reserved bytes and its register save area
  have hRm : ∀ x, (Mx.accReserved E.FL a' (.internal { a with vaOut := osz } ret is t :: stk) x ||
      decide (A ≤ x ∧ x < A + 176)) = false →
      byte M0 x = m₁ x := by
    intro x hx
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
    rw [Bridge.writeBytes_eq hw0 x]
    split
    · next hx' => rw [hobl] at hx'; rw [hobi _ (by omega), Nat.add_sub_cancel' hx'.1]
    · next hx' =>
      rw [← hM0]
      refine hMA0 x ?_
      rw [← accReserved_withVa hhp.va0 (n := osz) (by rw [hB, ← hobl]; exact hx')]
      exact hx.1
  have hMA1 : MemAgree E h (fun x => Mx.accReserved E.FL a' (.internal { a with vaOut := osz } ret is t :: stk) x ||
      decide (A ≤ x ∧ x < A + 176)) M0 m₁ :=
    ⟨hRm, fun x h1 h2 => writeBytes_isSome' hw0 (hmS x h1 h2)⟩
  have hRa : ∀ x, (Mx.accReserved E.FL a' (.internal { a with vaOut := osz } ret is t :: stk) x ||
      decide (A ≤ x ∧ x < A + 176)) = false → a'.reserved x = false ∧ ¬ VaByte E a' x := by
    intro x hx
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
    refine ⟨hHO.res_false hx.1, ?_⟩
    rintro ⟨r', hr'', h1, h2⟩
    rw [hr'] at hr''; cases hr''
    exact hx.2 ⟨by omega, by have : C.vaRegSaveSize = 176 := rfl; omega⟩
  have hsh0 : MemShape E.I M0 := by rw [← hM0]; exact pushed_shape RA hsp8 (by omega) hst.shape
  rw [← hM0] at hMA1 hsh0
  have hb'' : a'.fn.block a'.fn.entry = some b' := by rw [ha'fn]; exact hb'
  obtain ⟨N, hreach⟩ := entry_reach hP hC.termInv hC.paramsFit hRa hMA1 hsh0 hb'' hE
  refine evI_of_oreach_fin (fun h => ECtx.quiet h) ?_ hreach
  rintro t2 ⟨hbody, hdf2, hMA2, hVI⟩
  have hVI := hVI r hr'
  rw [ha'b, hA] at hVI
  -- the register save area: the spill's bytes
  generalize hrb : (List.range 176).map (fun i => (byte t2.data.dmem (A + i)).getD 0) = rb
  have hrbl : rb.length = 176 := by rw [← hrb]; simp
  have hrbi : ∀ i < 176, rb[i]? = byte t2.data.dmem (A + i) := fun i hi => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hVI.2.2 i hi)
    rw [← hrb]; simp [List.getElem?_range hi, hv]
  obtain ⟨mA, hw1⟩ := Bridge.writeBytes_some (f := m) (a := A) (ws := rb) fun i hi =>
    hmS _ (by omega) (by rw [hrbl] at hi; omega)
  obtain ⟨m₂, hw2⟩ := Bridge.writeBytes_some (f := mA) (a := a.sp) (ws := ob) fun i hi =>
    writeBytes_isSome' hw1 (hmS _ (by omega) (by rw [hobl] at hi; omega))
  have hent : Cfg.AVaEntry fr (Bridge.Flat.frameBase a.sp) (some (gp, fp, o))
      ((Mx.abiArgs a.regs args).drop fn.params.length) m m₂ := by
    refine .va (r := r) (rb := rb) (ob := ob) (by rw [hfr']; exact hr) hrbl (by rw [hobl, hosz]) ?_
      (by rw [hB, hA]; exact hw1) (by rw [hB]; exact hw2)
    rw [hplaces]
    refine va_slots (gv := d.regs.get64) (xv := xlo d) hS8 hst.low hst.xlow ?_ ?_ ?_
    · intro i R hR i' hi'
      have hi6 : i < 6 := by
        have := (List.getElem?_eq_some_iff.mp hR).1; simpa [Backend.X64.argRegs] using this
      have := hVI.1 i R hR i' hi'
      rw [pushed_reg _ _ (argRegs_ne_rsp' (List.mem_of_getElem? hR))] at this
      rw [hrbi _ (by omega), ← Nat.add_assoc, this]
      simp [bytesOf, List.getElem?_range hi']
    · intro j x hx i' hi'
      have hj8 : j < 8 := by
        have := (List.getElem?_eq_some_iff.mp hx).1; simpa [xmmRegs] using this
      have := hVI.2.1 j x hx i' hi'
      rw [hrbi _ (by omega), show A + (48 + 16 * j + i') = A + 48 + 16 * j + i' by omega, this]
      simp [bytesOf, List.getElem?_range hi']
      rfl
    · intro j y hj
      obtain ⟨X, hX1, hX2⟩ := hst.stack j y hj
      refine ⟨X, hX1, fun i' hi' => ?_⟩
      have hjl : j < (intArgs args).length - 6 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [Backend.X64.argRegs] using this
      have hlt : 8 * j + i' < osz := by rw [hsize]; omega
      rw [hobi _ hlt, ← hM0, ← Nat.add_assoc, pushed_out d RA hsp8 (.inr (by omega)), hX2 i' hi', extractLsb'_byte]
  have hs := hstep ρ m₂ hρ hent
  rw [ha'] at hs
  refine ⟨_, plus_one (L := E.src) hs, hHO, hdf2.trans (by rw [pushed_df]; exact hst.df),
    ⟨fun x hx => ?_, fun x h1 h2 => writeBytes_isSome' hw2 (writeBytes_isSome' hw1 (hmS x h1 h2))⟩,
    fn.entry, b', 0, by rw [ha'fn]; exact hb', (List.drop_zero).symm, rfl, Nat.zero_le _, .inl ?_⟩
  · rw [Bridge.writeBytes_eq hw2 x]
    by_cases hxA : A ≤ x ∧ x < A + 176
    · have hn : ¬(a.sp ≤ x ∧ x < a.sp + ob.length) := by rw [hobl]; omega
      have hp : A ≤ x ∧ x < A + rb.length := by rw [hrbl]; exact hxA
      rw [if_neg hn, Bridge.writeBytes_eq hw1 x, if_pos hp,
        hrbi _ (by omega), Nat.add_sub_cancel' hxA.1]
    · have := hMA2 x (by simp [hx, hxA])
      have hn : ¬(A ≤ x ∧ x < A + rb.length) := by rw [hrbl]; exact hxA
      rw [this, Bridge.writeBytes_eq hw0 x, Bridge.writeBytes_eq hw1 x, if_neg hn]
  · rw [ha'fn] at hbody; exact hbody

/-- A variadic callee's overflow area fits in the argument window
(`callArgsOk`'s bounds on the call's arguments). -/
theorem va_osz_le {E : ECtx} (hC : CallPlaced E) {u : Nat} {un : Mx.Unit} {fn : Mx.Func} {args : List Mx.Arg}
    {ρ : Mx.Regs} {gp fp o : Nat} (hu : E.P[u]? = some un) (hfn : fn ∈ un.funcs) (hva : fn.va = some (gp, fp, o))
    (hargs : Mx.argsFit fn.params fn.pflt (Mx.abiArgs ρ (args.take fn.params.length)) = true)
    (hlenI : (intArgs args).length ≤ maxArgs) (hlenS : (sseArgs args).length ≤ maxSse) :
    Cfg.avaSize (some (gp, fp, o)) ((Mx.abiArgs ρ args).drop fn.params.length) ≤ Bridge.Flat.argWindow := by
  have hts : fn.sig.params.map Sty.isFlt = (args.map (·.flt)).take fn.params.length := by
    have := argsFit_cls _ _ _ _ hargs
    rw [← List.map_take]; exact this
  have hI22 : (intArgs args).length ≤ 22 := hlenI
  obtain ⟨-, hsize⟩ := va_layout (ρ := ρ) hts hlenS (hC.vaFixed u un fn hu hfn _ hva)
  rw [hsize]; unfold Bridge.Flat.argWindow; omega

/-- **A direct call at its `call` instruction** (the arguments moved). -/
theorem ev_call_direct {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hX : ExtIntercepted E)
    (hN : SlotsNodup E) (hGB : GuardBig E) {t : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {f : SymRef} {args : List Mx.Arg} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {k jc : Nat}
    (hk : OInstrAt E.I ctl jc (.regular .W64 .W64 (.call (relTo (callLabel (E.opts a.unit) (E.fns a.unit) f)) false) false))
    (hc : E.I.base.exe.program[jc]? = some ⟨callRel (callLabel (E.opts a.unit) (E.fns a.unit) f), dirSize (callRel (callLabel (E.opts a.unit) (E.fns a.unit) f))⟩)
    (hpc : t.pc = E.I.base.exe.addrOf jc)
    (hcont : E.pl.cont a.unit (fidx E a) l k = jc + 1)
    (hcs : CallSite a l k ret is term) (hcall : CallIn E a.unit (.call f args ret))
    (hhp : HeapOK E a stk h) (hst : CallState E h a stk ctl m args t.data)
    (hfit : ∀ u fn, Mx.findDirect E.P a.unit f = some (u, fn) →
      Mx.argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (Mx.abiArgs a.regs args)) = true)
    (hco : f.internal = false → Mx.findDirect E.P a.unit f = none → callsOut a.fn = true)
    (hcv : ∀ u fn, Mx.findDirect E.P a.unit f = some (u, fn) → fn.va.isSome = true → callsOut a.fn = true) :
    EvI E.EM (Open.lts E.I) E.src (Match E) (.run a (.call f args ret :: is) term stk m) (.run t ctl h) := by
  have hRA : (E.I.base.exe.addrOf jc + .ofNat (dirSize (callRel (callLabel (E.opts a.unit) (E.fns a.unit) f)))).toBitVec =
      contAddr E a l k := by
    unfold contAddr ECtx.addr; rw [hcont, ← addrOf_succ_eq hc]
  have hok := hst.rest.frameOK
  have hin := hok.frameIn
  have hB : Bridge.Flat.frameBase a.sp = a.sp := sp_aligned hok
  have htopsp : a.sp ≤ E.I.base.top := by have := hin.2.2.1; rw [hok.sp]; omega
  have henv := hst.rest.envForeign
  have hk0 := hk
  have hc0 := hc
  generalize hL : callLabel (E.opts a.unit) (E.fns a.unit) f = L at hk hc hRA
  have hex := hk.at_.exec
  rw [← addrOf_succ_eq hc] at hex
  simp only [] at hex
  by_cases hpf : a.sp < E.I.base.stackLo + 8
  · refine (ev_call_pushFault hP hC hGB hk hc rfl hpc hst.shape hst.rsp hin.1 hpf htopsp ?_).evI
    intro F hr ht hF
    exact jumpWp_callRel_none hex hr ht hF
  have hlo : E.I.base.stackLo + 8 ≤ a.sp := by omega
  obtain ⟨⟨old, hold⟩, hW⟩ := push_ok hP hst.rsp hst.shape hlo htopsp
  have hsp8 : (t.data.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by rw [hst.rsp]; omega
  generalize hRAd : (E.I.base.exe.addrOf jc + .ofNat (dirSize (callRel L))).toBitVec = RA at hRA
  have hw : ∀ (J : MachineState → Prop), J ⟨pushed t.data RA, @Kraken.label! E.I.base.exe.labels L⟩ →
      JumpWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) (E.I.base.exe.addrOf jc)
        ⟨callRel L, dirSize (callRel L)⟩ J t.data := by
    intro J hJ; rw [← hRAd] at hJ; exact jumpWp_callRel hex hold hW (push_av hP hst.rsp hlo htopsp) hJ
  rcases hfd : Mx.findDirect E.P a.unit f with _ | ⟨u, fn⟩
  · -- foreign: the import call's effect (`importCall_wp`)
    have hint := hC.noUndefInternal _ _ _ _ hcall hfd
    obtain ⟨-, pc0, haddr, hours, hnr, hw0⟩ := importCall_wp hX hcall hint hfd hk0 hc0 hold hW
      (push_av hP hst.rsp hlo htopsp)
    have e := addrOf_succ_eq hc
    dsimp only at e
    rw [← e, hRAd] at hw0
    refine evI_jumpAt (F := fun _ => False) hP.good hk0 hc0 rfl hpc (fun _ h => h.elim) hw0
      (fun h => ECtx.quiet h) ?_
    rintro t' rfl
    have hrsp' : ((pushed t.data RA).regs.get64 .rsp).toNat = a.sp - 8 := pushed_rsp _ _ hsp8
    obtain ⟨-, hlenS, hwd⟩ := callIn_args hP hcall
    obtain ⟨hargs, hal⟩ := hst.argsAt hlo hlenS hwd RA
    refine .inr (Ev.evI (ev_extAt (t := ⟨pushed t.data RA, pc0⟩) (ra := RA)
      (s' := .wait (.pending a ret is term :: stk) m a.sp a.heap)
      hX hours hnr haddr hargs hal ?_
      (by show (pushed t.data RA).df = false; rw [pushed_df]; exact hst.df)
      ?_ ?_ ?_ henv ?_ ?_))
    · show (((pushed t.data RA).regs.get64 .rsp).toNat + 8) % 16 = 0
      rw [hrsp', show a.sp - 8 + 8 = a.sp by omega, ← hB]; exact frameBase_mod16 _
    · show load64 (pushed t.data RA).dmem ((pushed t.data RA).regs.get64 .rsp).toNat = some RA
      rw [hrsp']; exact pushed_load _ _ hsp8
    · show _ ≤ ((pushed t.data RA).regs.get64 .rsp).toNat; rw [hrsp']; omega
    · show ((pushed t.data RA).regs.get64 .rsp).toNat + 8 ≤ _; rw [hrsp']; omega
    · have hwit : Abi.outWitness ({ data := pushed t.data RA, pc := pc0 } : MachineState).data E.I.base.top =
          min (a.sp + Bridge.Flat.argWindow) E.FL.top := by
        have h' : (pushed t.data RA).regs.rsp.toNat = a.sp - 8 := hrsp'
        have haw : Bridge.Flat.argWindow = Open.argWindow := rfl
        show min ((pushed t.data RA).regs.rsp.toNat + 8 + Open.argWindow) E.I.base.top = _
        rw [h', hC.top, haw, show a.sp - 8 + 8 = a.sp by omega]
      rw [hwit]; exact plus_one (L := E.src) (l := some _) (Mx.Step.callExt hint hfd)
    · exact pend_match hP.valid hC.stackLo hst.shape hhp hst.agree hst.rsp hlo hst.homes hst.rest hcs hRA (hco hint hfd)
  · -- internal
    refine evI_jumpAt (F := fun _ => False) hP.good hk hc rfl hpc (fun _ h => h.elim)
      (hw (fun t' => t' = ⟨pushed t.data RA, @Kraken.label! E.I.base.exe.labels L⟩) rfl) (fun h => ECtx.quiet h) ?_
    rintro t' rfl
    have hargs := hfit u fn hfd
    obtain ⟨un, hu, hfn, hlab⟩ := hC.direct _ _ _ _ hfd
    rw [hL] at hlab
    rw [Kraken.Labels.label!_of_label? hlab]
    have hfr := hC.frame u un fn hu hfn
    cases hva : fn.va with
    | some va =>
    obtain ⟨gp, fp, o⟩ := va
    have hargs' : Mx.argsFit fn.params fn.pflt (Mx.abiArgs a.regs (args.take fn.params.length)) = true := by
      have := hargs; rw [hva] at this; rw [abiArgs_take]; exact this
    obtain ⟨hlenI, hlenS, -⟩ := callIn_args hP hcall
    have hle := va_osz_le hC hu hfn hva hargs' hlenI hlenS
    by_cases hfits : E.FL.stackLo + (frameOf fn (E.al fn)).size ≤ Bridge.Flat.frameBase a.sp
    · obtain ⟨b', hb'⟩ := hC.entry u un fn hu hfn
      refine entry_va hP hC hN hhp hst hlo hcs hRA hu hfn hfr hfits hb' hva hargs' (hcv u fn hfd (by rw [hva]; rfl))
        hlenI hlenS rfl fun ρ m' hρ hent => ?_
      have := Mx.Step.callInt (P := E.P) (FL := E.FL) (O := E.O) (ret := ret) (is := is) (t := term) (stk := stk)
        (m := m) (m' := m') (ρ := ρ) (b := b') hfd hfr hargs hfits (by rw [hva]; exact hle) (by rw [hva]; exact hent) hb'
        (by rw [hva]; show Mx.ArgsIn _ ((Mx.abiArgs a.regs args).take _) ρ; rw [← abiArgs_take]; exact hρ)
      rw [hva] at this; exact this
    · refine .inl ⟨.fault, plus_one (L := E.src) (Mx.Step.callFault hfd hfr hargs (.inl (by omega))), ?_⟩
      show PFault E _ ctl
      refine pfault_match hst.rsp hlo htopsp hst.rest hu hfn ?_ rfl
      rw [hB, hC.stackLo, frameOf_size] at hfits; omega
    | none =>
    rw [hva, namedArgs_none] at hargs
    by_cases hfits : E.FL.stackLo + (frameOf fn (E.al fn)).size ≤ Bridge.Flat.frameBase a.sp
    · obtain ⟨b', hb'⟩ := hC.entry u un fn hu hfn
      obtain ⟨ρ, hρ, hm⟩ := entry_match hC hN hP.valid hst.shape hst.df hhp hst.agree hst.rsp hst.homes hst.rest hcs
        hRA hu hfn hfr hfits hb' hargs hst.low hst.xlow (hst.stackParams (by omega) _) hst.stackTop rfl hva
      have hstep := Mx.Step.callInt (P := E.P) (FL := E.FL) (O := E.O) (ret := ret) (is := is) (t := term) (stk := stk) (m := m) (m' := m)
        hfd hfr (by rw [hva, namedArgs_none]; exact hargs) hfits
        (by rw [hva]; exact Nat.zero_le _) (by rw [hva]; exact .plain) hb' (by rw [hva, namedArgs_none]; exact hρ)
      rw [hva, show Cfg.avaSize none ((Mx.abiArgs a.regs args).drop fn.params.length) = 0 from rfl,
        Mx.Act.with_vaOut_self hhp.va0] at hstep
      exact .inl ⟨_, plus_one (L := E.src) hstep, hm⟩
    · refine .inl ⟨.fault, plus_one (L := E.src) (Mx.Step.callFault hfd hfr
        (by rw [hva, namedArgs_none]; exact hargs) (.inl (by omega))), ?_⟩
      show PFault E _ ctl
      refine pfault_match hst.rsp hlo htopsp hst.rest hu hfn ?_ rfl
      rw [hB, hC.stackLo, frameOf_size] at hfits; omega

/-! ## Calls at body positions -/

theorem zip_snd_sublist {α β : Type _} : ∀ (xs : List α) (ys : List β), ((xs.zip ys).map (·.2)).Sublist ys
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by simpa [List.zip_cons_cons] using (zip_snd_sublist xs ys).cons_cons y

theorem argRegs_nodup : Backend.X64.argRegs.Nodup := by decide

/-- **The argument moves**, from a state where every argument's home
holds its value. -/
theorem seq_argMoves_at {E : ECtx} (hV : AlValid E) {a : Mx.Act} (hok : FrameOK E a) {d0 : MachineData}
    {args : List Mx.Arg} (hargs : ∀ x ∈ args, x.reg ∈ a.fn.vregs)
    (hhv : ∀ x ∈ args, HomeVal (fctx E a) d0 x.reg (a.regs x.reg))
    (hav : ∀ x ∈ args, HomeAv (fctx E a) (SpanAvoid E.X.volRanges) d0 x.reg) {pc : Int64} {Q : MachineData → Prop}
    (hS : Spans E.I.base pc (sized (argMoves (fctx E a) args)))
    (hQ : ∀ d, RegEffect d0 d Backend.X64.argRegs →
      (∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
        Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg)) → Q d) :
    SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q pc (sized (argMoves (fctx E a) args)) d0 := by
  rw [argMoves_eq] at hS ⊢
  have hsub : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs, q.2 ∈ Backend.X64.argRegs :=
    fun q hq => (List.of_mem_zip hq).2
  have hmem : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs, q.1 ∈ args :=
    fun q hq => (List.mem_filter.mp (List.of_mem_zip hq).1).1
  have hmap : ∀ r ∈ ((intArgs args).zip Backend.X64.argRegs).map (·.2), r ∈ Backend.X64.argRegs := by
    intro r hr; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr; exact hsub q hq
  refine seq_argMovesOf a.regs _ hS ?_ (fun q hq => argRegs_ne_rsp' (hsub q hq)) (fun q hq => ⟨?_, ?_⟩)
    (fun q hq => hav _ (hmem q hq)) fun d he hl => hQ d (he.widen hmap) hl
  · exact List.Nodup.sublist (zip_snd_sublist _ _) argRegs_nodup
  · exact hhv _ (hmem q hq)
  · exact homeOut_nonAlloc hV hok (hargs _ (hmem q hq)) fun r hr =>
      ⟨argRegs_ne_rsp' (hmap _ hr), fun h' => argRegs_not_allocatable h' (hmap _ hr)⟩

/-! ### The stack arguments -/

/-- The effect of the code before a call's `call`: registers outside
`rs`, the direction flag and the bytes outside the activation's outgoing
area kept; mapped bytes stay mapped. -/
structure StoreEffect (a : Mx.Act) (s d : MachineData) (rs : List Reg64) : Prop where
  regs : RegsKeep s d rs
  df : d.df = s.df
  out : ∀ y, (y < a.sp ∨ a.sp + outAreaOf a.fn ≤ y) → byte d.dmem y = byte s.dmem y
  isSome : ∀ y, (byte s.dmem y).isSome → (byte d.dmem y).isSome

theorem StoreEffect.ofReg {a : Mx.Act} {s d : MachineData} {rs : List Reg64} (h : RegEffect s d rs) :
    StoreEffect a s d rs :=
  ⟨h.regs, h.df, fun y _ => by rw [h.dmem], fun y hy => by rw [h.dmem]; exact hy⟩

theorem StoreEffect.comp {a : Mx.Act} {s d e : MachineData} {rs₁ rs₂ rs : List Reg64} (h₁ : StoreEffect a s d rs₁)
    (h₂ : StoreEffect a d e rs₂) (hs₁ : ∀ r ∈ rs₁, r ∈ rs) (hs₂ : ∀ r ∈ rs₂, r ∈ rs) : StoreEffect a s e rs :=
  ⟨(h₁.regs.mono hs₁).trans (h₂.regs.mono hs₂), h₂.df.trans h₁.df, fun y hy => (h₂.out y hy).trans (h₁.out y hy),
    fun y hy => h₂.isSome y (h₁.isSome y hy)⟩

/-- The homes survive the code before a call: they lie above the
outgoing area, in registers it keeps. -/
theorem homeVal_of_store {E : ECtx} (hV : AlValid E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl) {d : MachineData}
    {rs : List Reg64} (he : StoreEffect a s.data d rs) (hrs : ∀ r ∈ rs, r ≠ .rsp ∧ r ∉ allocatable)
    {v : Mx.VReg} (hv : v ∈ a.fn.vregs) : HomeVal (fctx E a) d v (a.regs v) := by
  have hok := hbody.2.2.2.frameOK
  have hh := actHomes_congr_window hV hok (ρ' := d.regs.get64) (M' := d.dmem) (fun y hy => he.out y (.inr hy))
    (fun r hr => he.regs r fun h' => (hrs r h').2 hr) hbody.2.2.1
  rw [homeVal_iff, he.regs .rsp (fun h' => (hrs _ h').1 rfl), hbody.2.1]; exact hh v hv

/-- The homes' accesses after the code before a call avoid the volatile
ranges: `rsp` is the activation's. -/
theorem homeAv_of_store {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl) {d : MachineData}
    {rs : List Reg64} (he : StoreEffect a s.data d rs) (hrs : ∀ r ∈ rs, r ≠ .rsp ∧ r ∉ allocatable)
    {v : Mx.VReg} (hv : v ∈ a.fn.vregs) : HomeAv (fctx E a) (SpanAvoid E.X.volRanges) d v :=
  homeAv_at hP hbody.2.2.2.frameOK hbody.2.2.2.frameOK.frameIn
    (by rw [he.regs .rsp (fun h' => (hrs _ h').1 rfl), hbody.2.1]) hv

/-- The stack stores of the argument/slot pairs `ps`. -/
def stackArgsOf (c : FCtx) (ps : List (Mx.Arg × Nat)) : Code :=
  ps.flatMap fun (a, j) => c.ldV .rax a.reg ++ argExt a .rax ++ stRsp (8 * j) .rax

theorem stackArgs_eq (c : FCtx) (args : List Mx.Arg) :
    stackArgs c args = stackArgsOf c (((intArgs args).drop Backend.X64.argRegs.length).zipIdx) := rfl

theorem rax_r11_ok : ∀ r ∈ [Reg64.rax, Reg64.r11], r ≠ .rsp ∧ r ∉ allocatable := by
  intro r hr; simp at hr; rcases hr with rfl | rfl <;> exact ⟨by simp, by simp [allocatable]⟩

/-- **The stack stores**: each argument's value, extended, in its slot of
the outgoing area; the rest of memory as it was. -/
theorem seq_stackArgsOf {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl)
    (hshape : MemShape E.I s.data.dmem) {Q : MachineData → Prop} :
    ∀ (ps : List (Mx.Arg × Nat)) {pc : Int64} {d0 : MachineData},
      Spans E.I.base pc (sized (stackArgsOf (fctx E a) ps)) → (ps.map (·.2)).Nodup →
      (∀ q ∈ ps, q.1.reg ∈ a.fn.vregs ∧ 8 * q.2 + 8 ≤ outAreaOf a.fn) →
      StoreEffect a s.data d0 [.rax, .r11] →
      (∀ d, StoreEffect a s.data d [.rax, .r11] →
        (∀ y, (∀ q ∈ ps, y < a.sp + 8 * q.2 ∨ a.sp + 8 * q.2 + 8 ≤ y) → byte d.dmem y = byte d0.dmem y) →
        (∀ q ∈ ps, SlotHolds d.dmem (a.sp + 8 * q.2) q.1.w (a.regs q.1.reg)) → Q d) →
      SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q pc (sized (stackArgsOf (fctx E a) ps)) d0
  | [], _, d0, _, _, _, he0, hQ => SeqWpA.nil (hQ d0 he0 (fun _ _ => rfl) (fun _ h => absurd h List.not_mem_nil))
  | (x, j) :: ps, pc, d0, hS, hnd, hq, he0, hQ => by
    have hok := hbody.2.2.2.frameOK
    have hin := hok.frameIn
    have hra := hok.out_le_ra
    simp only [stackArgsOf, List.flatMap_cons] at hS ⊢
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hxv, hxj⟩ := hq (x, j) (List.mem_cons_self ..)
    have hsp0 : (d0.regs.get64 .rsp).toNat = a.sp := by
      rw [he0.regs .rsp (by simp), hbody.2.1]
    refine seq_thenA (P := fun d => StoreEffect a s.data d [.rax, .r11] ∧
        (∀ y, (y < a.sp + 8 * j ∨ a.sp + 8 * j + 8 ≤ y) → byte d.dmem y = byte d0.dmem y) ∧
        SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg)) hS
      (fun {Q'} hS1 hQ' => ?_) (fun d ⟨hd1, hd2, hd3⟩ hS2 => ?_)
    · refine seq_thenA (P := fun d => RegEffect d0 d [.rax] ∧ Mx.low x.w (d.regs.get64 .rax) = Mx.low x.w (a.regs x.reg))
        hS1 (fun {Q''} hS1' hQ'' => ?_) (fun d ⟨hd1, hd2⟩ hS2 => ?_)
      · refine seq_thenA (P := fun d => RegEffect d0 d [.rax] ∧ d.regs.get64 .rax = a.regs x.reg) hS1'
          (fun {Q3} hS1'' hQ3 => seq_ldV'A hS1'' (by decide)
            (homeVal_of_store hP.valid hbody he0 rax_r11_ok hxv) (homeAv_of_store hP hbody he0 rax_r11_ok hxv)
            (fun d h1 h2 => hQ3 d ⟨h1, h2⟩)) ?_
        rintro d ⟨he, hd⟩ hS2
        exact seq_argExtA hS2 fun d' he' hd' => hQ'' d' ⟨he.comp he' (by simp) (by simp), by rw [hd', hd]⟩
      · have hsp : (d.regs.get64 .rsp).toNat = a.sp := by rw [hd1.regs .rsp (by simp), hsp0]
        have hA : a.sp + 8 * j + 8 ≤ 2 ^ 64 := by have := hin.2.2.2; have := hin.2.2.1; omega
        have hsome : ∀ y, E.I.base.stackLo ≤ y → y < E.I.base.top → (byte d.dmem y).isSome := fun y h1 h2 => by
          rw [hd1.dmem]; exact he0.isSome y (hshape.2.1 y h1 h2)
        obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp (readBytes_isSome (m := byte d.dmem)
          (a := (d.regs.get64 .rsp).toNat + 8 * j) (n := 8) fun i hi => hsome _ (by rw [hsp]; have := hin.1; omega)
            (by rw [hsp]; have := hin.2.2.1; omega))
        refine seq_stRspA hS2 (by decide) hold (fun y h1 h2 => hP.stackRW y (by rw [hsp] at h1; have := hin.1; omega)
          (by rw [hsp] at h2; have := hin.2.2.1; omega))
          (by rw [hsp]; exact natAv_stack hP (by have := hin.1; omega) (by have := hin.2.2.1; omega)) fun r hr => ?_
        rw [hsp]
        refine hQ' _ ?_
        have hrk : ∀ R, R ≠ .r11 → r.get64 R = d.regs.get64 R := by
          intro R hR; rcases hr with rfl | rfl
          · rfl
          · exact get64_set64_other _ hR _
        refine ⟨⟨fun R hR => ?_, by rw [hd1.df, he0.df], fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_, ?_⟩
        · show r.get64 R = _
          rw [hrk R (fun h' => hR (by simp [h'])), hd1.regs R (fun h' => hR (by simp at h'; simp [h'])),
            he0.regs R hR]
        · show byte (Mem.storeInt _ _ _ _) y = _
          rw [byte_storeInt8_out _ _ hA (by omega), hd1.dmem, he0.out y hy]
        · exact byte_storeInt8_isSome _ _ hA (by rw [hd1.dmem]; exact he0.isSome y hy)
        · show byte (Mem.storeInt _ _ _ _) y = _
          rw [byte_storeInt8_out _ _ hA hy, hd1.dmem]
        · exact slotHolds_store _ _ hA hd2
    · refine seq_stackArgsOf hP hbody hshape ps hS2 hnd.2 (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) hd1
        fun e he hout hslots => hQ e he (fun y hy => ?_) fun q hq' => ?_
      · rw [hout y fun q hq' => hy q (List.mem_cons_of_mem _ hq')]
        exact hd2 y (hy (x, j) (List.mem_cons_self ..))
      · rcases List.mem_cons.mp hq' with rfl | hq'
        · refine hd3.congr fun i hi => hout _ fun q hq'' => ?_
          have hne : q.2 ≠ j := fun h' => by
            have hm : q.2 ∈ ps.map (·.2) := List.mem_map_of_mem hq''
            rw [h'] at hm; exact hnd.1 hm
          rcases Nat.lt_or_gt_of_ne hne with h' | h'
          · exact .inr (by omega)
          · exact .inl (by omega)
        · exact hslots q hq'

/-- **The stack stores at a body position**: the INTEGER argument at
zero-based index `6 + j` of `intArgs` (not of the whole argument list)
in the eightbyte at `sp + 8 j`; memory changes only in the outgoing area. -/
theorem seq_stackArgs_body {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl)
    (hshape : MemShape E.I s.data.dmem) {args : List Mx.Arg} (hargs : ∀ x ∈ args, x.reg ∈ a.fn.vregs)
    (hlen : (intArgs args).length ≤ maxArgs)
    (hco : Backend.X64.argRegs.length < (intArgs args).length → callsOut a.fn = true)
    {pc : Int64} {Q : MachineData → Prop}
    (hS : Spans E.I.base pc (sized (stackArgs (fctx E a) args)))
    (hQ : ∀ d, StoreEffect a s.data d [.rax, .r11] →
      (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
        SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg)) → Q d) :
    SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q pc (sized (stackArgs (fctx E a) args)) s.data := by
  rw [stackArgs_eq] at hS ⊢
  have hmz : ∀ {x : Mx.Arg} {j : Nat}, (x, j) ∈ ((intArgs args).drop Backend.X64.argRegs.length).zipIdx →
      ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x := fun h => by
    simpa using List.mem_zipIdx_iff_getElem?.mp h
  refine seq_stackArgsOf hP hbody hshape _ hS ?_ (fun q hq => ?_) (StoreEffect.ofReg RegEffect.rfl')
    fun d he _ hsl => hQ d he fun j x hj => hsl (x, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hj))
  · rw [show (((intArgs args).drop Backend.X64.argRegs.length).zipIdx.map (·.2)) =
      List.range ((intArgs args).drop Backend.X64.argRegs.length).length by
        simp [List.zipIdx_map_snd]; exact List.range_eq_range'.symm]
    exact List.nodup_range
  · obtain ⟨x, j⟩ := q
    have hj := hmz hq
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    have hxm : x ∈ args := (List.mem_filter.mp (List.mem_of_mem_drop (List.mem_of_getElem? hj))).1
    refine ⟨hargs x hxm, ?_⟩
    have h6 : Backend.X64.argRegs.length < (intArgs args).length := by simp at hjl; omega
    rw [outAreaOf_of_callsOut (hco h6)]
    have : maxArgs = Backend.X64.argRegs.length + 16 := rfl
    simp at hjl; show 8 * j + 8 ≤ 128; omega

/-- **The SSE argument moves and `%al`**, from a state `d` the code
before them reached (`he`): each SSE argument's vector register holds
its value, `rax` the number of SSE arguments modulo 256 (the exact
count under `callArgsOk`); `rax` the only
general-purpose register written, memory kept. -/
theorem seq_sseAl {E : ECtx} (hP : Placed E) {s : MachineState} {a : Mx.Act} {l : IR.Label} {k : Nat}
    {stk : List Mx.Frame} {ctl : List Open.Ctl} (hbody : BodyAt E s a l k stk ctl) {args : List Mx.Arg}
    (hargs : ∀ x ∈ args, x.reg ∈ a.fn.vregs) {rs : List Reg64} (hrs : ∀ r ∈ rs, r ≠ .rsp ∧ r ∉ allocatable)
    {d : MachineData} (he : StoreEffect a s.data d rs) {pc : Int64} {Q : MachineData → Prop}
    (hS : Spans E.I.base pc (sized (sseMoves (fctx E a) args ++ [alSet (sseArgs args).length])))
    (hQ : ∀ e, RegsKeep d e [.rax] → e.dmem = d.dmem → e.df = d.df →
      (∀ q ∈ (sseArgs args).zip xmmRegs, xlo e q.2 = a.regs q.1.reg) →
      e.regs.get64 .rax = BitVec.ofNat 64 ((sseArgs args).length % 256) → Q e) :
    SeqWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) Q pc
      (sized (sseMoves (fctx E a) args ++ [alSet (sseArgs args).length])) d := by
  have hok := hbody.2.2.2.frameOK
  have hmem : ∀ q ∈ (sseArgs args).zip xmmRegs, q.1 ∈ args :=
    fun q hq => (List.mem_filter.mp (List.of_mem_zip hq).1).1
  have hxm : ∀ q ∈ (sseArgs args).zip xmmRegs, q.2 ∈ xmmRegs := fun q hq => (List.of_mem_zip hq).2
  refine seq_thenA (P := fun e => RegsKeep d e [.rax] ∧ e.dmem = d.dmem ∧ e.df = d.df ∧
      ∀ q ∈ (sseArgs args).zip xmmRegs, xlo e q.2 = a.regs q.1.reg) hS (fun {Q'} hS1 hQ' => ?_)
    fun e ⟨he1, he2, he3, he4⟩ hS2 => seq_alSetA hS2 fun e' he' hal =>
      hQ e' (he1.trans he'.regs) (he'.dmem.trans he2) (he'.df.trans he3)
        (fun q hq => by rw [xlo_of_zkeep he'.zmms (hxm q hq)]; exact he4 q hq) hal
  rw [sseMoves_eq] at hS1 ⊢
  exact seq_sseMovesOf a.regs _ hS1 (List.Nodup.sublist (zip_snd_sublist _ _) xmmRegs_nodup) hxm
    (fun q hq => ⟨homeVal_of_store hP.valid hbody he hrs (hargs _ (hmem q hq)),
      homeOut_nonAlloc hP.valid hok (hargs _ (hmem q hq)) fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact ⟨by simp, by simp [allocatable]⟩⟩)
    (fun q hq => homeAv_of_store hP hbody he hrs (hargs _ (hmem q hq)))
    fun e h1 h2 h3 _ h5 => hQ' e ⟨h1, h2, h3, h5⟩

/-- The state at the call instruction, from the code before it: registers
`rs` and the outgoing area changed. -/
theorem callState_of {E : ECtx} (hV : AlValid E) {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act}
    {l : IR.Label} {k : Nat} {stk : List Mx.Frame} {m : Mx.FMem} {args : List Mx.Arg} {d : MachineData}
    {rs : List Reg64} (hrs : ∀ r ∈ rs, r ≠ .rsp ∧ r ∉ allocatable)
    (hi : OInv E.I (.run s ctl h)) (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hbody : BodyAt E s a l k stk ctl) (he : StoreEffect a s.data d rs)
    (hlen : (intArgs args).length ≤ maxArgs)
    (hco : Backend.X64.argRegs.length < (intArgs args).length → callsOut a.fn = true)
    (hlow : ∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
      Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg))
    (hxlow : ∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = a.regs q.1.reg)
    (hstk : ∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
      SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg))
    (hal : d.regs.get64 .rax = BitVec.ofNat 64 ((sseArgs args).length % 256)) :
    CallState E h a stk ctl m args d := by
  obtain ⟨-, hsp, hhomes, hrest⟩ := hbody
  have hok := hrest.frameOK
  have hin := hok.frameIn
  have hra := hok.out_le_ra
  have hreg : ∀ r ∈ allocatable, d.regs.get64 r = s.data.regs.get64 r := fun r hr => he.regs r fun h' => (hrs _ h').2 hr
  have hsh := hi.1
  refine ⟨by rw [he.regs .rsp fun h' => (hrs _ h').1 rfl]; exact hsp, ⟨fun x h1 h2 => ?_, fun x h1 h2 => ?_, ?_⟩,
    by rw [he.df]; exact hdf, ⟨fun x hx => ?_, hMA.mapped⟩,
    actHomes_congr_window hV hok (fun y hy => he.out y (.inr hy)) hreg hhomes,
    hrest.step hV (fun y hy => he.out y (.inr (by omega)))
      (fun y hy => he.out y (.inr (hy.above_window hok))) (fun r hr _ => hreg r hr), hlow, hxlow, hstk, hal,
    fun j x hj => stack_window hok (hco (by have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega))
      hlen hj⟩
  · rw [he.out x (.inl (by have := hin.1; omega))]; exact hsh.1 x h1 h2
  · exact he.isSome x (hsh.2.1 x h1 h2)
  · rw [he.out _ (.inr (by have := hin.2.2.1; have := hin.2.2.2; omega))]; exact hsh.2.2
  · have hr : a.reserved x = false := hhp.res_false hx
    have hnw : x < a.sp ∨ a.sp + outAreaOf a.fn ≤ x := by
      rcases Nat.lt_or_ge x a.sp with h1 | h1
      · exact .inl h1
      rcases Nat.lt_or_ge x (a.sp + outAreaOf a.fn) with h2 | h2
      · have := reserved_of_window hok hhp.va0 h1 h2; rw [hr] at this; cases this
      · exact .inr h2
    rw [he.out x hnw]; exact hMA x hx

theorem drop_succ_of {α : Type _} {xs : List α} {k : Nat} {x : α} {rest : List α} (h : xs.drop k = x :: rest) :
    xs.drop (k + 1) = rest := by
  rw [← List.drop_drop, h]; rfl

/-- **A direct call at its body position.** -/
theorem simAt_call_body {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hX : ExtIntercepted E)
    (hN : SlotsNodup E) (hGB : GuardBig E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {f : SymRef} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hi : OInv E.I (.run s ctl h)) (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hcode : b.body.drop k = .call f args ret :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) :
    SimAtI E (.run s ctl h) (.run a (.call f args ret :: is) term stk m) := by
  have hrest := hbody.2.2.2
  have hok := hrest.frameOK
  obtain ⟨⟨un, hu, hfm⟩, -, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  have hk : b.body[k]? = some (.call f args ret) := getElem?_of_drop hcode
  have hcs : CallSite a l k ret is term := ⟨b, hb, (drop_succ_of hcode).symm, hterm, .inl ⟨f, args, hk⟩⟩
  have hcall : CallIn E a.unit (.call f args ret) := ⟨un, a.fn, l, b, k, hu, hfm, hb, hk⟩
  by_cases hbad : ∃ u fn, Mx.findDirect E.P a.unit f = some (u, fn) ∧
      Mx.argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (Mx.abiArgs a.regs args)) = false
  · obtain ⟨u, fn, hfd, hfit⟩ := hbad
    exact SimAt.toI <| simAt_wrong_step (Mx.Step.callBad hfd hfit)
  by_cases hvb : ∃ u fn, Mx.findDirect E.P a.unit f = some (u, fn) ∧ fn.va.isSome = true ∧ a.fn.callsVa = false
  · obtain ⟨u, fn, hfd, hv, hcv⟩ := hvb
    exact SimAt.toI <| simAt_wrong_step (Mx.Step.callVaBad hfd hv hcv)
  have hcv : ∀ u fn, Mx.findDirect E.P a.unit f = some (u, fn) → fn.va.isSome = true → callsOut a.fn = true :=
    fun u fn hfd hv => by
      have : a.fn.callsVa = true := by
        cases h' : a.fn.callsVa
        · exact absurd ⟨u, fn, hfd, hv, h'⟩ hvb
        · rfl
      simp [callsOut, this]
  have hfit : ∀ u fn, Mx.findDirect E.P a.unit f = some (u, fn) →
      Mx.argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (Mx.abiArgs a.regs args)) = true :=
    fun u fn hfd => by
      cases h' : Mx.argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (Mx.abiArgs a.regs args)) <;> simp_all
  obtain ⟨hlenX, -, -⟩ := callIn_args hP hcall
  have hco6 : Backend.X64.argRegs.length < (intArgs args).length → callsOut a.fn = true := by
    intro h6
    rcases hfd : Mx.findDirect E.P a.unit f with _ | ⟨u, fn⟩
    · exact callsOut_call hb hk (hC.noUndefInternal _ _ _ _ hcall hfd)
        (findDirect_none_ne hrest.frameOK.1 hfd)
    · obtain ⟨un', hu', hfn', -⟩ := hC.direct _ _ _ _ hfd
      have hle : (intArgs args).length ≤ args.length := List.length_filter_le _ _
      exact callsOut_many hb hk (by simp only [Backend.X64.argRegs, List.length_cons, List.length_nil] at h6; omega)
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcfr : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  have hco : c.o = E.opts a.unit := by rw [← hcdef]; rfl
  have hcf : c.fns = E.fns a.unit := by rw [← hcdef]; rfl
  have hsplit : sized (c.bodyFrom l k (b.body.drop k) ++ (c.term (2 * (blocksBefore l a.fn.blocks).length) b.term).1 ++ post) =
      sized (stackArgs (fctx E a) args ++ argMoves (fctx E a) args ++
        (sseMoves (fctx E a) args ++ [alSet (sseArgs args).length])) ++
        ⟨callRel (callLabel (E.opts a.unit) (E.fns a.unit) f), dirSize (callRel (callLabel (E.opts a.unit) (E.fns a.unit) f))⟩ ::
        sized (callRet c.toFCtx (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret) ++ c.bodyFrom l (k + 1) is ++
          (c.term (2 * (blocksBefore l a.fn.blocks).length) b.term).1 ++ post) := by
    rw [hcode, bodyFrom_cons, instr_call c l k]
    simp only [callPre, hcfr, hco, hcf, sized_append, List.append_assoc]
    rfl
  rw [hsplit] at hpl hrun
  have hvr : ∀ x ∈ args, x.reg ∈ a.fn.vregs := fun x hx =>
    vregs_of_block hb (List.mem_of_getElem? hk) (by simp [Mx.Instr.vregs]; exact .inl ⟨x, hx, rfl⟩)
  have hS := spans_of_allI hP.good (AllI.append (AllI.append (allI_stackArgs _ _) (allI_argMoves _ _))
    ((allI_sseMoves _ _).append (allI_alSet _))) hpl.append.1 hrun.append.1
  have hrax : Reg64.rax ∉ Backend.X64.argRegs := by simp [Backend.X64.argRegs]
  have hrs : ∀ r ∈ Backend.X64.argRegs ++ [.rax, .r11], r ≠ .rsp ∧ r ∉ allocatable := fun r hr' => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with hr' | rfl | rfl
    · exact ⟨argRegs_ne_rsp' hr', fun h' => argRegs_not_allocatable h' hr'⟩
    · exact ⟨by simp, by simp [allocatable]⟩
    · exact ⟨by simp, by simp [allocatable]⟩
  refine simAt_seqCall hP rfl hpl hrun hbody.1
    (Q := fun d => StoreEffect a s.data d (Backend.X64.argRegs ++ [.rax, .r11]) ∧
      (∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
        Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg)) ∧
      (∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = a.regs q.1.reg) ∧
      (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
        SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg)) ∧
      d.regs.get64 .rax = BitVec.ofNat 64 ((sseArgs args).length % 256))
    (seq_thenA (P := fun d => StoreEffect a s.data d (Backend.X64.argRegs ++ [.rax, .r11]) ∧
        (∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
          Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg)) ∧
        (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
          SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg))) hS
      (fun hS0 hQ0 => seq_thenA (P := fun d => StoreEffect a s.data d [.rax, .r11] ∧
          (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
            SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg))) hS0
        (fun hS1 hQ1 => seq_stackArgs_body hP hbody hi.1 hvr hlenX hco6 hS1 fun d he hsl => hQ1 d ⟨he, hsl⟩)
        fun d ⟨he, hsl⟩ hS2 => seq_argMoves_at hP.valid hrest.frameOK hvr
          (fun x hx => homeVal_of_store hP.valid hbody he rax_r11_ok (hvr x hx))
          (fun x hx => homeAv_of_store hP hbody he rax_r11_ok (hvr x hx)) hS2
          fun d' he' hl => hQ0 d' ⟨he.comp (StoreEffect.ofReg he') (fun r hr => List.mem_append_right _ hr)
            (fun r hr => List.mem_append_left _ hr), hl, fun j x hj => by rw [he'.dmem]; exact hsl j x hj⟩)
      fun d ⟨he, hl, hsl⟩ hS2 => seq_sseAl hP hbody hvr hrs he hS2
        fun e h1 h2 h3 hx hal => ⟨he.comp ⟨h1, h3, fun y _ => by rw [h2], fun y hy => by rw [h2]; exact hy⟩
            (fun r hr => hr) (by simp), fun q hq => by
          rw [h1 q.2 (fun h' => hrax (by rw [← (List.mem_singleton.mp h')]; exact (List.of_mem_zip hq).2))]
          exact hl q hq, hx, fun j x hj => by rw [h2]; exact hsl j x hj, hal⟩) ?_
  rintro t hk' hc' htpc ⟨he, hl, hx, hsl, hal⟩
  refine ev_call_direct hP hC hX hN hGB hk' hc' htpc ?_ hcs hcall hhp
    (callState_of hP.valid hrs hi hhp hdf hMA hbody he hlenX hco6 hl hx hsl hal) hfit
    (fun hint hfd => callsOut_call hb hk hint (findDirect_none_ne hbody.2.2.2.frameOK.1 hfd)) hcv
  -- the return address
  have hpre : (callPre (ectxOf E a.unit (fidx E a) a.fn) l k (.call f args ret)).length =
      (sized (stackArgs (fctx E a) args ++ argMoves (fctx E a) args ++
        (sseMoves (fctx E a) args ++ [alSet (sseArgs args).length]))).length + 1 := by
    rw [hcdef]; simp only [callPre, hcfr, sized_length, List.length_append, List.length_singleton, List.length_cons,
      List.length_nil]
    omega
  rw [hP.cont _ _ _ _ _ _ _ _ hu hf hb hk, hpre, Nat.add_assoc]

/-- **An indirect call at its `call` instruction** (the arguments moved,
the target in `r10`). -/
theorem ev_call_indirect {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hX : ExtIntercepted E)
    (hN : SlotsNodup E) (hGB : GuardBig E) {t : MachineState} {ctl : List Open.Ctl} {h : Open.Heap}
    {a : Mx.Act} {g : Mx.VReg} {args : List Mx.Arg} {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr}
    {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem} {l : IR.Label} {k jc : Nat}
    (hk : OInstrAt E.I ctl jc (.regular .W64 .W64 (.call (.reg (r64 .r10)) false) false))
    (hc : E.I.base.exe.program[jc]? = some ⟨callReg .r10, dirSize (callReg .r10)⟩)
    (hpc : t.pc = E.I.base.exe.addrOf jc)
    (hcont : E.pl.cont a.unit (fidx E a) l k = jc + 1)
    (hcs : CallSite a l k ret is term) (hcall : CallIn E a.unit (.callInd g args ret))
    (hhp : HeapOK E a stk h) (hst : CallState E h a stk ctl m args t.data) (hr10 : t.data.regs.get64 .r10 = a.regs g)
    (hco : callsOut a.fn = true)
    (hsrc : (∃ sym u fn, Mx.symAt E.P E.FL (a.regs g).toNat = some sym ∧ Mx.findDef E.P sym = some (u, fn) ∧
        Mx.argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (Mx.abiArgs a.regs args)) = true) ∨
      (∃ sym, Mx.symAt E.P E.FL (a.regs g).toNat = some sym ∧ Mx.findDef E.P sym = none ∧ sym.unit = none ∧
        Mx.declFits E.P sym.name args ret = true)) :
    EvI E.EM (Open.lts E.I) E.src (Match E) (.run a (.callInd g args ret :: is) term stk m) (.run t ctl h) := by
  have hRA : (E.I.base.exe.addrOf jc + .ofNat (dirSize (callReg .r10))).toBitVec = contAddr E a l k := by
    unfold contAddr ECtx.addr; rw [hcont, ← addrOf_succ_eq hc]
  have hok := hst.rest.frameOK
  have hin := hok.frameIn
  have hB : Bridge.Flat.frameBase a.sp = a.sp := sp_aligned hok
  have htopsp : a.sp ≤ E.I.base.top := by have := hin.2.2.1; rw [hok.sp]; omega
  have henv := hst.rest.envForeign
  have hex := hk.at_.exec
  rw [← addrOf_succ_eq hc] at hex
  simp only [] at hex
  by_cases hpf : a.sp < E.I.base.stackLo + 8
  · refine (ev_call_pushFault hP hC hGB hk hc rfl hpc hst.shape hst.rsp hin.1 hpf htopsp ?_).evI
    intro F hr ht hF
    exact jumpWp_callReg_none hex hr ht hF
  have hlo : E.I.base.stackLo + 8 ≤ a.sp := by omega
  obtain ⟨⟨old, hold⟩, hW⟩ := push_ok hP hst.rsp hst.shape hlo htopsp
  have hsp8 : (t.data.regs.get64 .rsp).toNat = (a.sp - 8) + 8 := by rw [hst.rsp]; omega
  generalize hRAd : (E.I.base.exe.addrOf jc + .ofNat (dirSize (callReg .r10))).toBitVec = RA at hRA
  have hw : ∀ (J : MachineState → Prop), J ⟨pushed t.data RA, Int64.ofBitVec (a.regs g)⟩ →
      JumpWpA E.I.base (fun _ => False) (SpanAvoid E.X.volRanges) (E.I.base.exe.addrOf jc)
        ⟨callReg .r10, dirSize (callReg .r10)⟩ J t.data := by
    intro J hJ; rw [← hRAd, ← hr10] at hJ; exact jumpWp_callReg hex hold hW (push_av hP hst.rsp hlo htopsp) hJ
  refine evI_jumpAt (F := fun _ => False) hP.good hk hc rfl hpc (fun _ h => h.elim)
    (hw (fun t' => t' = ⟨pushed t.data RA, Int64.ofBitVec (a.regs g)⟩) rfl) (fun h => ECtx.quiet h) ?_
  rintro t' rfl
  rcases hsrc with ⟨sym, u, fn, hsym, hfd, hargs⟩ | ⟨sym, hsym, hfd, hun, hdf⟩
  · -- internal
    obtain ⟨un, hu, hfn, hT⟩ := hC.indirect _ _ _ _ hsym hfd
    rw [hT]
    have hfr := hC.frame u un fn hu hfn
    cases hva : fn.va with
    | some va =>
    obtain ⟨gp, fp, o⟩ := va
    have hargs' : Mx.argsFit fn.params fn.pflt (Mx.abiArgs a.regs (args.take fn.params.length)) = true := by
      have := hargs; rw [hva] at this; rw [abiArgs_take]; exact this
    obtain ⟨hlenI, hlenS, -⟩ := callIndIn_args hP hcall
    have hle := va_osz_le hC hu hfn hva hargs' hlenI hlenS
    by_cases hfits : E.FL.stackLo + (frameOf fn (E.al fn)).size ≤ Bridge.Flat.frameBase a.sp
    · obtain ⟨b', hb'⟩ := hC.entry u un fn hu hfn
      refine entry_va hP hC hN hhp hst hlo hcs hRA hu hfn hfr hfits hb' hva hargs' hco
        hlenI hlenS rfl fun ρ m' hρ hent => ?_
      have := Mx.Step.callIndInt (P := E.P) (FL := E.FL) (O := E.O) (ret := ret) (is := is) (t := term) (stk := stk)
        (m := m) (m' := m') (ρ := ρ) (b := b') hsym hfd hfr hargs hfits (by rw [hva]; exact hle) (by rw [hva]; exact hent)
        hb' (by rw [hva]; show Mx.ArgsIn _ ((Mx.abiArgs a.regs args).take _) ρ; rw [← abiArgs_take]; exact hρ)
      rw [hva] at this; exact this
    · refine .inl ⟨.fault, plus_one (L := E.src) (Mx.Step.callIndFault hsym hfd hfr hargs (.inl (by omega))), ?_⟩
      show PFault E _ ctl
      refine pfault_match hst.rsp hlo htopsp hst.rest hu hfn ?_ rfl
      rw [hB, hC.stackLo, frameOf_size] at hfits; omega
    | none =>
    rw [hva, namedArgs_none] at hargs
    by_cases hfits : E.FL.stackLo + (frameOf fn (E.al fn)).size ≤ Bridge.Flat.frameBase a.sp
    · obtain ⟨b', hb'⟩ := hC.entry u un fn hu hfn
      obtain ⟨ρ, hρ, hm⟩ := entry_match hC hN hP.valid hst.shape hst.df hhp hst.agree hst.rsp hst.homes hst.rest hcs
        hRA hu hfn hfr hfits hb' hargs hst.low hst.xlow (hst.stackParams (by omega) _) hst.stackTop rfl hva
      have hstep := Mx.Step.callIndInt (P := E.P) (FL := E.FL) (O := E.O) (ret := ret) (is := is) (t := term) (stk := stk) (m := m) (m' := m)
        hsym hfd hfr (by rw [hva, namedArgs_none]; exact hargs) hfits
        (by rw [hva]; exact Nat.zero_le _) (by rw [hva]; exact .plain) hb' (by rw [hva, namedArgs_none]; exact hρ)
      rw [hva, show Cfg.avaSize none ((Mx.abiArgs a.regs args).drop fn.params.length) = 0 from rfl,
        Mx.Act.with_vaOut_self hhp.va0] at hstep
      exact .inl ⟨_, plus_one (L := E.src) hstep, hm⟩
    · refine .inl ⟨.fault, plus_one (L := E.src) (Mx.Step.callIndFault hsym hfd hfr
        (by rw [hva, namedArgs_none]; exact hargs) (.inl (by omega))), ?_⟩
      show PFault E _ ctl
      refine pfault_match hst.rsp hlo htopsp hst.rest hu hfn ?_ rfl
      rw [hB, hC.stackLo, frameOf_size] at hfits; omega
  · -- foreign
    obtain ⟨haddr, hours, hnr⟩ := hX.indirect _ _ _ _ _ _ hcall hsym hfd hun hdf
    have hrsp' : ((pushed t.data RA).regs.get64 .rsp).toNat = a.sp - 8 := pushed_rsp _ _ hsp8
    obtain ⟨-, hlenS, hwd⟩ := callIndIn_args hP hcall
    obtain ⟨hargs, hal⟩ := hst.argsAt hlo hlenS hwd RA
    refine .inr (Ev.evI (ev_extAt (t := ⟨pushed t.data RA, Int64.ofBitVec (a.regs g)⟩) (ra := RA)
      (s' := .wait (.pending a ret is term :: stk) m a.sp a.heap)
      hX hours (fun ra hra => by rw [Int64.toBitVec_ofBitVec]; exact hnr ra hra) haddr hargs hal ?_
      (by show (pushed t.data RA).df = false; rw [pushed_df]; exact hst.df)
      ?_ ?_ ?_ henv ?_ ?_))
    · show (((pushed t.data RA).regs.get64 .rsp).toNat + 8) % 16 = 0
      rw [hrsp', show a.sp - 8 + 8 = a.sp by omega, ← hB]; exact frameBase_mod16 _
    · show load64 (pushed t.data RA).dmem ((pushed t.data RA).regs.get64 .rsp).toNat = some RA
      rw [hrsp']; exact pushed_load _ _ hsp8
    · show _ ≤ ((pushed t.data RA).regs.get64 .rsp).toNat; rw [hrsp']; omega
    · show ((pushed t.data RA).regs.get64 .rsp).toNat + 8 ≤ _; rw [hrsp']; omega
    · have hwit : Abi.outWitness ({ data := pushed t.data RA, pc := Int64.ofBitVec (a.regs g) } : MachineState).data
          E.I.base.top = min (a.sp + Bridge.Flat.argWindow) E.FL.top := by
        have h' : (pushed t.data RA).regs.rsp.toNat = a.sp - 8 := hrsp'
        have haw : Bridge.Flat.argWindow = Open.argWindow := rfl
        show min ((pushed t.data RA).regs.rsp.toNat + 8 + Open.argWindow) E.I.base.top = _
        rw [h', hC.top, haw, show a.sp - 8 + 8 = a.sp by omega]
      rw [hwit]; exact plus_one (L := E.src) (l := some _) (Mx.Step.callIndExt hsym hfd hun hdf)
    · exact pend_match hP.valid hC.stackLo hst.shape hhp hst.agree hst.rsp hlo hst.homes hst.rest hcs hRA hco

/-- **An indirect call at its body position.** -/
theorem simAt_callInd_body {E : ECtx} (hP : Placed E) (hC : CallPlaced E) (hX : ExtIntercepted E)
    (hN : SlotsNodup E) (hGB : GuardBig E)
    {s : MachineState} {ctl : List Open.Ctl} {h : Open.Heap} {a : Mx.Act} {g : Mx.VReg} {args : List Mx.Arg}
    {ret : Option (Bits × Bool × Option Mx.VReg)} {is : List Mx.Instr} {term : Mx.Term} {stk : List Mx.Frame} {m : Mx.FMem}
    {l : IR.Label} {b : Mx.Block} {k : Nat}
    (hi : OInv E.I (.run s ctl h)) (hhp : HeapOK E a stk h) (hdf : s.data.df = false)
    (hMA : MemAgree E h (Mx.accReserved E.FL a stk) s.data.dmem m)
    (hb : a.fn.block l = some b) (hcode : b.body.drop k = .callInd g args ret :: is) (hterm : term = b.term)
    (hbody : BodyAt E s a l k stk ctl) :
    SimAtI E (.run s ctl h) (.run a (.callInd g args ret :: is) term stk m) := by
  have hrest := hbody.2.2.2
  have hok := hrest.frameOK
  obtain ⟨⟨un, hu, hfm⟩, -, -⟩ := hok
  have hf := fidx_at hu hfm
  have henv := hrest.envForeign
  have hk : b.body[k]? = some (.callInd g args ret) := getElem?_of_drop hcode
  have hcs : CallSite a l k ret is term := ⟨b, hb, (drop_succ_of hcode).symm, hterm, .inr ⟨g, args, hk⟩⟩
  have hcall : CallIn E a.unit (.callInd g args ret) := ⟨un, a.fn, l, b, k, hu, hfm, hb, hk⟩
  -- the source's cases
  by_cases hsrc : (∃ sym u fn, Mx.symAt E.P E.FL (a.regs g).toNat = some sym ∧ Mx.findDef E.P sym = some (u, fn) ∧
        Mx.argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (Mx.abiArgs a.regs args)) = true) ∨
      (∃ sym, Mx.symAt E.P E.FL (a.regs g).toNat = some sym ∧ Mx.findDef E.P sym = none ∧ sym.unit = none ∧
        Mx.declFits E.P sym.name args ret = true)
  case neg =>
    rcases hsym : Mx.symAt E.P E.FL (a.regs g).toNat with _ | sym
    · exact SimAt.toI <| simAt_wrong_step (Mx.Step.callIndWrong (.inl hsym))
    rcases hfd : Mx.findDef E.P sym with _ | ⟨u, fn⟩
    · by_cases hun : sym.unit = none
      · cases hfits : Mx.declFits E.P sym.name args ret
        · exact SimAt.toI <| simAt_wrong_step (Mx.Step.callIndWrong (.inr (.inr ⟨sym, hsym, hfd, hun, hfits⟩)))
        · exact absurd (.inr ⟨sym, hsym, hfd, hun, hfits⟩) hsrc
      · exact SimAt.toI <| simAt_wrong_step (Mx.Step.callIndWrong (.inr (.inl ⟨sym, hsym, hfd, hun⟩)))
    · cases hfit : Mx.argsFit fn.params fn.pflt (namedArgs fn.va fn.params.length (Mx.abiArgs a.regs args))
      · exact SimAt.toI <| simAt_wrong_step (Mx.Step.callIndBad hsym hfd hfit)
      · exact absurd (.inl ⟨sym, u, fn, hsym, hfd, hfit⟩) hsrc
  obtain ⟨hlenX, -, -⟩ := callIndIn_args hP hcall
  have hcoI := callsOut_callInd hb hk
  obtain ⟨post, hpl, hrun⟩ := placed_from hP hu hf hb henv k
  generalize hcdef : ectxOf E a.unit (fidx E a) a.fn = c at hpl hrun
  have hcfr : c.toFCtx = fctx E a := by rw [← hcdef]; rfl
  have hsplit : sized (c.bodyFrom l k (b.body.drop k) ++ (c.term (2 * (blocksBefore l a.fn.blocks).length) b.term).1 ++ post) =
      sized (stackArgs (fctx E a) args ++ argMoves (fctx E a) args ++ (fctx E a).ldV .r10 g ++
        (sseMoves (fctx E a) args ++ [alSet (sseArgs args).length])) ++ ⟨callReg .r10, dirSize (callReg .r10)⟩ ::
        sized (callRet c.toFCtx (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret) ++ c.bodyFrom l (k + 1) is ++
          (c.term (2 * (blocksBefore l a.fn.blocks).length) b.term).1 ++ post) := by
    rw [hcode, bodyFrom_cons, instr_callInd c l k]
    simp only [callPre, hcfr, sized_append, List.append_assoc]
    rfl
  rw [hsplit] at hpl hrun
  have hvr : ∀ x ∈ args, x.reg ∈ a.fn.vregs := fun x hx =>
    vregs_of_block hb (List.mem_of_getElem? hk) (by simp [Mx.Instr.vregs]; exact .inr (.inl ⟨x, hx, rfl⟩))
  have hvg : g ∈ a.fn.vregs := vregs_of_block hb (List.mem_of_getElem? hk) (by simp [Mx.Instr.vregs])
  have hS := spans_of_allI hP.good (AllI.append (AllI.append (AllI.append (allI_stackArgs _ _) (allI_argMoves _ _))
    (allI_ldV _ _ _)) ((allI_sseMoves _ _).append (allI_alSet _))) hpl.append.1 hrun.append.1
  have hr10 : Reg64.r10 ∉ Backend.X64.argRegs := by simp [Backend.X64.argRegs]
  have hrax : Reg64.rax ∉ Backend.X64.argRegs := by simp [Backend.X64.argRegs]
  have hrs : ∀ r ∈ Backend.X64.argRegs ++ [.r10, .rax, .r11], r ≠ .rsp ∧ r ∉ allocatable := fun r hr' => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with hr' | rfl | rfl | rfl
    · exact ⟨argRegs_ne_rsp' hr', fun h' => argRegs_not_allocatable h' hr'⟩
    · exact ⟨by simp, by simp [allocatable]⟩
    · exact ⟨by simp, by simp [allocatable]⟩
    · exact ⟨by simp, by simp [allocatable]⟩
  refine simAt_seqCall hP rfl hpl hrun hbody.1
    (Q := fun d => StoreEffect a s.data d (Backend.X64.argRegs ++ [.r10, .rax, .r11]) ∧
      (∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
        Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg)) ∧
      (∀ q ∈ (sseArgs args).zip xmmRegs, xlo d q.2 = a.regs q.1.reg) ∧
      d.regs.get64 .r10 = a.regs g ∧
      (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
        SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg)) ∧
      d.regs.get64 .rax = BitVec.ofNat 64 ((sseArgs args).length % 256))
    (seq_thenA (P := fun d => StoreEffect a s.data d (Backend.X64.argRegs ++ [.r10, .rax, .r11]) ∧
        (∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
          Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg)) ∧
        d.regs.get64 .r10 = a.regs g ∧
        (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
          SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg))) hS
      (fun hS0 hQ0 => seq_thenA (P := fun d =>
          (∀ q ∈ (intArgs args).zip Backend.X64.argRegs,
            Mx.low q.1.w (d.regs.get64 q.2) = Mx.low q.1.w (a.regs q.1.reg)) ∧
          (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
            SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg)) ∧
          ∃ d₁, StoreEffect a s.data d₁ [.rax, .r11] ∧ RegEffect d₁ d Backend.X64.argRegs) hS0
        (fun hS1 hQ1 => seq_thenA (P := fun d => StoreEffect a s.data d [.rax, .r11] ∧
            (∀ j x, ((intArgs args).drop Backend.X64.argRegs.length)[j]? = some x →
              SlotHolds d.dmem (a.sp + 8 * j) x.w (a.regs x.reg))) hS1
          (fun hS1' hQ1' => seq_stackArgs_body hP hbody hi.1 hvr hlenX (fun _ => hcoI) hS1'
            fun d he hsl => hQ1' d ⟨he, hsl⟩)
          fun d ⟨he, hsl⟩ hS2 => seq_argMoves_at hP.valid hrest.frameOK hvr
            (fun x hx => homeVal_of_store hP.valid hbody he rax_r11_ok (hvr x hx))
            (fun x hx => homeAv_of_store hP hbody he rax_r11_ok (hvr x hx)) hS2
            fun d' he' hl => hQ1 d' ⟨hl, fun j x hj => by rw [he'.dmem]; exact hsl j x hj, d, he, he'⟩)
        fun d ⟨hl, hsl, d₁, he₁, he₂⟩ hS2 => seq_ldV'A hS2 (by decide)
          ((homeVal_of_store hP.valid hbody he₁ rax_r11_ok hvg).keep he₂ (homeOut_nonAlloc hP.valid hrest.frameOK hvg
            fun r hr => ⟨argRegs_ne_rsp' hr, fun h' => argRegs_not_allocatable h' hr⟩))
          (HomeAv.keep he₂ (by simp [Backend.X64.argRegs]) (homeAv_of_store hP hbody he₁ rax_r11_ok hvg))
          fun d' he' hd' => hQ0 d' ⟨he₁.comp (StoreEffect.ofReg (rs := Backend.X64.argRegs ++ [.r10])
              (he₂.comp he' (fun r hr => List.mem_append_left _ hr) (fun r hr => by simp at hr; simp [hr])))
              (fun r hr => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                rcases hr with rfl | rfl <;> simp)
              (fun r hr => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
                rcases hr with hr | rfl
                · exact .inl hr
                · simp), fun q hq => by
            rw [he'.regs q.2 (fun h' => hr10 (by rw [← (List.mem_singleton.mp h')]; exact (List.of_mem_zip hq).2))]
            exact hl q hq, hd', fun j x hj => by rw [he'.dmem]; exact hsl j x hj⟩)
      fun d ⟨he, hl, hd, hsl⟩ hS3 => seq_sseAl hP hbody hvr hrs he hS3
        fun e h1 h2 h3 hx hal => ⟨he.comp ⟨h1, h3, fun y _ => by rw [h2], fun y hy => by rw [h2]; exact hy⟩
            (fun r hr => hr) (by simp), fun q hq => by
          rw [h1 q.2 (fun h' => hrax (by rw [← (List.mem_singleton.mp h')]; exact (List.of_mem_zip hq).2))]
          exact hl q hq, hx, by rw [h1 .r10 (by simp)]; exact hd, fun j x hj => by rw [h2]; exact hsl j x hj,
          hal⟩) ?_
  rintro t hk' hc' htpc ⟨he, hl, hx, hr, hsl, hal⟩
  refine ev_call_indirect hP hC hX hN hGB hk' hc' htpc ?_ hcs hcall hhp
    (callState_of hP.valid hrs hi hhp hdf hMA hbody he hlenX (fun _ => hcoI) hl hx hsl hal) hr hcoI hsrc
  have hpre : (callPre (ectxOf E a.unit (fidx E a) a.fn) l k (.callInd g args ret)).length =
      (sized (stackArgs (fctx E a) args ++ argMoves (fctx E a) args ++ (fctx E a).ldV .r10 g ++
        (sseMoves (fctx E a) args ++ [alSet (sseArgs args).length]))).length + 1 := by
    rw [hcdef]; simp only [callPre, hcfr, sized_length, List.length_append, List.length_singleton, List.length_cons,
      List.length_nil]
    omega
  rw [hP.cont _ _ _ _ _ _ _ _ hu hf hb hk, hpre, Nat.add_assoc]

end VerifiedCC.Proof.Emit
