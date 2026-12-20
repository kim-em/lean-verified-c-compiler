/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.LayoutVolTests
import VerifiedCC.Proof.Emit.SeqMov

/-!
# Tests of label avoidance (issue #998)

On the link `dL` of `LayoutVolTests`, whose volatile range is `v`'s
first four bytes `[0x402000, 0x402004)`, with two 4-byte reads: `adj` of
`[0x402004, 0x402008)`, just past the range, and `ovl` of
`[0x402002, 0x402006)`, across its end.

* `adj_avoid`, `ovl_not_avoid`: `adj` avoids the range (`SpanAvoid`),
  `ovl` does not.
* `lift_adj`, `ovl_touches`: `adj` lifts to one access, at `0x402004`
  of width 4, which touches no range (`lift_avoid`); the lifted access of
  `ovl` touches the range (`Abi.Touches`).
* `quiet_adj`, `not_quiet_ovl`: in the emission proof's context for the
  link (`ctxOf`, whose ranges are the layout's), the label constructed by
  `Open.memLabel` from the granted list `[adj]` is a memory label carrying
  `adj`'s read, and matches the empty block (`ECtx.quiet`, with no
  premise on the ranges); that constructed from `[ovl]` does not.
* `ord_adj`, `ord_ovl`: `Mx`'s ordinary access check (`ordReserved`)
  allows the bytes of `adj`, so they avoid the range (`spanAvoid_ord`),
  and refuses those of `ovl`.
* Edges: `adjLo_avoid`, `ovlLo_not_avoid` (the range's lower edge),
  `empty_access_avoid` (an empty access inside the range),
  `empty_range_avoid` (an empty range inside an access), `later_range`
  (an access touching only the second of two ranges).
* `AccA`: `denied_fetch` (a refused fetch gates the read after it: the
  only outcome is `noExec` with no access, and `AccA` holds; with the
  fetch granted it fails), `choice_not_accA`, `choice_adj_accA` (a
  machine choice between an adjacent and an overlapping read fails; one
  between adjacent reads holds).
* Labels of two accesses: `not_quiet_second` (only the second touches),
  `not_quiet_mixed` (an adjacent read, then an overlapping write).
* Refusals: `unmapped_read`, `unmapped_write`, `readOnly_write` (a
  refused request grants nothing and stops its continuation, an
  overlapping one), `grant_then_refuse` (an earlier adjacent grant is
  kept in the faulting outcome, whose label is quiet).
* The address-space split: `read_at_top` (a read ending at `2 ^ 64` is
  one span), `wrap_stops` (a wrapping read whose top byte is unmapped
  stops at its first span, though its second is mapped).
* The stack: `stack_ends` (spans from `stackLo` and to `top` avoid the
  ranges, `Placed.spanAvoid_stack`), `stack_cross` (one crossing `top`
  into a range starting there does not).
* A placed sequence (an inert label and two 8-byte loads): `two_quiet`
  (loads just past and just before the range run as an `OReachIn` of
  the ranges, through `wpA_ld64` and `oreach_of_seqWpA`),
  `two_second_overlaps` (with the second load across the range's start,
  the sequence has no `SeqWpA`, though the first load avoids it).
-/

namespace VerifiedCC.Proof.Emit.QuietInTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.LinkTests VerifiedCC.Backend.X64
  VerifiedCC.Compile.OpenLoadedTests VerifiedCC.Proof.Emit.LayoutVolTests

/-- A 4-byte read just past `v`'s volatile bytes. -/
def adj : DataAccess := .read (accSpan (BitVec.ofNat 64 0x402004) 4)

/-- A 4-byte read across the end of `v`'s volatile bytes. -/
def ovl : DataAccess := .read (accSpan (BitVec.ofNat 64 0x402002) 4)

theorem adj_avoid : SpanAvoid dX.volRanges adj := by
  rw [dX_volRanges]
  intro r hr _ _
  rw [List.mem_singleton] at hr; subst hr
  exact .inr (by decide)

theorem ovl_not_avoid : ¬ SpanAvoid dX.volRanges ovl := by
  intro h
  rcases h (0x402000, 0x402004) (by rw [dX_volRanges]; exact List.mem_singleton_self _) (by decide) (by decide)
    with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem lift_adj (m : DataMem) (m' : Option DataMem) :
    Abi.liftAccesses m m' [adj] = [Abi.liftAccess m m' [adj] [] adj] ∧
      (Abi.liftAccess m m' [adj] [] adj).addr = 0x402004 ∧ (Abi.liftAccess m m' [adj] [] adj).width = 4 ∧
      ¬ Abi.Touches dX.volRanges (Abi.liftAccess m m' [adj] [] adj) :=
  ⟨rfl, rfl, rfl, lift_avoid (fun a ha => by rw [List.mem_singleton] at ha; subst ha; exact adj_avoid) _
    (List.mem_singleton_self _)⟩

theorem ovl_touches (m : DataMem) (m' : Option DataMem) :
    Abi.Touches dX.volRanges (Abi.liftAccess m m' [ovl] [] ovl) := by
  have ha : (Abi.liftAccess m m' [ovl] [] ovl).addr = 0x402002 := rfl
  have hw : (Abi.liftAccess m m' [ovl] [] ovl).width = 4 := rfl
  rw [dX_volRanges]
  exact ⟨(0x402000, 0x402004), List.mem_singleton_self _, by decide, by rw [hw]; decide, by rw [ha]; decide,
    by rw [ha, hw]; decide⟩

/-- The emission proof's context for the link `dL` (its boundary
context is `dX`, `dX_ctx`). -/
abbrev dE (al : Mx.Func → Assignment) (pl : Placement) : ECtx := ctxOf [] [] al [] dL ldSt dF pl

theorem quiet_adj (al : Mx.Func → Assignment) (pl : Placement) (s : MachineState) (m' : Option DataMem) :
    Open.memLabel (dE al pl).I s m' [adj] =
        some (.mem (Open.xchgAt (dE al pl).I.base s.pc) [Abi.liftAccess s.data.dmem m' [adj] [] adj]) ∧
      LblBy (dE al pl).EM (Open.memLabel (dE al pl).I s m' [adj]) [] :=
  ⟨rfl, ECtx.quiet (E := dE al pl) (memLabel_quietIn (R := (dE al pl).X.volRanges) _ s m' fun a ha => by
    rw [List.mem_singleton] at ha; subst ha; exact adj_avoid)⟩

theorem not_quiet_ovl (al : Mx.Func → Assignment) (pl : Placement) (I : Open.Image) (s : MachineState)
    (m' : Option DataMem) : ¬ LblBy (dE al pl).EM (Open.memLabel I s m' [ovl]) [] := by
  intro h
  change Abi.EvMatch dX (.mem _ [Abi.liftAccess s.data.dmem m' [ovl] [] ovl]) [] at h
  cases h with
  | mem h =>
    cases h with
    | skip hn _ => exact hn (ovl_touches s.data.dmem m')

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem ord_adj : SpanAvoid dFL.vols adj :=
  spanAvoid_ord (a := act0 (regs2 0 0)) (stk := []) (p := 0x402004) (n := 4)
    (by simp only [Bridge.Flat.touches, ordReserved, Bridge.FlatLayout.volB, dFL_vols, act0]; decide) rfl rfl

open VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests in
theorem ord_ovl : Bridge.Flat.touches (ordReserved dFL (act0 (regs2 0 0)) []) 0x402002 4 = true := by
  simp only [Bridge.Flat.touches, ordReserved, Bridge.FlatLayout.volB, dFL_vols, act0]; decide


/-! ### Edges of spans and ranges -/

/-- A `n`-byte read from `lo`. -/
def rd (lo n : Nat) : DataAccess := .read (accSpan (BitVec.ofNat 64 lo) n)

/-- A `n`-byte write from `lo`. -/
def wr (lo n : Nat) : DataAccess := .write (accSpan (BitVec.ofNat 64 lo) n)

theorem adjLo_avoid : SpanAvoid dX.volRanges (rd 0x401ffc 4) := by
  rw [dX_volRanges]; unfold SpanAvoid; decide

theorem ovlLo_not_avoid : ¬ SpanAvoid dX.volRanges (rd 0x401ffe 4) := by
  rw [dX_volRanges]; unfold SpanAvoid; decide

theorem empty_access_avoid : SpanAvoid dX.volRanges (rd 0x402001 0) := by
  rw [dX_volRanges]; unfold SpanAvoid; decide

theorem empty_range_avoid : SpanAvoid [(0x402003, 0x402003)] ovl ∧ ¬ SpanAvoid [(0x402003, 0x402004)] ovl := by
  unfold SpanAvoid ovl; decide

theorem later_range : SpanAvoid [(0x500000, 0x500004)] ovl ∧
    ¬ SpanAvoid [(0x500000, 0x500004), (0x402000, 0x402004)] ovl := by
  unfold SpanAvoid ovl; decide

def allP : Perms := ⟨fun _ => True, fun _ => True, fun _ => True⟩
def noExecP : Perms := ⟨fun _ => True, fun _ => True, fun _ => False⟩

def fetch : Std.Rco Int64 := ⟨0x401000, 0x401004⟩

/-- A fetch, then a read across the end of the range. -/
def fetchOvl (s : MachineData) : Kraken.Effects MachineData :=
  .require_exec_access fetch fun _ => .require_read_access ovl.span fun _ => .done ⟨s, 0x401004⟩

theorem denied_fetch (s : MachineData) : AccA noExecP (SpanAvoid dX.volRanges) (fetchOvl s) ∧
    (∀ o accs, OutA noExecP (fetchOvl s) o accs → o = .fault (.noExec fetch) ∧ accs = []) ∧
    ¬ AccA allP (SpanAvoid dX.volRanges) (fetchOvl s) := by
  refine ⟨fun h => h.elim, fun o accs h => ?_, fun h => ovl_not_avoid (h trivial trivial).1⟩
  cases h with
  | execOk hp _ => exact hp.elim
  | execBad _ => exact ⟨rfl, rfl⟩

def choice (s : MachineData) : Kraken.Effects MachineData :=
  .undefined (α := Bool) fun b => .require_read_access (if b then adj.span else ovl.span) fun _ => .done ⟨s, 0⟩

theorem choice_not_accA (s : MachineData) : ¬ AccA allP (SpanAvoid dX.volRanges) (choice s) := by
  intro h
  exact ovl_not_avoid ((h false) trivial).1

theorem choice_adj_accA (s : MachineData) :
    AccA allP (SpanAvoid dX.volRanges) (.undefined (α := Bool) fun _ => .require_read_access adj.span fun _ => .done ⟨s, 0⟩) :=
  fun _ _ => ⟨adj_avoid, trivial⟩


/-! ### Labels of several accesses -/

/-- Two accesses, only the second touching. -/
theorem not_quiet_second (al : Mx.Func → Assignment) (pl : Placement) (I : Open.Image) (s : MachineState)
    (m' : Option DataMem) : ¬ QuietIn dX.volRanges (Open.memLabel I s m' [adj, ovl]) ∧
      ¬ LblBy (dE al pl).EM (Open.memLabel I s m' [adj, ovl]) [] := by
  have ha : (Abi.liftAccess s.data.dmem m' [adj, ovl] [adj] ovl).addr = 0x402002 := rfl
  have hw : (Abi.liftAccess s.data.dmem m' [adj, ovl] [adj] ovl).width = 4 := rfl
  have ht : Abi.Touches dX.volRanges (Abi.liftAccess s.data.dmem m' [adj, ovl] [adj] ovl) := by
    rw [dX_volRanges]
    exact ⟨(0x402000, 0x402004), List.mem_singleton_self _, by decide, by rw [hw]; decide, by rw [ha]; decide,
      by rw [ha, hw]; decide⟩
  refine ⟨fun h => h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) ht, fun h => ?_⟩
  change Abi.EvMatch dX (.mem _ [Abi.liftAccess s.data.dmem m' [adj, ovl] [] adj,
    Abi.liftAccess s.data.dmem m' [adj, ovl] [adj] ovl]) [] at h
  cases h with
  | mem h =>
    cases h with
    | skip _ h =>
      cases h with
      | skip hn _ => exact hn ht

/-- A read just past the range, then a write across its end. -/
theorem not_quiet_mixed (al : Mx.Func → Assignment) (pl : Placement) (I : Open.Image) (s : MachineState)
    (m' : Option DataMem) : ¬ LblBy (dE al pl).EM (Open.memLabel I s m' [adj, wr 0x402002 4]) [] := by
  have ha : (Abi.liftAccess s.data.dmem m' [adj, wr 0x402002 4] [adj] (wr 0x402002 4)).addr = 0x402002 := rfl
  have hw : (Abi.liftAccess s.data.dmem m' [adj, wr 0x402002 4] [adj] (wr 0x402002 4)).width = 4 := rfl
  intro h
  change Abi.EvMatch dX (.mem _ [Abi.liftAccess s.data.dmem m' [adj, wr 0x402002 4] [] adj,
    Abi.liftAccess s.data.dmem m' [adj, wr 0x402002 4] [adj] (wr 0x402002 4)]) [] at h
  cases h with
  | mem h =>
    cases h with
    | skip _ h =>
      cases h with
      | skip hn _ =>
        refine hn ?_
        rw [dX_volRanges]
        exact ⟨(0x402000, 0x402004), List.mem_singleton_self _, by decide, by rw [hw]; decide, by rw [ha]; decide,
          by rw [ha, hw]; decide⟩

/-! ### Refused requests -/

theorem unmapped_read {I : Image} {m : DataMem} (hu : byte m 0x402004 = none) (k : Unit → Effects) :
    AccA (I.perms m) (SpanAvoid dX.volRanges) (.require_read_access adj.span fun _ =>
        .require_read_access ovl.span k) ∧
      ∀ o accs, OutA (I.perms m) (.require_read_access adj.span fun _ => .require_read_access ovl.span k) o accs →
        o = .fault (.noRead adj.span) ∧ accs = [] := by
  have hn : ¬ (I.perms m).read adj.span := fun h => by
    have := h 0x402004 (Nat.le_refl _) (by decide); rw [hu] at this; cases this
  refine ⟨fun h => absurd h hn, fun o accs h => ?_⟩
  cases h with
  | readOk hp _ => exact absurd hp hn
  | readBad _ => exact ⟨rfl, rfl⟩

theorem unmapped_write {I : Image} {m : DataMem} (hu : byte m 0x402004 = none) (k : Unit → Effects) :
    AccA (I.perms m) (SpanAvoid dX.volRanges) (.require_write_access adj.span fun _ =>
        .require_write_access ovl.span k) ∧
      ∀ o accs, OutA (I.perms m) (.require_write_access adj.span fun _ => .require_write_access ovl.span k) o accs →
        o = .fault (.noWrite adj.span) ∧ accs = [] := by
  have hn : ¬ (I.perms m).write adj.span := fun h => by
    have := h.1 0x402004 (Nat.le_refl _) (by decide); rw [hu] at this; cases this
  refine ⟨fun h => absurd h hn, fun o accs h => ?_⟩
  cases h with
  | writeOk hp _ => exact absurd hp hn
  | writeBad _ => exact ⟨rfl, rfl⟩

theorem readOnly_write (I : Image) {m : DataMem}
    (hm : ∀ a, 0x402004 ≤ a → a < 0x402008 → (byte m a).isSome) (k : Unit → Effects) :
    (I.perms m).read adj.span ∧
    AccA ({ I with readOnly := [(0x402004, 0x402008)] }.perms m) (SpanAvoid dX.volRanges)
        (.require_write_access adj.span fun _ => .require_write_access ovl.span k) ∧
      ∀ o accs, OutA ({ I with readOnly := [(0x402004, 0x402008)] }.perms m)
          (.require_write_access adj.span fun _ => .require_write_access ovl.span k) o accs →
        o = .fault (.noWrite adj.span) ∧ accs = [] := by
  have hn : ¬ ({ I with readOnly := [(0x402004, 0x402008)] }.perms m).write adj.span := fun h =>
    h.2 0x402004 (Nat.le_refl _) (by decide) ⟨_, List.mem_singleton_self _, by decide, by decide⟩
  refine ⟨hm, fun h => absurd h hn, fun o accs h => ?_⟩
  cases h with
  | writeOk hp _ => exact absurd hp hn
  | writeBad _ => exact ⟨rfl, rfl⟩

/-- A granted read just past the range, then a refused read: the grant is
kept, the fault is the refusal, and the label is quiet. -/
theorem grant_then_refuse (al : Mx.Func → Assignment) (pl : Placement) {I : Image} (s : MachineState)
    (hm : ∀ a, 0x402004 ≤ a → a < 0x402008 → (byte s.data.dmem a).isSome) (hu : byte s.data.dmem 0x500000 = none)
    (k : Unit → Effects) :
    AccA (I.perms s.data.dmem) (SpanAvoid dX.volRanges)
        (.require_read_access adj.span fun _ => .require_read_access (rd 0x500000 4).span k) ∧
      ∀ o accs, OutA (I.perms s.data.dmem)
          (.require_read_access adj.span fun _ => .require_read_access (rd 0x500000 4).span k) o accs →
        o = .fault (.noRead (rd 0x500000 4).span) ∧ accs = [adj] ∧
          LblBy (dE al pl).EM (Open.memLabel (dE al pl).I s none accs) [] := by
  have hn : ¬ (I.perms s.data.dmem).read (rd 0x500000 4).span := fun h => by
    have := h 0x500000 (Nat.le_refl _) (by decide); rw [hu] at this; cases this
  refine ⟨fun _ => ⟨adj_avoid, fun h => absurd h hn⟩, fun o accs h => ?_⟩
  cases h with
  | readBad hp => exact absurd hm hp
  | readOk _ h =>
    cases h with
    | readOk hp _ => exact absurd hp hn
    | readBad _ => exact ⟨rfl, rfl, (quiet_adj al pl s none).2⟩

/-! ### The address-space split -/

/-- A 4-byte read ending exactly at `2 ^ 64` requests one span. -/
theorem read_at_top (ok : Unit → Effects) :
    Kraken.require_access .require_read_access (BitVec.ofNat 64 (2 ^ 64 - 4)) 4 ok =
      .require_read_access (accSpan (BitVec.ofNat 64 (2 ^ 64 - 4)) 4) ok := by
  unfold Kraken.require_access
  rw [dite_eq_left (by decide)]
  congr 1

/-- A 4-byte read from `2 ^ 64 - 2` wraps: its first span is the top two
bytes. With the top byte unmapped and the low bytes mapped, it stops at
the first span, with no access. -/
theorem wrap_stops {I : Image} {m : DataMem} (hu : byte m (2 ^ 64 - 1) = none)
    (hlo : ∀ a, a < 2 → (byte m a).isSome) (ok : Unit → Effects) :
    let first : Std.Rco Kraken.AddressBound := ⟨(BitVec.ofNat 64 (2 ^ 64 - 2)).toFin.castSucc, Fin.last _⟩
    (∃ k, Kraken.require_access .require_read_access (BitVec.ofNat 64 (2 ^ 64 - 2)) 4 ok =
      .require_read_access first k ∧ ∀ u, ∃ sp, k u = .require_read_access sp ok ∧ sp.lower.val = 0 ∧
        sp.upper.val = 2 ∧ (I.perms m).read sp) ∧
    ∀ o accs, OutA (I.perms m) (Kraken.require_access .require_read_access (BitVec.ofNat 64 (2 ^ 64 - 2)) 4 ok)
      o accs → o = .fault (.noRead first) ∧ accs = [] := by
  intro first
  have he : Kraken.require_access .require_read_access (BitVec.ofNat 64 (2 ^ 64 - 2)) 4 ok =
      .require_read_access first fun _ => .require_read_access ⟨0, ⟨2, by decide⟩⟩ ok := by
    unfold Kraken.require_access
    rw [dite_eq_right (by decide)]
    rfl
  have hn : ¬ (I.perms m).read first := fun h => by
    have := h (2 ^ 64 - 1) (by decide) (by decide); rw [hu] at this; cases this
  refine ⟨⟨_, he, fun _ => ⟨_, rfl, rfl, rfl, fun a _ h2 => hlo a h2⟩⟩, fun o accs h => ?_⟩
  rw [he] at h
  cases h with
  | readOk hp _ => exact absurd hp hn
  | readBad _ => exact ⟨rfl, rfl⟩

/-! ### Stack endpoints -/

theorem stack_ends {E : ECtx} (hP : Placed E) (n : Nat) (hn : E.I.base.stackLo + n ≤ E.I.base.top)
    (htop : E.I.base.top < 2 ^ 64) :
    SpanAvoid E.X.volRanges (rd E.I.base.stackLo n) ∧ SpanAvoid E.X.volRanges (rd (E.I.base.top - n) n) := by
  have h1 : (BitVec.ofNat 64 E.I.base.stackLo).toNat = E.I.base.stackLo := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (BitVec.ofNat 64 (E.I.base.top - n)).toNat = E.I.base.top - n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hP.spanAvoid_stack ?_ ?_, hP.spanAvoid_stack ?_ ?_⟩ <;>
    simp only [rd, DataAccess.span, accSpan_lower, accSpan_upper, h1, h2] <;> omega

/-- A span crossing `top` into a range that starts there does not avoid
it. -/
theorem stack_cross {E : ECtx} (h : (E.I.base.top, E.I.base.top + 4) ∈ E.X.volRanges)
    (hlo : 4 ≤ E.I.base.top) (htop : E.I.base.top + 4 < 2 ^ 64) :
    ¬ SpanAvoid E.X.volRanges (rd (E.I.base.top - 4) 8) := by
  have h1 : (BitVec.ofNat 64 (E.I.base.top - 4)).toNat = E.I.base.top - 4 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  intro hA
  have := hA _ h (by simp) (by simp only [rd, DataAccess.span, accSpan_lower, accSpan_upper, h1]; omega)
  simp only [rd, DataAccess.span, accSpan_lower, accSpan_upper, h1] at this
  omega


/-! ### A placed sequence through `SeqWpA` -/

/-- `mov R, [B]`. -/
def ldAt (R B : Reg64) : Directive := i64 (.mov (.reg (r64 R)) (.mem (atReg B 0)))

/-- An inert label, then `rax := [rcx]`, then `rdx := [rsi]`. -/
def two (l : Kraken.Label) : List (Kraken.Sized Directive) := sized [.label l, ldAt .rax .rcx, ldAt .rdx .rsi]

/-- What `WpA` of `mov R, [a]` gives back for a mapped load: its span
satisfies `Av`, and its continuation holds. -/
theorem wpA_ld64_inv [Kraken.Labels] [SymbolResolver] {I : Image} {F : Fault → Prop} {Q : MachineState → Prop}
    {Av : DataAccess → Prop} {s : MachineData} {p : Std.Rco Int64} {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} {R : Reg64} {a : AddrExpr} {A : BitVec 64} {bs : List (BitVec 8)}
    (hp : I.canExec p) (ha : eaddr s a p = A) (hr : readBytes (byte s.dmem) A.toNat 8 = some bs)
    (h : WpA I s.dmem Av F Q (Directive.interp (i64 (.mov (.reg (r64 R)) (.mem a))) s p next jmp)) :
    Av (.read (accSpan A 8)) ∧ WpA I s.dmem Av F Q (next { s with regs := s.regs.set64 R (ofBytes bs) }) := by
  obtain ⟨h1, h2⟩ := h
  simp only [i64, Directive.interp, Instr.interp, WpF, AccA, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set] at h1 h2
  have h1 := h1.2
  have h2 := h2 hp
  have ha' : @MachineData.linear ⟨.W64⟩ s a.seg (@AddrExpr.interp _ _ ⟨.W64⟩ a s.regs p) = A := ha
  rw [ha'] at h1 h2
  unfold MachineData.load at h1 h2
  have hA : A.toNat + 8 ≤ 2 ^ 64 := add_le_of_readBytes (by rw [hr]; rfl)
  have hs : A.toFin.castSucc.val + (UInt64.ofNat Width.W64.bytes).toNat ≤ UInt64.size := by
    simp [UInt64.size, Width.bytes]; have : A.toFin.val = A.toNat := rfl; omega
  unfold Kraken.require_access at h1 h2
  rw [dite_eq_left hs] at h1 h2
  have he : (⟨A.toFin.castSucc, ⟨A.toFin.castSucc.val + (UInt64.ofNat Width.W64.bytes).toNat,
      Nat.lt_succ_of_le hs⟩⟩ : Std.Rco Kraken.AddressBound) = accSpan A 8 :=
    span_eq_accSpan rfl (by simp [Width.bytes])
  rw [he] at h1 h2
  have hm : SpanMapped s.dmem (accSpan A 8) := by
    obtain ⟨hl, hk⟩ := mapM_range_some 8 bs hr
    intro x h1 h2
    rw [accSpan_lower] at h1; rw [accSpan_upper] at h2
    have := hk (x - A.toNat) (by omega)
    rw [show A.toNat + (x - A.toNat) = x by omega, List.getElem?_eq_getElem (by omega)] at this
    rw [this]; rfl
  simp only [WpF] at h1; simp only [AccA] at h2
  obtain ⟨hav, h2⟩ := h2 hm
  have h1 := h1.1 hm
  simp only [loadInt_some' hr] at h1 h2
  have e : (s.setReg (r64 R) (leVal .W64 bs)) = { s with regs := s.regs.set64 R (ofBytes bs) } := by
    rw [leVal_64 bs (mapM_range_some 8 bs hr).1]; rfl
  exact ⟨hav, (e ▸ h1 : _), (e ▸ h2 : _)⟩


theorem bv_toNat_lit (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- **The placed sequence runs quiet in the range**: its loads, of the
8 bytes just past the range and the 8 just before it, avoid it, so the
run is an `OReachIn` of the layout's volatile ranges. -/
theorem two_quiet {I : Open.Image} (hG : ExeGood I.base) {ctl : List Open.Ctl} {h : Open.Heap} {j : Nat}
    {l : Kraken.Label} {s : MachineState} {b1 b2 : List (BitVec 8)}
    (hP : PlacedAt I.base j (two l)) (hR : ORunnable I ctl j (two l)) (hpc : s.pc = I.base.exe.addrOf j)
    (hS : Spans I.base (I.base.exe.addrOf j) (two l))
    (hrcx : s.data.regs.get64 .rcx = BitVec.ofNat 64 0x402004) (hrsi : s.data.regs.get64 .rsi = BitVec.ofNat 64 0x401ff8)
    (h1 : readBytes (byte s.data.dmem) 0x402004 8 = some b1) (h2 : readBytes (byte s.data.dmem) 0x401ff8 8 = some b2) :
    OReachIn I dX.volRanges ctl h (fun t => t.pc = I.base.exe.addrOf (j + 3) ∧ True) 3 s := by
  letI := I.base.exe.labels; letI := I.base.exe.resolver
  refine oreach_of_seqWpA (Q := fun _ => True) hG (two l) j s hP hR hpc ?_
  obtain ⟨-, hS1, hS2, -⟩ := hS
  refine ⟨⟨rfl, ?_⟩, trivial⟩
  refine wpA_ld64 hS1 (eaddr_atReg0 _ _ _) (by rw [hrcx, bv_toNat_lit _ (by decide)]; exact h1) ?_ ⟨⟨rfl, ?_⟩, trivial⟩
  · rw [hrcx, dX_volRanges]; unfold SpanAvoid; decide
  refine wpA_ld64 (bs := b2) hS2 (eaddr_atReg0 _ _ _) ?_ ?_ ⟨⟨rfl, trivial⟩, trivial⟩
  · simp only [get64_set64_other _ (show Reg64.rsi ≠ .rax by decide)]
    rw [hrsi, bv_toNat_lit _ (by decide)]; exact h2
  · simp only [get64_set64_other _ (show Reg64.rsi ≠ .rax by decide)]
    rw [hrsi, dX_volRanges]; unfold SpanAvoid; decide

/-- **Avoidance is carried through the continuation**: with the second
load across the range's start (`[0x401ffc, 0x402004)`), the sequence has
no `SeqWpA` in the range, though its first load avoids it. -/
theorem two_second_overlaps {I : Image} {l : Kraken.Label} {pc : Int64} {s : MachineData} {b1 b2 : List (BitVec 8)}
    {Q : MachineData → Prop} (hS : Spans I pc (two l))
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 0x402004) (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 0x401ffc)
    (h1 : readBytes (byte s.dmem) 0x402004 8 = some b1) (h2 : readBytes (byte s.dmem) 0x401ffc 8 = some b2) :
    SpanAvoid dX.volRanges (.read (accSpan (s.regs.get64 .rcx) 8)) ∧
      ¬ SeqWpA I (fun _ => False) (SpanAvoid dX.volRanges) Q pc (two l) s := by
  letI := I.exe.labels; letI := I.exe.resolver
  obtain ⟨-, hS1, hS2, -⟩ := hS
  refine ⟨by rw [hrcx, dX_volRanges]; unfold SpanAvoid; decide, fun h => ?_⟩
  have h := h.1.2
  obtain ⟨-, h⟩ := wpA_ld64_inv hS1 (eaddr_atReg0 _ _ _) (by rw [hrcx, bv_toNat_lit _ (by decide)]; exact h1) h
  have h := h.1.2
  obtain ⟨hav, -⟩ := wpA_ld64_inv hS2 (eaddr_atReg0 _ _ _) (by
    simp only [get64_set64_other _ (show Reg64.rsi ≠ .rax by decide)]
    rw [hrsi, bv_toNat_lit _ (by decide)]; exact h2) h
  simp only [get64_set64_other _ (show Reg64.rsi ≠ .rax by decide)] at hav
  rw [hrsi, dX_volRanges] at hav
  revert hav; unfold SpanAvoid; decide

end VerifiedCC.Proof.Emit.QuietInTests
