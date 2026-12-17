/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.OpenTests
import VerifiedCC.Target.LinkTests
import VerifiedCCSpec.Target.X64.Obj
import VerifiedCC.Proof.Emit.Bytes

/-!
# Regression tests of the volatile accesses of the open target semantics

Milestone 4, volatile part (b) (docs/TARGET-SEMANTICS.md, *Volatile
accesses*): the table of volatile accesses (`Open.Image.vol`), the
volatile ranges (`Open.Image.volRanges`), the step of a volatile access
(`Open.Step.vol`) and the side conditions of the ordinary steps
(`Open.Ordinary`, `Open.NoVolTouch`). Each test rejects a mutation of
scripts/mutation_check.py (docs/design/MUTATIONS.md, *Milestone 4,
volatile, part (b)*).

* `outA_records_write`, `outA_records_read`: the lifting lists a granted
  access's span, and forgets to `Out`;
* `touches_bytes`: an access touches a range when they share a byte;
* `unlisted_touch_no_step`: an instruction outside the table that
  accesses a volatile range, on some outcome, has no step at all;
* `tagged_fault_after_access_no_step`, `tagged_fault_after_any_access_no_step`,
  `refused_access_faults`: a fault after a volatile access, or after any
  access of an instruction of the table, has no step; a refused access
  faults;
* `loadLE_bytes`, `loadLE_unmapped`, `vol_write_event_bytes`: the value
  of an access is its bytes little-endian;
* `own_vols`, `linked_vol_table`: a component's entries at symbols'
  labels and at labels of no instruction of its own are dropped, and a
  concrete link's table tags the instruction at its label;
* `linked_vol_load_accesses`, `linked_vol_load_step`: Kraken's step of
  that tagged load, `mov rax, [rip + counter]`, makes no data access or
  exactly the read of `counter`'s eight bytes (its fetch is not one), and
  the open process steps by `Step.vol` with the event of that read and
  the bytes' value;
* `untagged_vol_load_stuck`: the same load linked without its table
  entry, with `counter`'s bytes a volatile range, has no step at all;
* `linked_vol_load_denied_outA`, `linked_vol_load_denied`: with a byte of
  `counter` unmapped, that tagged load's only outcome is the refused read,
  with no access listed, and the open process's only step is to `failHw`,
  with no event;
* `linked_vol_store_step`: a linked, tagged store, `mov [rip + counter],
  rax`, run through Kraken, steps by `Step.vol` with the event of a write
  of eight bytes at `counter` whose value is `rax`, and leaves `rax`'s
  bytes, little-endian, where other bytes were;
* `table_no_silent_step`: an instruction of the table never steps
  silently to a running state;
* `vol_needs_entry`: a volatile event needs an entry of the table, an
  address the boundary does not intercept and a fetchable instruction;
* `vol_write_event`, `vol_read_event`: the event of a write carries the
  bytes after the step, the event of a read those before it;
* `vol_kind_mismatch_no_step`, `vol_width_mismatch_no_step`: a read at a
  write's entry, or an access of another width, has no volatile step;
* `vol_two_accesses_no_step`: an instruction of the table that makes two
  accesses has no volatile step;
* `vols_fit`: the loader assumption asks a volatile object of no C size
  for a positive whole number of elements, an object symbol, and an
  extent in a foreign data piece clear of the other objects;
* `image_vol`, `image_volRanges`: the open process of a link takes its
  table from the link and its ranges from the interface, at the labels'
  addresses (an array of unknown length at its symbol's size);
* `link_vols_ours`, `component_vols`: the link's table is our
  components', which carry their objects';
* `iface_vols`: the interface lists the volatile objects a unit defines
  or uses, at their labels, and no other.
-/

namespace VerifiedCC.Target.OpenVolTests

open VerifiedCC.Target VerifiedCC.Target.Open
open VerifiedCC.Target.X64 (byte)
open VerifiedCC.C (Event AbiVal)

/-- A span `[lo, hi)` of addresses. -/
def sp (lo hi : Nat) (h1 : lo ≤ UInt64.size := by decide) (h2 : hi ≤ UInt64.size := by decide) :
    Std.Rco Kraken.AddressBound :=
  ⟨⟨lo, Nat.lt_succ_of_le h1⟩, ⟨hi, Nat.lt_succ_of_le h2⟩⟩

theorem outA_records_write {Data : Type} (P : Perms) (s : Kraken.MachineState Data) (hw : P.write (sp 16 20)) :
    OutA P (.require_write_access (sp 16 20) fun _ => .done s) (.next s) [.write (sp 16 20)] ∧
      Out P (.require_write_access (sp 16 20) fun _ => .done s) (.next s) :=
  ⟨.writeOk hw (.done s), (OutA.writeOk hw (.done s)).out⟩

theorem outA_records_read {Data : Type} (P : Perms) (s : Kraken.MachineState Data) (hr : P.read (sp 16 20)) :
    OutA P (.require_read_access (sp 16 20) fun _ => .done s) (.next s) [.read (sp 16 20)] :=
  .readOk hr (.done s)

/-- An access touches a range when they share a byte: `[16, 20)` touches
`[19, 24)` and not `[20, 24)`, `[8, 16)` or the empty `[18, 18)` (Codex's
first review of PR #142). -/
theorem touches_bytes (I : Image) (h : I.volRanges = [(19, 24)]) :
    Touches I (.write (sp 16 20)) ∧
      ¬ Touches { I with volRanges := [(20, 24)] } (.write (sp 16 20)) ∧
      ¬ Touches { I with volRanges := [(8, 16)] } (.read (sp 16 20)) ∧
      ¬ Touches { I with volRanges := [(18, 18)] } (.read (sp 16 20)) := by
  refine ⟨⟨_, by rw [h]; exact List.mem_singleton_self _, by decide, by simp [DataAccess.span, sp],
    by simp [DataAccess.span, sp], by simp [DataAccess.span, sp]⟩, ?_, ?_, ?_⟩ <;>
    rintro ⟨r, hr, h0, h1, h2, h3⟩ <;> simp only [List.mem_singleton] at hr <;> subst hr <;>
    simp [DataAccess.span, sp] at h0 h1 h2 h3

/-- **No unlisted access to volatile storage**: at an address the boundary
does not intercept and the table does not list, an instruction one of
whose outcomes accesses a byte of a volatile range has no step (the
ordinary and fault rules ask `Ordinary` or `NoVolTouch`). -/
theorem unlisted_touch_no_step (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap)
    (hni : ¬ Intercepted I ctl s.pc) (hv : I.vol s.pc = none) {o accs a}
    (ho : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs) (ha : a ∈ accs)
    (ht : Touches I a) : ∀ l t, ¬ Step I (.run s ctl h) l t := by
  intro l t hs
  cases hs with
  | exec _ _ hord => exact hord.2 _ _ ho a ha ht
  | vol _ _ hk => rw [hv] at hk; cases hk
  | guard _ _ hu => exact hu.1 _ _ ho a ha ht
  | trap _ _ hu => exact hu.1 _ _ ho a ha ht
  | hwFault _ _ hu => exact hu.1 _ _ ho a ha ht
  | unimpl _ _ hu => exact hu.1 _ _ ho a ha ht
  | extCall h1 _ h3 => exact hni (Or.inl ⟨_, _, h1, h3⟩)
  | retOut h1 => exact hni (Or.inr ⟨_, _, _, _, rfl, h1⟩)

/-- **A fault after a volatile access** (Codex's first review of PR
#142): at an address of the table, an instruction whose outcome is a
fault after a granted access to a volatile range (a `push` from volatile
storage that hits the stack guard, say) has no step: the access was made,
and no rule makes it an event. -/
theorem tagged_fault_after_access_no_step (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap)
    (k : Link.VolAcc) (hk : I.vol s.pc = some k) (hni : ¬ Intercepted I ctl s.pc) {f} {a : DataAccess}
    (hout : ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs →
      o = .fault f ∧ accs = [a])
    (ho : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) [a])
    (ht : Touches I a) : ∀ l t, ¬ Step I (.run s ctl h) l t := by
  intro l t hs
  cases hs with
  | exec _ _ hord => rw [hord.1] at hk; cases hk
  | vol _ _ _ ho' => cases (hout _ _ ho').1
  | guard _ _ hu => exact hu.1 _ _ ho a (List.mem_singleton_self _) ht
  | trap _ _ hu => exact hu.1 _ _ ho a (List.mem_singleton_self _) ht
  | hwFault _ _ hu => exact hu.1 _ _ ho a (List.mem_singleton_self _) ht
  | unimpl _ _ hu => exact hu.1 _ _ ho a (List.mem_singleton_self _) ht
  | extCall h1 _ h3 => exact hni (Or.inl ⟨_, _, h1, h3⟩)
  | retOut h1 => exact hni (Or.inr ⟨_, _, _, _, rfl, h1⟩)

/-- **A fault after a tagged access, to no range** (Codex's second review
of PR #142): at an address of the table, an instruction whose outcome is
a fault after any granted access (its volatile access to an automatic
object, which has no range, then a stack-guard fault) has no step. -/
theorem tagged_fault_after_any_access_no_step (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap)
    (k : Link.VolAcc) (hk : I.vol s.pc = some k) (hni : ¬ Intercepted I ctl s.pc) {f} {a : DataAccess}
    (hout : ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs →
      o = .fault f ∧ accs = [a])
    (ho : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) [a]) :
    ∀ l t, ¬ Step I (.run s ctl h) l t := by
  have hno : ∀ hu : FaultOk I s, False := fun hu => by
    rcases hu.2 with hv | hz
    · rw [hv] at hk; cases hk
    · cases hz _ _ ho
  intro l t hs
  cases hs with
  | exec _ _ hord => rw [hord.1] at hk; cases hk
  | vol _ _ _ ho' => cases (hout _ _ ho').1
  | guard _ _ hu => exact hno hu
  | trap _ _ hu => exact hno hu
  | hwFault _ _ hu => exact hno hu
  | unimpl _ _ hu => exact hno hu
  | extCall h1 _ h3 => exact hni (Or.inl ⟨_, _, h1, h3⟩)
  | retOut h1 => exact hni (Or.inr ⟨_, _, _, _, rfl, h1⟩)

/-- An instruction, of the table or not, whose access is refused faults:
a refused access is not made, and `OutA` lists none. -/
theorem refused_access_faults (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) {f}
    (hni : ¬ Intercepted I ctl s.pc) (hf : X64.Fetch I.base s.pc)
    (hnone : ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs → accs = [])
    (ho : Out (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f))
    (hg : ¬ (X64.GuardFault I.base s.data.dmem f ∧ X64.StackFaultAt I.base s.pc s.data.regs f))
    (hne : f ≠ .invalidOpcode) : Step I (.run s ctl h) none (.failHw s f) :=
  .hwFault hni hf ⟨(fun o accs hoa a ha => by rw [hnone o accs hoa] at ha; cases ha), Or.inr hnone⟩ ho hg hne

/-- The value of a volatile access: the bytes little-endian, `none` if
one is unmapped. -/
theorem loadLE_bytes (m : DataMem) (h0 : byte m 16 = some 1) (h1 : byte m 17 = some 2)
    (h2 : byte m 18 = some 3) (h3 : byte m 19 = some 4) :
    loadLE m 16 4 = some 0x04030201 ∧ loadLE m 16 2 = some 0x0201 := by
  simp [loadLE, h0, h1, h2, h3]

theorem loadLE_unmapped (m : DataMem) (h0 : byte m 16 = some 1) (h1 : byte m 17 = none) :
    loadLE m 16 4 = none := by
  simp [loadLE, h0, h1]

/-- An instruction of the table is no ordinary step: its only step to a
running state is its event. -/
theorem table_no_silent_step (I : Image) (s s' : MachineState) (ctl ctl' : List Ctl) (h h' : Heap)
    (k : Link.VolAcc) (hk : I.vol s.pc = some k) : ¬ Step I (.run s ctl h) none (.run s' ctl' h') := by
  intro hs
  cases hs with
  | exec _ _ hord => rw [hord.1] at hk; cases hk

/-- A volatile event needs an entry of the table at the address, an
address the boundary does not intercept, and directives that may be
fetched there. -/
theorem vol_needs_entry (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (w : Bool) (a : Nat) (v : AbiVal)
    (t : OState) (hs : Step I (.run s ctl h) (some (.vol w a v)) t) :
    (∃ k, I.vol s.pc = some k) ∧ ¬ Intercepted I ctl s.pc ∧ X64.Fetch I.base s.pc := by
  cases hs with
  | vol hni hf hk => exact ⟨⟨_, hk⟩, hni, hf⟩

/-- The event of a volatile write of four bytes at `16`: the value is the
bytes at the span after the step. -/
theorem vol_write_event (I : Image) (s s' : MachineState) (ctl : List Ctl) (h : Heap) (n : Nat)
    (hni : ¬ Intercepted I ctl s.pc) (hf : X64.Fetch I.base s.pc) (hk : I.vol s.pc = some ⟨true, 4⟩)
    (ho : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') [.write (sp 16 20)])
    (hn : loadLE s'.data.dmem 16 4 = some n) :
    Step I (.run s ctl h) (some (.vol true 16 (.mk 32 (BitVec.ofNat 32 n)))) (.run s' ctl h) :=
  .vol hni hf hk ho ⟨rfl, rfl⟩ hn

/-- The event of a volatile write, with the bytes `1, 2, 3, 4` at `16`
after the step: the value `0x04030201`. -/
theorem vol_write_event_bytes (I : Image) (s s' : MachineState) (ctl : List Ctl) (h : Heap)
    (hni : ¬ Intercepted I ctl s.pc) (hf : X64.Fetch I.base s.pc) (hk : I.vol s.pc = some ⟨true, 4⟩)
    (ho : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') [.write (sp 16 20)])
    (h0 : byte s'.data.dmem 16 = some 1) (h1 : byte s'.data.dmem 17 = some 2)
    (h2 : byte s'.data.dmem 18 = some 3) (h3 : byte s'.data.dmem 19 = some 4) :
    Step I (.run s ctl h) (some (.vol true 16 (.mk 32 0x04030201#32))) (.run s' ctl h) :=
  vol_write_event I s s' ctl h _ hni hf hk ho (loadLE_bytes _ h0 h1 h2 h3).1

/-- The event of a volatile read of four bytes at `16`: the value is the
bytes at the span before the step. -/
theorem vol_read_event (I : Image) (s s' : MachineState) (ctl : List Ctl) (h : Heap) (n : Nat)
    (hni : ¬ Intercepted I ctl s.pc) (hf : X64.Fetch I.base s.pc) (hk : I.vol s.pc = some ⟨false, 4⟩)
    (ho : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') [.read (sp 16 20)])
    (hn : loadLE s.data.dmem 16 4 = some n) :
    Step I (.run s ctl h) (some (.vol false 16 (.mk 32 (BitVec.ofNat 32 n)))) (.run s' ctl h) :=
  .vol hni hf hk ho ⟨rfl, rfl⟩ hn

/-- At a write's entry, an instruction whose only accesses are a read
has no volatile step. -/
theorem vol_kind_mismatch_no_step (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (e : Event)
    (t : OState) (hk : I.vol s.pc = some ⟨true, 4⟩) (hni : ¬ Intercepted I ctl s.pc)
    (hacc : ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs →
      accs = [.read (sp 16 20)]) :
    ¬ Step I (.run s ctl h) (some e) t := by
  intro hs
  cases hs with
  | vol _ _ hk' ho hm _ =>
    rw [hk] at hk'; cases hk'
    have := hacc _ _ ho
    simp only [List.cons.injEq, and_true] at this
    subst this
    simp [VolMatch] at hm
  | extCall h1 _ h3 => exact hni (Or.inl ⟨_, _, h1, h3⟩)
  | retOut h1 => exact hni (Or.inr ⟨_, _, _, _, rfl, h1⟩)

/-- At an entry of four bytes, an instruction whose only access is a
write of two bytes has no volatile step. -/
theorem vol_width_mismatch_no_step (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (e : Event)
    (t : OState) (hk : I.vol s.pc = some ⟨true, 4⟩) (hni : ¬ Intercepted I ctl s.pc)
    (hacc : ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs →
      accs = [.write (sp 16 18)]) :
    ¬ Step I (.run s ctl h) (some e) t := by
  intro hs
  cases hs with
  | vol _ _ hk' ho hm _ =>
    rw [hk] at hk'; cases hk'
    have := hacc _ _ ho
    simp only [List.cons.injEq, and_true] at this
    subst this
    simp [VolMatch, sp] at hm
  | extCall h1 _ h3 => exact hni (Or.inl ⟨_, _, h1, h3⟩)
  | retOut h1 => exact hni (Or.inr ⟨_, _, _, _, rfl, h1⟩)

/-- An instruction of the table whose outcomes all make two accesses (a
read-modify-write) has no volatile step. -/
theorem vol_two_accesses_no_step (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (e : Event)
    (t : OState) (k : Link.VolAcc) (_hk : I.vol s.pc = some k) (hni : ¬ Intercepted I ctl s.pc)
    (hacc : ∀ o accs, OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs →
      accs.length = 2) :
    ¬ Step I (.run s ctl h) (some e) t := by
  intro hs
  cases hs with
  | vol _ _ _ ho => exact absurd (hacc _ _ ho) (by simp)
  | extCall h1 _ h3 => exact hni (Or.inl ⟨_, _, h1, h3⟩)
  | retOut h1 => exact hni (Or.inr ⟨_, _, _, _, rfl, h1⟩)

/-- The open process's table: the entry of the label at `pc`. -/
theorem image_vol (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (pc : Int64) (k : Link.VolAcc)
    (hL : L.vols = [("v.0", k)]) (ha : (L.toImage st).addr "v.0" = some pc) :
    (image L st F).vol pc = some k := by
  simp [image, hL, ha]

/-- The open process's volatile ranges: an object of the interface at its
label's address, with its size, or, without one, its symbol's. -/
theorem image_volRanges (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (a b : Int64)
    (hF : F.vols = [("x", .size 4), ("y", .elems 4)]) (hsy : L.symbols = [{ name := "y", func := false, size := 12 }])
    (hx : (L.toImage st).addr "x" = some a) (hy : (L.toImage st).addr "y" = some b) :
    (image L st F).volRanges =
      [(a.toBitVec.toNat, a.toBitVec.toNat + 4), (b.toBitVec.toNat, b.toBitVec.toNat + 12)] := by
  simp [image, volRangesOf, hF, hx, hy, symSize, hsy]

/-- **The loader assumption on volatile extents** (`volsFit`; Codex's
third and fourth reviews of PR #142): an object `z` of no C size, of
`int` elements, needs a positive symbol size that is a multiple of 4, an
object symbol, and, at an address, an extent inside a foreign piece that
is not `.text` and clear of the declared object `w`, of the other such
object `v`, and of `v` as a declaration of no size that is not volatile
(`F.objAligns`, at its symbol's size; Codex's fifth review); one with a C size, and an interface with no volatile object,
need nothing. `vfL sz pc` has `z` of symbol size `sz` (a function if
`fn`), in a 16-byte piece at `0x1000` with `w` at offset 4 and `v` at
offset 12 (no piece if `pc` is `none`). -/
def vfL (sz : Nat) (pc : Option (Bool × Link.SecKind)) (fn : Bool := false) : Link.Linked :=
  { relro := [], pieces := match pc with
      | some (foreign, kind) => [{ Link.opaquePiece kind 0x1000 16 [("z", 0), ("w", 4), ("v", 12)] with foreign }]
      | none => [],
    externs := [], exported := [], envRet := "",
    symbols := [{ name := "z", func := fn, size := sz }, { name := "v", func := false, size := 4 }] }

def vfF : Iface := { ext := [], entries := [], vols := [("z", .elems 4), ("x", .size 4)] }

theorem vols_fit :
    volsFit (vfL 0 none) vfF = false ∧ volsFit (vfL 6 none) vfF = false ∧
      volsFit (vfL 8 none) vfF = true ∧ volsFit (vfL 8 none true) vfF = false ∧
      volsFit (vfL 0 none) { vfF with vols := [("x", .size 4)] } = true ∧
      volsFit (vfL 0 none) { vfF with vols := [] } = true := by
  decide

theorem vols_fit_placed :
    volsFit (vfL 4 (some (true, .data))) { vfF with objs := [("w", 4, 4)] } = true ∧
      volsFit (vfL 8 (some (true, .data))) { vfF with objs := [("w", 4, 4)] } = false ∧
      volsFit (vfL 8 (some (true, .data))) vfF = true ∧
      volsFit (vfL 20 (some (true, .data))) vfF = false ∧
      volsFit (vfL 8 (some (true, .text))) vfF = false ∧
      volsFit (vfL 8 (some (false, .data))) vfF = false ∧
      volsFit (vfL 4 (some (true, .data))) { vfF with vols := [("z", .elems 4), ("v", .elems 4)] } = true ∧
      volsFit (vfL 16 (some (true, .data))) { vfF with vols := [("z", .elems 4), ("v", .elems 4)] } = false ∧
      volsFit (vfL 16 (some (true, .data))) { vfF with objAligns := [("z", 4, 4), ("v", 4, 4)] } = false ∧
      volsFit (vfL 16 (some (true, .data))) { vfF with objs := [("v", 4, 4)], objAligns := [("v", 4, 4)] } = false ∧
      volsFit (vfL 12 (some (true, .data))) { vfF with objAligns := [("z", 4, 4), ("v", 4, 4)] } = true := by
  decide +kernel

/-- **Complete volatile objects and declarations of no size** (Codex's
sixth review of PR #142): a volatile object with a C size (`w`, 4 bytes
at offset 4 of `vfL`'s piece, or 12 bytes, to the piece's end) must be
clear of `v`, an array of unknown length that no declaration completes
and that is not volatile (`F.objAligns`, at its symbol's size, 4 bytes
at offset 12), and a declaration of no size whose symbol has size zero
(`z` in `vfL 0`) fails it, beside a volatile object of either kind: the
symbol table does not give its extent; so does one whose symbol's size
is not a whole number of its elements (`z` of 2 bytes with `int`
elements, a declaration `int z[];` of no definition, Codex's seventh review; with 2-byte
elements it passes). -/
theorem vols_fit_complete :
    volsFit (vfL 4 (some (true, .data))) { vfF with vols := [("w", .size 4)], objs := [("w", 4, 4)], objAligns := [("v", 4, 4)] } = true ∧
      volsFit (vfL 4 (some (true, .data))) { vfF with vols := [("w", .size 12)], objs := [("w", 12, 4)], objAligns := [("v", 4, 4)] } = false ∧
      volsFit (vfL 4 (some (true, .data))) { vfF with vols := [("w", .size 4)], objs := [("w", 4, 4)], objAligns := [("z", 4, 4)] } = true ∧
      volsFit (vfL 0 (some (true, .data))) { vfF with vols := [("w", .size 4)], objs := [("w", 4, 4)], objAligns := [("z", 4, 4)] } = false ∧
      volsFit (vfL 4 (some (true, .data))) { vfF with vols := [("v", .elems 4)], objAligns := [("z", 4, 4)] } = true ∧
      volsFit (vfL 0 (some (true, .data))) { vfF with vols := [("v", .elems 4)], objAligns := [("z", 4, 4)] } = false ∧
      volsFit (vfL 2 (some (true, .data))) { vfF with vols := [("w", .size 4)], objs := [("w", 4, 4)], objAligns := [("z", 4, 2)] } = true ∧
      volsFit (vfL 2 (some (true, .data))) { vfF with vols := [("w", .size 4)], objs := [("w", 4, 4)], objAligns := [("z", 4, 4)] } = false := by
  decide +kernel

/-- The link's table is our components' (a foreign component's entries
are ignored). -/
theorem link_vols_ours (cs : List Link.Component) (envRet : Label) (L : Link.Linked)
    (h : Link.link cs envRet = .ok L) : L.vols = (cs.filter (!·.foreign)).flatMap Link.Component.ownVols := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → L = x := by
    intro b _ x e h
    by_cases hb : b
    · simp only [hb, ite_true, Except.ok.injEq] at h; exact h.symm
    · simp [hb] at h
  unfold Link.link at h
  rw [key _ _ _ h]

/-- A component's own entries (Codex's first and second reviews of PR
#142): at the local label `.Lv` of an instruction, not at the label of the
symbol `f`, which resolution erases when `f` is preempted, nor at `g`, no
label of the component, nor at `.Ls`, a label of nonzero size (not the
address of the instruction after it; Codex's fourth review), nor at
`.Ld`, a label of data, nor at `.Lend`, the end of the piece (the address
of whatever follows it). -/
def ovPiece : Link.Piece where
  foreign := false
  kind := .text
  base := 0
  dirs := [⟨.label "f", 0⟩, ⟨.instr LinkTests.retI, 1⟩, ⟨.label ".Lv", 0⟩, ⟨.instr LinkTests.retI, 1⟩,
    ⟨.label ".Ls", 1⟩, ⟨.instr LinkTests.retI, 1⟩, ⟨.label ".Ld", 0⟩, ⟨.byteArray ⟨#[0x90]⟩, 1⟩, ⟨.label ".Lend", 0⟩]

def ovComp : Link.Component :=
  { relro := [], foreign := false,
    pieces := [ovPiece],
    defs := [{ name := "f" }],
    vols := [("f", ⟨true, 4⟩), (".Lv", ⟨false, 4⟩), (".Ls", ⟨false, 4⟩), ("g", ⟨true, 1⟩), (".Ld", ⟨true, 1⟩), (".Lend", ⟨true, 8⟩)] }

theorem own_vols : ovComp.ownVols = [(".Lv", ⟨false, 4⟩)] := by decide +kernel

/-- **The table of a concrete link** (Codex's second review of PR #142):
LinkTests' unit with the load of `counter` at `0x401005` tagged `.Lv0`, a
read of eight bytes, beside entries at the symbol `main` and at the end
of its code, `.Lend`. The link keeps the load's entry only, at
`0x401005`, so the open process lists the load and no other address
(neither the call at `main` nor the address after the code). -/
def volText : Link.Piece where
  foreign := false
  kind := .text
  base := 0x401000
  dirs := [⟨.label "main", 0⟩, ⟨.instr LinkTests.callI, 5⟩, ⟨.label ".Lv0", 0⟩, ⟨.instr LinkTests.loadI, 7⟩,
    ⟨.instr LinkTests.retI, 1⟩, ⟨.label ".Lend", 0⟩]

def volUnitA : Link.Component :=
  { LinkTests.unitA with
    pieces := volText :: LinkTests.unitA.pieces.tail,
    vols := [(".Lv0", ⟨false, 8⟩), ("main", ⟨false, 1⟩), (".Lend", ⟨true, 8⟩)] }

def volLink : Except (List Link.LinkError) Link.Linked := Link.link [volUnitA, LinkTests.libc] LinkTests.envRetL

theorem vol_link_facts :
    (match volLink with
      | .ok L => L.vols == [(".Lv0", ⟨false, 8⟩)] && L.addr ".Lv0" == some (Int64.ofNat 0x401005)
      | .error _ => false) = true := by
  decide +kernel

theorem linked_vol_table (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L) :
    (image L st F).vol (Int64.ofNat 0x401005) = some ⟨false, 8⟩ ∧
      ∀ pc, pc ≠ Int64.ofNat 0x401005 → (image L st F).vol pc = none := by
  have h := vol_link_facts
  rw [hL] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hv, ha⟩ := h
  have ha' : (L.toImage st).addr ".Lv0" = some (Int64.ofNat 0x401005) := by
    rw [X64.Image.addr]; exact (L.addr_eq _).trans ha
  refine ⟨by simp [image, hv, ha'], fun pc hpc => ?_⟩
  simp [image, hv, ha']
  exact Ne.symm hpc

/-- A compiled unit's component carries its table. -/
theorem component_vols (o : VerifiedCC.Backend.X64.Object) (bases : List Nat) : (o.component bases).vols = o.vols := rfl

open LeanCFrontend LeanCFrontend.Ast OpenTests

def volIntTy : QualType := .mk (.int .int) { volatile := true } none
def volArrTy : QualType := .mk (.array volIntTy (.fixed 2)) {} none

def gv (n : String) (t : QualType) (l : Linkage) (st : DefStatus) : GlobalVar :=
  { name := n, symbol := n, type := t, linkage := l, status := st, threadLocal := false, align := 4, loc := default }

/-- Unit `t0` defines `volatile int r;`, `static volatile int a[2];` and
`int plain;`, and declares, without defining them, a `volatile int unused`,
which no unit uses, and `volatile int ext[]` and `volatile int ext2[]`,
whose addresses the definitions `volatile int *p = ext;` and
`volatile int *p2 = ext2;` take; unit `t1` declares `volatile int
ext[3]`, which completes `ext`, and does not use it. -/
def volUnits : C.Linked :=
  { target := Target.x86_64_linux,
    profile := fun _ => VerifiedCC.C.Profile.base,
    units := [{ prog #[] with globals := #[gv "r" volIntTy .external .tentative, gv "a" volArrTy .internal .tentative,
      gv "plain" intTy .external .tentative, gv "unused" volIntTy .external .declaration,
      gv "ext" (.mk (.array volIntTy .incomplete) {} none) .external .declaration,
      { gv "p" (.mk (.pointer volIntTy) {} none) .external .definition with
        init := some { typed := .zero, flat := #[.addr "ext" 0] } },
      gv "ext2" (.mk (.array volIntTy .incomplete) {} none) .external .declaration,
      { gv "p2" (.mk (.pointer volIntTy) {} none) .external .definition with
        init := some { typed := .zero, flat := #[.addr "ext2" 0] } }] },
      { prog #[] with globals := #[gv "ext" (.mk (.array volIntTy (.fixed 3)) {} none) .external .declaration] }] }

/-- The volatile objects of the interface: `r` at its name, the array `a`
(of volatile elements) at its unit-qualified label, the used declaration
`ext` at the size `t1`'s declaration completes it to, the used `ext2`,
of unknown size (its range takes its symbol's size, a whole number of
4-byte elements, `image_volRanges`, `vols_fit`),
and neither the ordinary `plain` nor the unused declarations. -/
theorem iface_vols :
    (ifaceOf volUnits ["t0", "t1"]).vols =
      [("r", .size 4), ("t0.a", .size 8), ("ext", .size 12), ("ext2", .elems 4)] := by
  decide +kernel


/-- Kraken's access check of `n` bytes at `a`, when they do not wrap: the
single span `[a, a + n)` (as `TargetTests.require_access_eq`). -/
theorem require_access_eq' {acc : Std.Rco Kraken.AddressBound → (Unit → Kraken.Effects MachineData) → Kraken.Effects MachineData}
    (a : BitVec 64) (n : UInt64) (ok : Unit → Kraken.Effects MachineData) (hA : a.toNat + n.toNat ≤ 2 ^ 64) :
    Kraken.require_access acc a n ok =
      acc ⟨a.toFin.castSucc, ⟨a.toNat + n.toNat, by simp only [UInt64.size]; omega⟩⟩ ok := by
  unfold Kraken.require_access
  rw [dite_eq_left (by simpa [UInt64.size] using hA)]; rfl

/-- The linked load of `volLink`: the directives at `.Lv0` (`0x401005`),
the address of `counter` and the code's hull. -/
theorem vol_link_load_facts :
    (match volLink with
      | .ok L => decide ((LinkTests.dirsAt L.exe (Int64.ofNat 0x401005)).map (·.directive) =
            [.label ".Lv0", .instr LinkTests.loadI]) &&
          (LinkTests.dirsAt L.exe (Int64.ofNat 0x401005)).map (·.size) == [0, 7] &&
          L.addr "counter" == some (Int64.ofNat 0x403000) &&
          L.hull .text == (0x401000, 0x401020)
      | .error _ => false) = true := by
  decide +kernel

theorem vol_link_load_at (L : Link.Linked) (hL : volLink = .ok L) :
    L.exe.directivesAtAddress (Int64.ofNat 0x401005) = [⟨.label ".Lv0", 0⟩, ⟨.instr LinkTests.loadI, 7⟩] ∧
      L.exe.labels.label? "counter" = some (Int64.ofNat 0x403000) ∧ L.hull .text = (0x401000, 0x401020) := by
  have h := vol_link_load_facts
  rw [hL] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hn⟩, ha⟩, hh⟩ := h
  refine ⟨?_, (L.addr_eq _).trans ha, hh⟩
  rw [LinkTests.dirsAt_eq, LinkTests.sized_eta (LinkTests.dirsAt L.exe _), hd, hn]; rfl

/-- The address the load reads: `rip + (counter - .)`, with `rip` after
the instruction, is `counter`'s. -/
theorem vol_load_addr :
    BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
        ((Int64.ofNat 0x401005 + Int64.ofNat 0 + Int64.ofNat 7).toInt + 0 +
          (Int64.ofNat 0x403000 - (Int64.ofNat 0x401005 + Int64.ofNat 0 + Int64.ofNat 7)).toInt)) =
      BitVec.ofNat 64 0x403000 := by
  decide

/-- **Kraken runs the linked, tagged load** (Codex's sixth review of PR
#142): the instruction at `.Lv0` (`0x401005`) of `volLink`, `mov rax,
[rip + counter]`, makes on every outcome either no data access (its
fetch refused) or exactly one, the read of the eight bytes of `counter`
at `0x403000`. The fetch is not a data access. -/
theorem linked_vol_load_accesses (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L)
    (s : MachineState) (hpc : s.pc = Int64.ofNat 0x401005) :
    ∀ o accs, OutA ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done) o accs →
      accs = [] ∨ accs = [.read (sp 0x403000 0x403008)] := by
  obtain ⟨hat, hl, -⟩ := vol_link_load_at L hL
  intro o accs ho
  simp only [image, Link.Linked.toImage] at ho
  unfold Executable.step at ho
  rw [hpc, hat] at ho
  simp only [Directives.interp, Directive.interp, Instr.interp, LinkTests.loadI] at ho
  cases ho with
  | execBad _ => exact .inl rfl
  | execOk _ h =>
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp,
      ConstExpr.interp!, Kraken.Labels.label!_of_label? hl] at h
    rw [vol_load_addr, require_access_eq' _ _ _ (by decide)] at h
    cases h with
    | readBad _ => exact .inl rfl
    | readOk _ h =>
      refine .inr ?_
      revert h
      cases Mem.loadInt s.data.dmem (4206592#64) Width.W64.bytes <;> intro h <;>
        simp only [MachineData.set] at h <;> cases h <;> rfl

/-- **The linked, tagged load is a volatile event** (Codex's sixth review
of PR #142): run from `.Lv0` with `counter`'s eight bytes mapped, the
open process of `volLink` steps by `Step.vol`, with the event of a read
of eight bytes at `0x403000` whose value is those bytes, little-endian,
before the step. -/
theorem linked_vol_load_step (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x401005)
    (hni : ¬ Intercepted (image L st F) ctl s.pc) (hm : X64.SpanMapped s.data.dmem (sp 0x403000 0x403008))
    {i : Int} (hi : Mem.loadInt s.data.dmem (BitVec.ofNat 64 0x403000) 8 = some i)
    {n : Nat} (hn : loadLE s.data.dmem 0x403000 8 = some n) :
    ∃ s', Step (image L st F) (.run s ctl h) (some (.vol false 0x403000 (.mk 64 (BitVec.ofNat 64 n)))) (.run s' ctl h) := by
  obtain ⟨hat, hl, hh⟩ := vol_link_load_at L hL
  have he : (image L st F).base.exe = L.exe := rfl
  have hcode : (image L st F).base.codeLo = 0x401000 ∧ (image L st F).base.codeHi = 0x401020 := by
    constructor <;> simp [image, Link.Linked.toImage, hh]
  have hf : X64.Fetch (image L st F).base s.pc := by
    rw [hpc]
    refine ⟨⟨⟨.instr LinkTests.loadI, 7⟩, ?_, ?_, ?_⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
    · rw [he, hat]; simp
    · exact ⟨LinkTests.loadI, rfl⟩
    · decide
    · rw [he, hat] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · cases hi
      · decide
    · rw [he, hat] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · intro _ _ _ _; rfl
      · exact absurd rfl (hn LinkTests.loadI)
    · rw [he, hat] at hd
      rw [hcode.1, hcode.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
  have ho : ∃ s', OutA ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
      (.next s') [.read (sp 0x403000 0x403008)] := by
    rw [he]
    unfold Executable.step
    rw [hpc, hat]
    simp only [Directives.interp, Directive.interp, Instr.interp, LinkTests.loadI]
    refine ⟨?s, OutA.execOk ?hx ?hk⟩
    case hx =>
      show X64.Image.canExec _ _
      simp only [X64.Image.canExec, hcode.1, hcode.2]
      decide
    case hk =>
      simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp,
        ConstExpr.interp!, Kraken.Labels.label!_of_label? hl]
      rw [vol_load_addr, require_access_eq' _ _ _ (by decide)]
      refine .readOk hm ?_
      simp only [show Width.W64.bytes = 8 from rfl, hi, MachineData.set]
      exact .done _
  obtain ⟨s', ho⟩ := ho
  exact ⟨s', Step.vol (k := ⟨false, 8⟩) hni hf (by rw [hpc]; exact (linked_vol_table L st F hL).1) ho ⟨rfl, rfl⟩ hn⟩

/-- The same load, linked untagged (LinkTests' `fixtureL`: `unitA`, whose
load at `0x401005` has no table entry, with `libc`): the directives at
`0x401005`, the address of `counter`, the code's hull, and an empty
table. -/
theorem untagged_load_facts :
    (LinkTests.dirsAt LinkTests.fixtureL.exe (Int64.ofNat 0x401005)).map (·.directive) = [.instr LinkTests.loadI] ∧
      (LinkTests.dirsAt LinkTests.fixtureL.exe (Int64.ofNat 0x401005)).map (·.size) = [7] ∧
      LinkTests.fixtureL.addr "counter" = some (Int64.ofNat 0x403000) ∧
      LinkTests.fixtureL.hull .text = (0x401000, 0x401020) ∧ LinkTests.fixtureL.vols.isEmpty = true := by
  decide +kernel

/-- An interface whose volatile ranges are `counter`'s eight bytes. -/
def uvF : Iface := { ext := [], entries := [], vols := [("counter", .size 8)] }

/-- **Without its table entry the same load is stuck** (Codex's seventh
review of PR #142): linked untagged, with `counter`'s eight bytes a
volatile range of the interface, the load at `0x401005` has an outcome
reading them (its fetch granted, the bytes mapped), and so the open
process has no step at all from it (`unlisted_touch_no_step`): neither an
ordinary step nor a volatile one, as the table lists nothing there. -/
theorem untagged_vol_load_stuck (st : Link.Linked.Stack) (s : MachineState) (ctl : List Ctl) (h : Heap)
    (hpc : s.pc = Int64.ofNat 0x401005) (hni : ¬ Intercepted (image LinkTests.fixtureL st uvF) ctl s.pc)
    (hm : X64.SpanMapped s.data.dmem (sp 0x403000 0x403008)) :
    ∀ l t, ¬ Step (image LinkTests.fixtureL st uvF) (.run s ctl h) l t := by
  obtain ⟨hd, hn, ha, hh, hv⟩ := untagged_load_facts
  have hat : LinkTests.fixtureL.exe.directivesAtAddress (Int64.ofNat 0x401005) = [⟨.instr LinkTests.loadI, 7⟩] := by
    rw [LinkTests.dirsAt_eq, LinkTests.sized_eta (LinkTests.dirsAt LinkTests.fixtureL.exe _), hd, hn]; rfl
  have hl : LinkTests.fixtureL.exe.labels.label? "counter" = some (Int64.ofNat 0x403000) :=
    (LinkTests.fixtureL.addr_eq _).trans ha
  have ha' : (LinkTests.fixtureL.toImage st).addr "counter" = some (Int64.ofNat 0x403000) := by
    rw [X64.Image.addr]; exact hl
  have he : (image LinkTests.fixtureL st uvF).base.exe = LinkTests.fixtureL.exe := rfl
  have hcode : (image LinkTests.fixtureL st uvF).base.codeLo = 0x401000 ∧
      (image LinkTests.fixtureL st uvF).base.codeHi = 0x401020 := by
    constructor <;> simp [image, Link.Linked.toImage, hh]
  have hvol : (image LinkTests.fixtureL st uvF).vol s.pc = none := by
    simp only [image, List.isEmpty_iff.mp hv, List.find?_nil, Option.map_none]
  have ho : ∃ o, OutA ((image LinkTests.fixtureL st uvF).base.perms s.data.dmem)
      (Executable.step (image LinkTests.fixtureL st uvF).base.exe s .done) o [.read (sp 0x403000 0x403008)] := by
    rw [he]
    unfold Executable.step
    rw [hpc, hat]
    simp only [Directives.interp, Directive.interp, Instr.interp, LinkTests.loadI]
    have hx : ((image LinkTests.fixtureL st uvF).base.perms s.data.dmem).exec
        (Int64.ofNat 0x401005...Int64.ofNat 0x401005 + Int64.ofNat 7) := by
      show X64.Image.canExec _ _
      simp only [X64.Image.canExec, hcode.1, hcode.2]
      decide
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp,
      ConstExpr.interp!, Kraken.Labels.label!_of_label? hl]
    rw [show BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
        ((Int64.ofNat 0x401005 + Int64.ofNat 7).toInt + 0 +
          (Int64.ofNat 0x403000 - (Int64.ofNat 0x401005 + Int64.ofNat 7)).toInt)) =
        BitVec.ofNat 64 0x403000 by decide]
    rw [require_access_eq' _ _ _ (by decide)]
    cases hi : Mem.loadInt s.data.dmem (BitVec.ofNat 64 0x403000) 8 with
    | some i =>
      refine ⟨?o, OutA.execOk hx (.readOk hm ?k)⟩
      case k =>
        simp only [MachineData.set]
        exact .done _
    | none =>
      refine ⟨?o₂, OutA.execOk hx (.readOk hm ?k₂)⟩
      case k₂ => exact .nonmemLoad _ _ _ _
  obtain ⟨o, ho⟩ := ho
  refine unlisted_touch_no_step _ s ctl h hni hvol ho (List.mem_singleton_self _) ?_
  refine ⟨(0x403000, 0x403008), ?_, by decide, by decide, by decide, by decide⟩
  simp [image, volRangesOf, uvF, ha']

/-- The linked, tagged load of `volLink` is fetchable at `.Lv0`. -/
theorem linked_vol_load_fetch (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L) :
    X64.Fetch (image L st F).base (Int64.ofNat 0x401005) := by
  obtain ⟨hat, -, hh⟩ := vol_link_load_at L hL
  have he : (image L st F).base.exe = L.exe := rfl
  have hcode : (image L st F).base.codeLo = 0x401000 ∧ (image L st F).base.codeHi = 0x401020 := by
    constructor <;> simp [image, Link.Linked.toImage, hh]
  refine ⟨⟨⟨.instr LinkTests.loadI, 7⟩, ?_, ?_, ?_⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
  · rw [he, hat]; simp
  · exact ⟨LinkTests.loadI, rfl⟩
  · decide
  · rw [he, hat] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hi
    · decide
  · rw [he, hat] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro _ _ _ _; rfl
    · exact absurd rfl (hn LinkTests.loadI)
  · rw [he, hat] at hd
    rw [hcode.1, hcode.2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide

/-- **A denied tagged load makes no access** (Codex's eighth review of PR
#142): with the first byte of `counter` unmapped, every outcome of
Kraken's step of the linked, tagged load is the refused read of its eight
bytes, and lists no data access (the refused span is not recorded). -/
theorem linked_vol_load_denied_outA (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L)
    (s : MachineState) (hpc : s.pc = Int64.ofNat 0x401005) (hb : byte s.data.dmem 0x403000 = none) :
    ∀ o accs, OutA ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done) o accs →
      o = .fault (.noRead (sp 0x403000 0x403008)) ∧ accs = [] := by
  obtain ⟨hat, hl, hh⟩ := vol_link_load_at L hL
  have hcode : (image L st F).base.codeLo = 0x401000 ∧ (image L st F).base.codeHi = 0x401020 := by
    constructor <;> simp [image, Link.Linked.toImage, hh]
  intro o accs ho
  have he : (image L st F).base.exe = L.exe := rfl
  rw [he] at ho
  unfold Executable.step at ho
  rw [hpc, hat] at ho
  simp only [Directives.interp, Directive.interp, Instr.interp, LinkTests.loadI] at ho
  cases ho with
  | execBad hx =>
    refine absurd ?_ hx
    show X64.Image.canExec _ _
    simp only [X64.Image.canExec, hcode.1, hcode.2]
    decide
  | execOk _ h =>
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp,
      ConstExpr.interp!, Kraken.Labels.label!_of_label? hl] at h
    rw [vol_load_addr, require_access_eq' _ _ _ (by decide)] at h
    cases h with
    | readBad _ => exact ⟨rfl, rfl⟩
    | readOk hp _ =>
      have := hp 0x403000 (by decide) (by decide)
      rw [hb] at this; cases this

/-- **The denied tagged load faults with no volatile event** (Codex's
eighth review of PR #142): with the first byte of `counter` unmapped and
outside the guard, the open process of `volLink` at `.Lv0` steps to
`failHw` with the refused read, and every step it has from there is that
one, with no event. -/
theorem linked_vol_load_denied (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x401005)
    (hni : ¬ Intercepted (image L st F) ctl s.pc) (hb : byte s.data.dmem 0x403000 = none)
    (hg : ¬ (st.guardLo ≤ 0x403000 ∧ 0x403000 < st.stackLo)) :
    Step (image L st F) (.run s ctl h) none (.failHw s (.noRead (sp 0x403000 0x403008))) ∧
      ∀ e t, Step (image L st F) (.run s ctl h) e t → e = none ∧ t = .failHw s (.noRead (sp 0x403000 0x403008)) := by
  have hout := linked_vol_load_denied_outA L st F hL s hpc hb
  have hf : X64.Fetch (image L st F).base s.pc := hpc ▸ linked_vol_load_fetch L st F hL
  have hfo : FaultOk (image L st F) s :=
    ⟨(fun o accs ho a ha _ => by rw [(hout o accs ho).2] at ha; cases ha),
      .inr fun o accs ho => (hout o accs ho).2⟩
  have hng : ¬ X64.GuardFault (image L st F).base s.data.dmem (.noRead (sp 0x403000 0x403008)) := by
    rintro ⟨a, h1, h2, h3, h4, h5, h6⟩
    have h1' : 0x403000 ≤ a := by simpa [sp] using h1
    have ha : a = 0x403000 := by
      rcases Nat.lt_or_ge 0x403000 a with hlt | hge
      · have := h4 0x403000 (by simp [sp]) hlt
        rw [hb] at this; cases this
      · omega
    subst ha
    exact hg ⟨h5, h6⟩
  have hO : Out ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
      (.fault (.noRead (sp 0x403000 0x403008))) := by
    -- An outcome exists (`Out.exists`, or from the tree); here, its accesses list.
    obtain ⟨o, accs, ho⟩ : ∃ o accs, OutA ((image L st F).base.perms s.data.dmem)
        (Executable.step (image L st F).base.exe s .done) o accs := by
      obtain ⟨o, ho⟩ := Out.exists ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
      obtain ⟨accs, ho'⟩ := ho.outA
      exact ⟨o, accs, ho'⟩
    have := (hout o accs ho).1
    subst this
    exact ho.out
  refine ⟨.hwFault hni hf hfo hO (fun hgs => hng hgs.1) (by simp), fun e t hs => ?_⟩
  cases hs with
  | exec _ _ _ ho' =>
    obtain ⟨accs, ho'⟩ := ho'.outA
    cases (hout _ _ ho').1
  | vol _ _ _ ho' => cases (hout _ _ ho').2
  | guard _ _ _ ho' hgf => obtain ⟨accs, ho'⟩ := ho'.outA; cases (hout _ _ ho').1; exact absurd hgf hng
  | trap _ _ _ ho' => obtain ⟨accs, ho'⟩ := ho'.outA; cases (hout _ _ ho').1
  | hwFault _ _ _ ho' =>
    obtain ⟨accs, ho'⟩ := ho'.outA
    cases (hout _ _ ho').1
    exact ⟨rfl, rfl⟩
  | unimpl _ _ _ ho' => obtain ⟨accs, ho'⟩ := ho'.outA; cases (hout _ _ ho').1
  | extCall h1 _ h3 => exact absurd (Or.inl ⟨_, _, h1, h3⟩) hni
  | retOut h1 => exact absurd (Or.inr ⟨_, _, _, _, rfl, h1⟩) hni

/-- `mov [rip + counter], rax`: the store of the store fixture. -/
def storeI : Instr := .regular .W64 .W64 (.mov (.mem
    { base := some .rip, idx := none, disp := .sub (.label "counter") .after_current_instruction, seg := none })
    (.reg (.low .rax .W64))) false

/-- LinkTests' unit with the load replaced by `storeI`, tagged `.Ls0`, a
write of eight bytes. -/
def volStoreText : Link.Piece where
  foreign := false
  kind := .text
  base := 0x401000
  dirs := [⟨.label "main", 0⟩, ⟨.instr LinkTests.callI, 5⟩, ⟨.label ".Ls0", 0⟩, ⟨.instr storeI, 7⟩,
    ⟨.instr LinkTests.retI, 1⟩]

def volStoreUnit : Link.Component :=
  { LinkTests.unitA with pieces := volStoreText :: LinkTests.unitA.pieces.tail, vols := [(".Ls0", ⟨true, 8⟩)] }

def volStoreLink : Except (List Link.LinkError) Link.Linked :=
  Link.link [volStoreUnit, LinkTests.libc] LinkTests.envRetL

/-- The store fixture's link: the directives at `.Ls0` (`0x401005`), the
address of `counter`, the hulls of the code and the read-only data, and
the table. -/
theorem vol_store_facts :
    (match volStoreLink with
      | .ok L => decide ((LinkTests.dirsAt L.exe (Int64.ofNat 0x401005)).map (·.directive) =
            [.label ".Ls0", .instr storeI]) &&
          (LinkTests.dirsAt L.exe (Int64.ofNat 0x401005)).map (·.size) == [0, 7] &&
          L.addr "counter" == some (Int64.ofNat 0x403000) &&
          L.hull .text == (0x401000, 0x401020) &&
          L.hull .rodata == (0x402000, 0x402003) &&
          L.vols == [(".Ls0", ⟨true, 8⟩)] && L.addr ".Ls0" == some (Int64.ofNat 0x401005) &&
          L.relro == []
      | .error _ => false) = true := by
  decide +kernel

theorem vol_store_at (L : Link.Linked) (hL : volStoreLink = .ok L) :
    L.exe.directivesAtAddress (Int64.ofNat 0x401005) = [⟨.label ".Ls0", 0⟩, ⟨.instr storeI, 7⟩] ∧
      L.exe.labels.label? "counter" = some (Int64.ofNat 0x403000) ∧ L.hull .text = (0x401000, 0x401020) ∧
      L.hull .rodata = (0x402000, 0x402003) ∧ L.vols = [(".Ls0", ⟨true, 8⟩)] ∧
      L.addr ".Ls0" = some (Int64.ofNat 0x401005) ∧ L.relro = [] := by
  have h := vol_store_facts
  rw [hL] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hn⟩, ha⟩, hh⟩, hr⟩, hv⟩, hla⟩, hre⟩ := h
  refine ⟨?_, (L.addr_eq _).trans ha, hh, hr, hv, hla, hre⟩
  rw [LinkTests.dirsAt_eq, LinkTests.sized_eta (LinkTests.dirsAt L.exe _), hd, hn]; rfl

/-- The successor of the store: `counter`'s eight bytes are `rax`'s. -/
def storeNext (s : MachineState) : MachineState :=
  let v := (s.data.regs.get (Reg.low Reg64.rax Width.W64)).toInt
  { data := { s.data with dmem := Mem.storeInt s.data.dmem (BitVec.ofNat 64 0x403000) 8 v },
    pc := Int64.ofNat 0x401005 + Int64.ofNat 0 + Int64.ofNat 7 }

/-- **Kraken runs the linked, tagged store** (Codex's eighth review of PR
#142): `mov [rip + counter], rax` at `.Ls0` (`0x401005`) of
`volStoreLink`, a write of eight bytes in the table, with `rax`
`0x1122334455667788` and `counter`'s eight bytes mapped, writable and
zero before the step. The open process steps by `Step.vol` with the event
of a write of eight bytes at `0x403000` whose value is `rax`, and the
successor's bytes at `counter` are `rax`'s, little-endian, none of them
the zero that was there. -/
theorem linked_vol_store_step (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volStoreLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x401005)
    (hni : ¬ Intercepted (image L st F) ctl s.pc)
    (hrax : s.data.regs.get (Reg.low Reg64.rax Width.W64) = 0x1122334455667788#64)
    (hm0 : ∀ a, 0x403000 ≤ a → a < 0x403008 → byte s.data.dmem a = some 0) :
    ∃ s', Step (image L st F) (.run s ctl h) (some (.vol true 0x403000 (.mk 64 0x1122334455667788#64)))
        (.run s' ctl h) ∧
      (List.range 8).map (fun i => byte s'.data.dmem (0x403000 + i)) =
        [some 0x88, some 0x77, some 0x66, some 0x55, some 0x44, some 0x33, some 0x22, some 0x11] := by
  obtain ⟨hat, hl, hh, hr, hv, hla, hre⟩ := vol_store_at L hL
  have he : (image L st F).base.exe = L.exe := rfl
  have hcode : (image L st F).base.codeLo = 0x401000 ∧ (image L st F).base.codeHi = 0x401020 := by
    constructor <;> simp [image, Link.Linked.toImage, hh]
  have hf : X64.Fetch (image L st F).base s.pc := by
    rw [hpc]
    refine ⟨⟨⟨.instr storeI, 7⟩, ?_, ?_, ?_⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
    · rw [he, hat]; simp
    · exact ⟨storeI, rfl⟩
    · decide
    · rw [he, hat] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · cases hi
      · decide
    · rw [he, hat] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · intro _ _ _ _; rfl
      · exact absurd rfl (hn storeI)
    · rw [he, hat] at hd
      rw [hcode.1, hcode.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
  have hk : (image L st F).vol s.pc = some ⟨true, 8⟩ := by
    have ha' : (L.toImage st).addr ".Ls0" = some (Int64.ofNat 0x401005) := by
      rw [X64.Image.addr]; exact (L.addr_eq _).trans hla
    simp [image, hv, ha', hpc]
  have hrb : Proof.Emit.readBytes (byte s.data.dmem) 0x403000 8 = some (List.replicate 8 0) := by
    unfold Proof.Emit.readBytes
    simp (disch := decide) only [List.range, List.range.loop, List.mapM_cons, List.mapM_nil, hm0]
    rfl
  have hw : ((image L st F).base.perms s.data.dmem).write (sp 0x403000 0x403008) := by
    refine ⟨fun a h1 h2 => by rw [hm0 a h1 h2]; rfl, fun a h1 h2 ⟨r, hr', hr1, hr2⟩ => ?_⟩
    simp only [image, Link.Linked.toImage, hh, hr, hre, List.append_nil] at hr'
    split at hr'
    · cases hr'
    · simp only [List.mem_singleton] at hr'
      subst hr'
      simp [sp] at h1 h2 hr1 hr2
      omega
  have ho : OutA ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
      (.next (storeNext s)) [.write (sp 0x403000 0x403008)] := by
    rw [he]
    unfold Executable.step
    rw [hpc, hat]
    simp only [Directives.interp, Directive.interp, Instr.interp, storeI, Operation.interp, Operand.interp,
      RegOrMem.interp, MachineData.set, MachineData.store, MachineData.linear, AddrExpr.interp,
      ConstExpr.interp!, Kraken.Labels.label!_of_label? hl]
    refine OutA.execOk ?_ ?_
    · show X64.Image.canExec _ _
      simp only [X64.Image.canExec, hcode.1, hcode.2]
      decide
    rw [vol_load_addr, require_access_eq' _ _ _ (by decide)]
    refine .writeOk hw ?_
    simp only [show Width.W64.bytes = 8 from rfl, Proof.Emit.loadInt_some hrb]
    exact .done _
  have hbytes : ∀ a, 0x403000 ≤ a → a < 0x403008 → byte (storeNext s).data.dmem a =
      (Proof.Emit.bytesOf 0x1122334455667788#64)[a - 0x403000]? := by
    intro a h1 h2
    simp only [storeNext, hrax]
    rw [Proof.Emit.byte_storeInt8 _ 0x403000 _ (by decide) a, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  have hn : loadLE (storeNext s).data.dmem 0x403000 8 = some 0x1122334455667788 := by
    simp (disch := decide) only [loadLE, hbytes]
    decide
  refine ⟨storeNext s, Step.vol (k := ⟨true, 8⟩) hni hf hk ho ⟨rfl, rfl⟩ hn, ?_⟩
  simp (disch := decide) only [List.range, List.range.loop, List.map_cons, List.map_nil, hbytes]
  decide

end VerifiedCC.Target.OpenVolTests
