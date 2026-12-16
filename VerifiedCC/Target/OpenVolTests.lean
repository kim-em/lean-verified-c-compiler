/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.OpenTests
import VerifiedCCSpec.Target.X64.Obj

/-!
# Regression tests of the volatile accesses of the open target semantics

Milestone 4, volatile part (b) (docs/TARGET-SEMANTICS.md, *Volatile
accesses*): the table of volatile accesses (`Open.Image.vol`), the
volatile ranges (`Open.Image.volRanges`), the step of a volatile access
(`Open.Step.vol`) and the side conditions of the ordinary steps
(`Open.Ordinary`, `Open.Unlisted`). Each test rejects a mutation of
scripts/mutation_check.py (docs/design/MUTATIONS.md, *Milestone 4,
volatile, part (b)*).

* `outA_records_write`, `outA_records_read`: the lifting lists a granted
  access's span, and forgets to `Out`;
* `touches_bytes`: an access touches a range when they share a byte;
* `unlisted_touch_no_step`: an instruction outside the table that
  accesses a volatile range, on some outcome, has no step at all;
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
`[19, 24)` and not `[20, 24)` or `[8, 16)`. -/
theorem touches_bytes (I : Image) (h : I.volRanges = [(19, 24)]) :
    Touches I (.write (sp 16 20)) ∧
      ¬ Touches { I with volRanges := [(20, 24)] } (.write (sp 16 20)) ∧
      ¬ Touches { I with volRanges := [(8, 16)] } (.read (sp 16 20)) := by
  refine ⟨⟨_, by rw [h]; exact List.mem_singleton_self _, by simp [DataAccess.span, sp], by simp [DataAccess.span, sp]⟩, ?_, ?_⟩ <;>
    rintro ⟨r, hr, h1, h2⟩ <;> simp only [List.mem_singleton] at hr <;> subst hr <;>
    simp [DataAccess.span, sp] at h1 h2

/-- **No unlisted access to volatile storage**: at an address the boundary
does not intercept and the table does not list, an instruction one of
whose outcomes accesses a byte of a volatile range has no step (the
ordinary and fault rules ask `Ordinary` or `Unlisted`). -/
theorem unlisted_touch_no_step (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap)
    (hni : ¬ Intercepted I ctl s.pc) (hv : I.vol s.pc = none) {o accs a}
    (ho : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) o accs) (ha : a ∈ accs)
    (ht : Touches I a) : ∀ l t, ¬ Step I (.run s ctl h) l t := by
  intro l t hs
  cases hs with
  | exec _ _ hord => exact hord.2 _ _ ho a ha ht
  | vol _ _ hk => rw [hv] at hk; cases hk
  | guard _ _ hu => exact hu hv _ _ ho a ha ht
  | trap _ _ hu => exact hu hv _ _ ho a ha ht
  | hwFault _ _ hu => exact hu hv _ _ ho a ha ht
  | unimpl _ _ hu => exact hu hv _ _ ho a ha ht
  | extCall h1 _ h3 => exact hni (Or.inl ⟨_, _, h1, h3⟩)
  | retOut h1 => exact hni (Or.inr ⟨_, _, _, _, rfl, h1⟩)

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
    (hF : F.vols = [("x", some 4), ("y", none)]) (hsy : L.symbols = [{ name := "y", func := false, size := 12 }])
    (hx : (L.toImage st).addr "x" = some a) (hy : (L.toImage st).addr "y" = some b) :
    (image L st F).volRanges =
      [(a.toBitVec.toNat, a.toBitVec.toNat + 4), (b.toBitVec.toNat, b.toBitVec.toNat + 12)] := by
  simp [image, volRangesOf, hF, hx, hy, symSize, hsy]

/-- The link's table is our components' (a foreign component's entries
are ignored). -/
theorem link_vols_ours (cs : List Link.Component) (envRet : Label) (L : Link.Linked)
    (h : Link.link cs envRet = .ok L) : L.vols = (cs.filter (!·.foreign)).flatMap Link.Component.vols := by
  have key : ∀ (b : Prop) [Decidable b] (x : Link.Linked) (e : List Link.LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → L = x := by
    intro b _ x e h
    by_cases hb : b
    · simp only [hb, ite_true, Except.ok.injEq] at h; exact h.symm
    · simp [hb] at h
  unfold Link.link at h
  rw [key _ _ _ h]

/-- A compiled unit's component carries its table. -/
theorem component_vols (o : VerifiedCC.Backend.X64.Object) (bases : List Nat) : (o.component bases).vols = o.vols := rfl

open CFrontend CFrontend.Ast OpenTests

def volIntTy : QualType := .mk (.int .int) { volatile := true } none
def volArrTy : QualType := .mk (.array volIntTy (.fixed 2)) {} none

def gv (n : String) (t : QualType) (l : Linkage) (st : DefStatus) : GlobalVar :=
  { name := n, symbol := n, type := t, linkage := l, status := st, threadLocal := false, align := 4, loc := default }

/-- Unit `t0` defines `volatile int r;`, `static volatile int a[2];` and
`int plain;`, and declares, without defining it, a `volatile int unused`,
which no unit uses. -/
def volUnits : C.Linked :=
  { target := Target.x86_64_linux,
    units := [{ prog #[] with globals := #[gv "r" volIntTy .external .tentative, gv "a" volArrTy .internal .tentative,
      gv "plain" intTy .external .tentative, gv "unused" volIntTy .external .declaration] }] }

/-- The volatile objects of the interface: `r` at its name, the array `a`
(of volatile elements) at its unit-qualified label, and neither the
ordinary `plain` nor the unused declaration. -/
theorem iface_vols : (ifaceOf volUnits ["t0"]).vols = [("r", some 4), ("t0.a", some 8)] := by
  decide +kernel

end VerifiedCC.Target.OpenVolTests
