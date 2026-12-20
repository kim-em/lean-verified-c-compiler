/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Abi
import VerifiedCC.Target.OpenTests
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.AbiTests
import VerifiedCCSpec.Target.X64.Obj
import VerifiedCC.Proof.Emit.Bytes

/-!
# Regression tests of the volatile accesses of the open target semantics

Milestone 4, volatile part (b), after decision 50 (PR C2c;
docs/TARGET-SEMANTICS.md, *Volatile accesses*; docs/design/ABI-MATCH.md,
section 7): every step of an instruction of ours with data accesses is
labelled by them (`Open.memLabel`, `.mem`), with their bytes
(`Abi.liftAccesses`); which of them are volatile events, and which are
forbidden, is `Abi.AccsMatch`'s, against the volatile ranges
(`Open.volRangesOf`), tested in `Target/AbiTests.lean`. The link still
carries the compiler's table of volatile accesses (`Link.Linked.vols`),
which no step reads. Some of these tests are the named killers of
mutants of scripts/mutation_check.py (docs/design/MUTATIONS.md); the
others are direct examples, named by no mutant.

* `outA_records_write`, `outA_records_read`: the lifting lists a granted
  access's span, and forgets to `Out`;
* `touches_bytes`: an access touches a range when they share a byte;
* `exec_lists_accesses`, `fault_lists_accesses`: an instruction's step,
  and a fault's, is labelled by its accesses, a fault's with no memory
  after it;
* `refused_access_faults`: an instruction whose access is refused
  faults, silently;
* `lift_write_bytes`, `lift_read_bytes`, `lift_fault_write`: a write's
  bytes are those after the step, a read's those before it, and a write
  of a step that faults has none;
* `own_vols`, `vol_link_facts`, `link_vols_ours`, `component_vols`: a
  component's entries at symbols' labels and at labels of no instruction
  of its own are dropped, and the link's table is our components';
* `linked_vol_load_accesses`, `linked_vol_load_step`: Kraken's step of
  the load `mov rax, [rip + counter]` makes no data access or exactly the
  read of `counter`'s eight bytes (its fetch is not one), and the open
  process steps with the `.mem` event of that read;
* `linked_vol_load_denied_outA`, `linked_vol_load_denied`: with a byte of
  `counter` unmapped, that load's only outcome is the refused read, with
  no access listed, and the open process's only step is to `failHw`,
  with no event;
* `linked_vol_store_step`: a linked store, `mov [rip + counter], rax`,
  run through Kraken, steps with the `.mem` event of a write of eight
  bytes at `counter`, and leaves `rax`'s bytes, little-endian, there;
* `vols_fit`: the loader assumption asks a volatile object of no C size
  for a positive whole number of elements, an object symbol, and an
  extent in a foreign data piece clear of the other objects;
* `image_volRanges`: the volatile ranges of a link are the interface's
  objects at the labels' addresses (an array of unknown length at its
  symbol's size);
* `iface_vols`: the interface lists the volatile objects a unit defines
  or uses, at their labels, and no other;
* `xchg_tags`, `xchg_tag_matches`: in a linked image the machine's tag
  (`xchgAt`) is true at a memory `xchg` and false at a register `xchg`
  and at a load, and it decides whether a read and a write match one
  volatile write;
* `read_then_refused_write`, `hwFault_keeps_read`: a write refused after
  a granted read lists the read alone, and the hardware fault's step to
  `failHw` is labelled by that read, with its bytes before the step.
-/

namespace VerifiedCC.Target.OpenVolTests

open VerifiedCC.Target VerifiedCC.Target.Open
open VerifiedCC.Target.X64 (byte)
open VerifiedCC.Target.Abi (Access liftAccesses)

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
theorem touches_bytes :
    Abi.Touches [(19, 24)] (.write 16 4 none) ∧ ¬ Abi.Touches [(20, 24)] (.write 16 4 none) ∧
      ¬ Abi.Touches [(8, 16)] (.read 16 4 none) ∧ ¬ Abi.Touches [(18, 18)] (.read 16 4 none) := by
  unfold Abi.Touches
  decide

/-- **Every access of an instruction of ours is in its event**: a step of
an instruction with accesses `a :: as` is labelled `.mem` by them, their
bytes from the memories before and after it, whatever they touch. -/
theorem exec_lists_accesses (I : Image) (s s' : MachineState) (ctl : List Ctl) (h : Heap) (a : DataAccess)
    (as : List DataAccess) (ho : OurCode I s.pc) (hni : ¬ InnerRet ctl s.pc) (hf : X64.Fetch I.base s.pc)
    (hout : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.next s') (a :: as)) :
    Step I (.run s ctl h)
      (some (.mem (xchgAt I.base s.pc) (liftAccesses s.data.dmem (some s'.data.dmem) (a :: as)))) (.run s' ctl h) :=
  .exec ho hni hf hout

/-- **A fault after accesses lists them**, with no memory after the step:
a stack-guard fault after a read is labelled by that read. -/
theorem fault_lists_accesses (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (f : Fault) (a : DataAccess)
    (ho : OurCode I s.pc) (hni : ¬ InnerRet ctl s.pc) (hf : X64.Fetch I.base s.pc)
    (hout : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) [a])
    (hg : X64.GuardFault I.base s.data.dmem f) (hs : X64.StackFaultAt I.base s.pc s.data.regs f) :
    Step I (.run s ctl h) (some (.mem (xchgAt I.base s.pc) (liftAccesses s.data.dmem none [a]))) .fault :=
  .guard ho hni hf hout hg hs

/-- An instruction whose access is refused faults: a refused access is
not made, and `OutA` lists none, so the step is silent. -/
theorem refused_access_faults (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) {f}
    (ho : OurCode I s.pc) (hni : ¬ InnerRet ctl s.pc) (hf : X64.Fetch I.base s.pc)
    (hout : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) [])
    (hg : ¬ (X64.GuardFault I.base s.data.dmem f ∧ X64.StackFaultAt I.base s.pc s.data.regs f))
    (hne : f ≠ .invalidOpcode) : Step I (.run s ctl h) none (.failHw s f) :=
  .hwFault ho hni hf hout hg hne

/-- **A write's bytes are those after the step, a read's those before
it**: one write of `[16, 18)` then one read of it see the bytes `m'`
holds after the step; a read alone sees `m`'s; a write of a step that
faults has none. -/
theorem lift_write_bytes (m m' : DataMem) (h0 : byte m' 16 = some 1) (h1 : byte m' 17 = some 2) :
    liftAccesses m (some m') [.write (sp 16 18), .read (sp 16 18)] =
      [.write 16 2 (some [1, 2]), .read 16 2 (some [1, 2])] := by
  simp [liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, sp, DataAccess.span, h0, h1,
    List.range, List.range.loop]

theorem lift_read_bytes (m : DataMem) (m' : Option DataMem) (h0 : byte m 16 = some 3) (h1 : byte m 17 = some 4) :
    liftAccesses m m' [.read (sp 16 18)] = [.read 16 2 (some [3, 4])] := by
  simp [liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, sp, DataAccess.span, h0, h1,
    List.range, List.range.loop]

theorem lift_fault_write (m : DataMem) : liftAccesses m none [.write (sp 16 18)] = [.write 16 2 none] := by
  simp [liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, sp, DataAccess.span,
    List.range, List.range.loop]

/-- The open process's volatile ranges: an object of the interface at its
label's address, with its size, or, without one, its symbol's. -/
theorem image_volRanges (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (a b : Int64)
    (hF : F.vols = [("x", .size 4), ("y", .elems 4)]) (hsy : L.symbols = [{ name := "y", func := false, size := 12 }])
    (hx : (L.toImage st).addr "x" = some a) (hy : (L.toImage st).addr "y" = some b) :
    volRangesOf L st F =
      [(a.toBitVec.toNat, a.toBitVec.toNat + 4), (b.toBitVec.toNat, b.toBitVec.toNat + 12)] := by
  simp [volRangesOf, hF, hx, hy, symSize, hsy]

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
  { relro := [], profile := .exe, pieces := match pc with
      | some (foreign, kind) => [{ Link.opaquePiece kind 0x1000 16 [("z", 0), ("w", 4), ("v", 12)] with foreign }]
      | none => [],
    externs := [], exported := [], envRet := "",
    symbols := [{ name := "z", func := fn, size := sz }, { name := "v", func := false, size := 4 }] }

def vfF : Iface := { extNames := [], objs := [], objAligns := [], vols := [("z", .elems 4), ("x", .size 4)] }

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
`0x401005`. -/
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

/-- **The linked, tagged load is labelled by its read** (Codex's sixth
review of PR #142): run from `.Lv0` with `counter`'s eight bytes mapped,
the open process of `volLink` steps by `Step.exec`, with the `.mem`
event of a read of eight bytes at `0x403000` whose bytes are those
before the step. Whether it is a volatile event is `Abi.AccsMatch`'s. -/
theorem linked_vol_load_step (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x401005)
    (hoc : OurCode (image L st F) s.pc) (hni : ¬ InnerRet ctl s.pc)
    (hm : X64.SpanMapped s.data.dmem (sp 0x403000 0x403008))
    {i : Int} (hi : Mem.loadInt s.data.dmem (BitVec.ofNat 64 0x403000) 8 = some i) :
    ∃ s', Step (image L st F) (.run s ctl h)
        (some (.mem (xchgAt (image L st F).base s.pc)
          [.read 0x403000 8 ((List.range 8).mapM fun j => byte s.data.dmem (0x403000 + j))])) (.run s' ctl h) := by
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
  have hlift : liftAccesses s.data.dmem (some s'.data.dmem) [.read (sp 0x403000 0x403008)] =
      [.read 0x403000 8 ((List.range 8).mapM fun j => byte s.data.dmem (0x403000 + j))] := by
    simp [liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, sp, DataAccess.span]
  exact ⟨s', hlift ▸ Step.exec hoc hni hf ho⟩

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

/-- **The denied tagged load faults with no event** (Codex's eighth
review of PR #142): with the first byte of `counter` unmapped and outside
the guard, the open process of `volLink` at `.Lv0` steps to `failHw` with
the refused read, and every step it has from there is that one, with no
event: the refused read is not listed. -/
theorem linked_vol_load_denied (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x401005)
    (hoc : OurCode (image L st F) s.pc) (hni : ¬ InnerRet ctl s.pc) (hb : byte s.data.dmem 0x403000 = none)
    (hg : ¬ (st.guardLo ≤ 0x403000 ∧ 0x403000 < st.stackLo)) :
    Step (image L st F) (.run s ctl h) none (.failHw s (.noRead (sp 0x403000 0x403008))) ∧
      ∀ e t, Step (image L st F) (.run s ctl h) e t → e = none ∧ t = .failHw s (.noRead (sp 0x403000 0x403008)) := by
  have hout := linked_vol_load_denied_outA L st F hL s hpc hb
  have hf : X64.Fetch (image L st F).base s.pc := hpc ▸ linked_vol_load_fetch L st F hL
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
  have hO : OutA ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
      (.fault (.noRead (sp 0x403000 0x403008))) [] := by
    obtain ⟨o, ho⟩ := Out.exists ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
    obtain ⟨accs, ho'⟩ := ho.outA
    obtain ⟨rfl, rfl⟩ := hout o accs ho'
    exact ho'
  refine ⟨.hwFault hoc hni hf hO (fun hgs => hng hgs.1) (by simp), fun e t hs => ?_⟩
  cases hs with
  | exec _ _ _ ho' => cases (hout _ _ ho').1
  | guard _ _ _ ho' hgf => cases (hout _ _ ho').1; exact absurd hgf hng
  | trap _ _ _ ho' => cases (hout _ _ ho').1
  | hwFault _ _ _ ho' =>
    obtain ⟨h1, rfl⟩ := hout _ _ ho'
    cases h1
    exact ⟨rfl, rfl⟩
  | unimpl _ _ _ ho' => cases (hout _ _ ho').1
  | callOut h1 => exact absurd hoc h1
  | retOut h1 => exact absurd ⟨_, _, _, rfl, h1⟩ hni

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
`volStoreLink`, with `rax` `0x1122334455667788` and `counter`'s eight
bytes mapped, writable and zero before the step. The open process steps
by `Step.exec` with the `.mem` event of a write of eight bytes at
`0x403000` whose bytes are `rax`'s, little-endian, those after the step,
none of them the zero that was there. -/
theorem linked_vol_store_step (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : volStoreLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x401005)
    (hoc : OurCode (image L st F) s.pc) (hni : ¬ InnerRet ctl s.pc)
    (hrax : s.data.regs.get (Reg.low Reg64.rax Width.W64) = 0x1122334455667788#64)
    (hm0 : ∀ a, 0x403000 ≤ a → a < 0x403008 → byte s.data.dmem a = some 0) :
    ∃ s', Step (image L st F) (.run s ctl h)
        (some (.mem (xchgAt (image L st F).base s.pc)
          [.write 0x403000 8 (some [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11])])) (.run s' ctl h) ∧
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
  have hlift : liftAccesses s.data.dmem (some (storeNext s).data.dmem) [.write (sp 0x403000 0x403008)] =
      [.write 0x403000 8 (some [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11])] := by
    simp (disch := decide) [liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, sp,
      DataAccess.span, List.range, List.range.loop, hbytes]
    decide
  refine ⟨storeNext s, hlift ▸ Step.exec hoc hni hf ho, ?_⟩
  simp (disch := decide) only [List.range, List.range.loop, List.map_cons, List.map_nil, hbytes]
  decide

/-! ## The `xchg` tag of a machine event, and a fault after a granted access -/

/-- `xchg [rip + counter], rax`, a memory `xchg`. -/
def xchgMemI : Instr := .regular .W64 .W64 (.xchg (.mem
    { base := some .rip, idx := none, disp := .sub (.label "counter") .after_current_instruction, seg := none })
    (.low .rax .W64)) false

/-- `xchg rdi, rax`, a register `xchg`. -/
def xchgRegI : Instr := .regular .W64 .W64 (.xchg (.reg (.low .rdi .W64)) (.low .rax .W64)) false

/-- `xchg [rip + msg], al`, a one-byte memory `xchg` of read-only data
(`msg`, in `.rodata`). -/
def xchgRoI : Instr := .regular .W64 .W8 (.xchg (.mem
    { base := some .rip, idx := none, disp := .sub (.label "msg") .after_current_instruction, seg := none })
    (.low .rax .W8)) false

/-- A unit whose code is a memory `xchg` at `0x400f00`, a register `xchg`
at `0x400f07`, the load `mov rax, [rip + counter]` at `0x400f0a`
(`LinkTests.loadI`), a `ret` and the `xchg` of read-only data at
`0x400f12`, linked with `LinkTests.libc`. -/
def xchgText : Link.Piece where
  foreign := false
  kind := .text
  base := 0x400f00
  dirs := [⟨.label "main", 0⟩, ⟨.instr xchgMemI, 7⟩, ⟨.instr xchgRegI, 3⟩, ⟨.instr LinkTests.loadI, 7⟩,
    ⟨.instr LinkTests.retI, 1⟩, ⟨.instr xchgRoI, 7⟩]

def xchgUnitA : Link.Component :=
  { LinkTests.unitA with pieces := xchgText :: LinkTests.unitA.pieces.tail, defs := { name := "main", size := 25 } :: LinkTests.unitA.defs.tail }

def xchgLink : Except (List Link.LinkError) Link.Linked := Link.link [xchgUnitA, LinkTests.libc] LinkTests.envRetL

/-- The directives of `xchgLink` at the three instructions. -/
theorem xchg_link_dirs :
    (match xchgLink with
      | .ok L => decide ((LinkTests.dirsAt L.exe (Int64.ofNat 0x400f00)).map (·.directive) =
            [.label "main", .instr xchgMemI]) &&
          (LinkTests.dirsAt L.exe (Int64.ofNat 0x400f00)).map (·.size) == [0, 7] &&
          decide ((LinkTests.dirsAt L.exe (Int64.ofNat 0x400f07)).map (·.directive) = [.instr xchgRegI]) &&
          (LinkTests.dirsAt L.exe (Int64.ofNat 0x400f07)).map (·.size) == [3] &&
          decide ((LinkTests.dirsAt L.exe (Int64.ofNat 0x400f0a)).map (·.directive) = [.instr LinkTests.loadI]) &&
          (LinkTests.dirsAt L.exe (Int64.ofNat 0x400f0a)).map (·.size) == [7]
      | .error _ => false) = true := by
  decide +kernel

/-- **The machine's `xchg` tag** (`Open.xchgAt`, Codex's first review of
PR #558): in a linked image, true at the memory `xchg` and false at the
register `xchg` and at the load. -/
theorem xchg_tags (L : Link.Linked) (hL : xchgLink = .ok L) (st : Link.Linked.Stack) :
    xchgAt (L.toImage st) (Int64.ofNat 0x400f00) = true ∧
      xchgAt (L.toImage st) (Int64.ofNat 0x400f07) = false ∧
      xchgAt (L.toImage st) (Int64.ofNat 0x400f0a) = false := by
  have h := xchg_link_dirs
  rw [hL] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, n1⟩, h2⟩, n2⟩, h3⟩, n3⟩ := h
  have he : (L.toImage st).exe = L.exe := rfl
  refine ⟨?_, ?_, ?_⟩ <;> unfold xchgAt <;> rw [he, LinkTests.dirsAt_eq, LinkTests.sized_eta (LinkTests.dirsAt _ _)]
  · rw [h1, n1]; decide
  · rw [h2, n2]; decide
  · rw [h3, n3]; decide

/-- **The tag decides the match**: the read and the write of a step of
the memory `xchg` of `xchgLink`, labelled with its machine tag, match
one volatile write (`AbiTests.X`'s range at `0x3000`), and the same
accesses labelled with the load's tag do not. -/
theorem xchg_tag_matches (L : Link.Linked) (hL : xchgLink = .ok L) (st : Link.Linked.Stack) :
    Abi.EvMatch AbiTests.X (.mem (xchgAt (L.toImage st) (Int64.ofNat 0x400f00))
        [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])]) [.vol true 0x3000 (.mk 32 1)] ∧
      ¬ Abi.EvMatch AbiTests.X (.mem (xchgAt (L.toImage st) (Int64.ofNat 0x400f0a))
        [.read 0x3000 4 none, .write 0x3000 4 (some [1, 0, 0, 0])]) [.vol true 0x3000 (.mk 32 1)] := by
  obtain ⟨h1, -, h3⟩ := xchg_tags L hL st
  rw [h1, h3]
  exact ⟨AbiTests.evMatch_xchg, AbiTests.not_evMatch_xchg_plain⟩

/-- **A write refused after a granted read** (an `xchg` of read-only
memory, say): the read is listed and the refused write is not. -/
theorem read_then_refused_write {Data : Type} (P : Perms) (s : Kraken.MachineState Data)
    (hr : P.read (sp 16 18)) (hw : ¬ P.write (sp 16 18)) :
    OutA P (.require_read_access (sp 16 18) fun _ => .require_write_access (sp 16 18) fun _ => .done s)
      (.fault (.noWrite (sp 16 18))) [.read (sp 16 18)] :=
  .readOk hr (.writeBad hw)

/-- **A hardware fault after a granted access keeps it** (`Step.hwFault`,
Codex's first review of PR #558): the step to `failHw` is labelled by the
read, with the bytes before the step, and no write. -/
theorem hwFault_keeps_read (I : Image) (s : MachineState) (ctl : List Ctl) (h : Heap) (f : Fault)
    (ho : OurCode I s.pc) (hni : ¬ InnerRet ctl s.pc) (hf : X64.Fetch I.base s.pc)
    (hout : OutA (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done) (.fault f) [.read (sp 16 18)])
    (hg : ¬ (X64.GuardFault I.base s.data.dmem f ∧ X64.StackFaultAt I.base s.pc s.data.regs f))
    (hne : f ≠ .invalidOpcode) (h0 : byte s.data.dmem 16 = some 3) (h1 : byte s.data.dmem 17 = some 4) :
    Step I (.run s ctl h) (some (.mem (xchgAt I.base s.pc) [.read 16 2 (some [3, 4])])) (.failHw s f) := by
  have hs := Step.hwFault ho hni hf hout hg hne (h := h)
  simpa [memLabel, lift_read_bytes _ none h0 h1] using hs

/-! ### The linked `xchg`, run -/

/-- The link of `xchgUnitA`: the directives at the two memory `xchg`s,
the addresses of `counter` and `msg`, the hulls of the code and the
read-only data, and the table. -/
theorem xchg_run_facts :
    (match xchgLink with
      | .ok L => decide ((LinkTests.dirsAt L.exe (Int64.ofNat 0x400f12)).map (·.directive) = [.instr xchgRoI]) &&
          (LinkTests.dirsAt L.exe (Int64.ofNat 0x400f12)).map (·.size) == [7] &&
          L.addr "counter" == some (Int64.ofNat 0x403000) &&
          L.addr "msg" == some (Int64.ofNat 0x402000) &&
          L.hull .text == (0x400f00, 0x401020) &&
          L.hull .rodata == (0x402000, 0x402003) && (L.ofKind .rodata).isEmpty == false &&
          L.relro == []
      | .error _ => false) = true := by
  decide +kernel

theorem xchg_run_at (L : Link.Linked) (hL : xchgLink = .ok L) :
    L.exe.directivesAtAddress (Int64.ofNat 0x400f00) = [⟨.label "main", 0⟩, ⟨.instr xchgMemI, 7⟩] ∧
      L.exe.directivesAtAddress (Int64.ofNat 0x400f12) = [⟨.instr xchgRoI, 7⟩] ∧
      L.exe.labels.label? "counter" = some (Int64.ofNat 0x403000) ∧
      L.exe.labels.label? "msg" = some (Int64.ofNat 0x402000) ∧ L.hull .text = (0x400f00, 0x401020) ∧
      L.hull .rodata = (0x402000, 0x402003) ∧ L.ofKind .rodata ≠ [] ∧ L.relro = [] := by
  have h := xchg_run_facts
  have h0 := xchg_link_dirs
  rw [hL] at h h0
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h h0
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hn⟩, ha⟩, hm⟩, hh⟩, hr⟩, hk⟩, hre⟩ := h
  obtain ⟨⟨⟨⟨⟨h1, n1⟩, -⟩, -⟩, -⟩, -⟩ := h0
  refine ⟨?_, ?_, (L.addr_eq _).trans ha, (L.addr_eq _).trans hm, hh, hr, (fun h => by rw [h] at hk; cases hk), hre⟩
  · rw [LinkTests.dirsAt_eq, LinkTests.sized_eta (LinkTests.dirsAt L.exe _), h1, n1]; rfl
  · rw [LinkTests.dirsAt_eq, LinkTests.sized_eta (LinkTests.dirsAt L.exe _), hd, hn]; rfl

/-- The address each memory `xchg` names: `rip + (l - .)`, with `rip`
after the instruction, is `l`'s. -/
theorem xchg_addr :
    BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
        ((Int64.ofNat 0x400f00 + Int64.ofNat 0 + Int64.ofNat 7).toInt + 0 +
          (Int64.ofNat 0x403000 - (Int64.ofNat 0x400f00 + Int64.ofNat 0 + Int64.ofNat 7)).toInt)) =
      BitVec.ofNat 64 0x403000 ∧
    BitVec.zeroExtend 64 (BitVec.ofInt Width.W64.bits
        ((Int64.ofNat 0x400f12 + Int64.ofNat 7).toInt + 0 +
          (Int64.ofNat 0x402000 - (Int64.ofNat 0x400f12 + Int64.ofNat 7)).toInt)) =
      BitVec.ofNat 64 0x402000 := by
  decide

/-- The accesses of the linked memory `xchg` of `counter`, zero before
the step, with `rax` `0x1122334455667788`: the read of its eight bytes,
then the write of `rax`'s. -/
def xchgAccs : List Access :=
  [.read 0x403000 8 (some (List.replicate 8 0)),
    .write 0x403000 8 (some [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11])]

/-- **Kraken runs the linked memory `xchg`** (Codex's second review of
PR #558): `xchg [rip + counter], rax` at `0x400f00` of `xchgLink`, with
`rax` `0x1122334455667788` and `counter`'s eight bytes mapped, writable
and zero. The open process steps by `Step.exec`, labelled with the
instruction's `xchg` tag and its read and write (`xchgAccs`). -/
theorem linked_xchg_step (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : xchgLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x400f00)
    (hoc : OurCode (image L st F) s.pc) (hni : ¬ InnerRet ctl s.pc)
    (hrax : s.data.regs.get (Reg.low Reg64.rax Width.W64) = 0x1122334455667788#64)
    (hm0 : ∀ a, 0x403000 ≤ a → a < 0x403008 → byte s.data.dmem a = some 0) :
    ∃ s', Step (image L st F) (.run s ctl h) (some (.mem (xchgAt (image L st F).base s.pc) xchgAccs)) (.run s' ctl h) := by
  obtain ⟨hat, -, hl, -, hh, hr, -, hre⟩ := xchg_run_at L hL
  have he : (image L st F).base.exe = L.exe := rfl
  have hcode : (image L st F).base.codeLo = 0x400f00 ∧ (image L st F).base.codeHi = 0x401020 := by
    constructor <;> simp [image, Link.Linked.toImage, hh]
  have hf : X64.Fetch (image L st F).base s.pc := by
    rw [hpc]
    refine ⟨⟨⟨.instr xchgMemI, 7⟩, ?_, ?_, ?_⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
    · rw [he, hat]; simp
    · exact ⟨xchgMemI, rfl⟩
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
      · exact absurd rfl (hn xchgMemI)
    · rw [he, hat] at hd
      rw [hcode.1, hcode.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
  have hrb : Proof.Emit.readBytes (byte s.data.dmem) 0x403000 8 = some (List.replicate 8 0) := by
    unfold Proof.Emit.readBytes
    simp (disch := decide) only [List.range, List.range.loop, List.mapM_cons, List.mapM_nil, hm0]
    rfl
  have hm : X64.SpanMapped s.data.dmem (sp 0x403000 0x403008) := fun a h1 h2 => by rw [hm0 a h1 h2]; rfl
  have hw : ((image L st F).base.perms s.data.dmem).write (sp 0x403000 0x403008) := by
    refine ⟨hm, fun a h1 h2 ⟨r, hr', hr1, hr2⟩ => ?_⟩
    simp only [image, Link.Linked.toImage, hh, hr, hre, List.append_nil] at hr'
    split at hr'
    · cases hr'
    · simp only [List.mem_singleton] at hr'
      subst hr'
      simp [sp] at h1 h2 hr1 hr2
      omega
  have ho : ∃ s', OutA ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
      (.next s') [.read (sp 0x403000 0x403008), .write (sp 0x403000 0x403008)] ∧
      s'.data.dmem = Mem.storeInt s.data.dmem (BitVec.ofNat 64 0x403000) 8 (0x1122334455667788#64).toInt := by
    rw [he]
    unfold Executable.step
    rw [hpc, hat]
    simp only [Directives.interp, Directive.interp, Instr.interp, xchgMemI]
    refine ⟨?s, OutA.execOk ?hx ?hk, ?hd⟩
    case hx =>
      show X64.Image.canExec _ _
      simp only [X64.Image.canExec, hcode.1, hcode.2]
      decide
    case hk =>
      simp only [Operation.interp, RegOrMem.interp, MachineData.load, MachineData.set,
        MachineData.store, MachineData.linear, AddrExpr.interp, ConstExpr.interp!, Kraken.Labels.label!_of_label? hl]
      rw [xchg_addr.1, require_access_eq' _ _ _ (by decide)]
      refine .readOk hm ?_
      simp only [show Width.W64.bytes = 8 from rfl, Proof.Emit.loadInt_some hrb]
      rw [require_access_eq' _ _ _ (by decide)]
      refine .writeOk hw ?_
      simp only [hrax]
      exact .done _
    case hd => rfl
  obtain ⟨s', ho, hd⟩ := ho
  have hbytes : ∀ a, 0x403000 ≤ a → a < 0x403008 → byte s'.data.dmem a =
      (Proof.Emit.bytesOf 0x1122334455667788#64)[a - 0x403000]? := by
    intro a h1 h2
    rw [hd, Proof.Emit.byte_storeInt8 _ 0x403000 _ (by decide) a, ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]
  have hlift : liftAccesses s.data.dmem (some s'.data.dmem)
      [.read (sp 0x403000 0x403008), .write (sp 0x403000 0x403008)] = xchgAccs := by
    simp (disch := decide) [liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, sp,
      DataAccess.span, List.range, List.range.loop, hbytes, hm0, xchgAccs]
    decide
  exact ⟨s', hlift ▸ Step.exec hoc hni hf ho⟩

/-- A context with `counter`'s eight bytes volatile. -/
def counterVol : Abi.Ctx := { addr := fun _ => none, volRanges := [(0x403000, 0x403008)] }

/-- **The linked `xchg`'s label matches one volatile write** (Codex's
second review of PR #558): the label of `linked_xchg_step`, with the
memory `xchg`'s tag, is the volatile write of `rax`'s value to `counter`;
the same read and write with the tag of another instruction are not. -/
theorem linked_xchg_matches (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : xchgLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x400f00)
    (hoc : OurCode (image L st F) s.pc) (hni : ¬ InnerRet ctl s.pc)
    (hrax : s.data.regs.get (Reg.low Reg64.rax Width.W64) = 0x1122334455667788#64)
    (hm0 : ∀ a, 0x403000 ≤ a → a < 0x403008 → byte s.data.dmem a = some 0) :
    (∃ s', Step (image L st F) (.run s ctl h) (some (.mem (xchgAt (image L st F).base s.pc) xchgAccs)) (.run s' ctl h)) ∧
      Abi.EvMatch counterVol (.mem (xchgAt (image L st F).base s.pc) xchgAccs)
        [.vol true 0x403000 (.mk 64 0x1122334455667788)] ∧
      ¬ Abi.EvMatch counterVol (.mem false xchgAccs) [.vol true 0x403000 (.mk 64 0x1122334455667788)] := by
  refine ⟨linked_xchg_step L st F hL s ctl h hpc hoc hni hrax hm0, ?_, ?_⟩
  · have ht := (xchg_tags L hL st).1
    have hb : (image L st F).base = L.toImage st := rfl
    rw [hb, hpc, ht]
    exact .mem (.xchg rfl .nil rfl rfl (by decide))
  · intro hm
    cases hm with
    | one h => exact (h : False).elim
    | mem h =>
      cases h with
      | skip ht _ => exact ht ⟨_, List.mem_singleton_self _, by decide, by decide, by decide, by decide⟩
      | xchg hx => cases hx

/-- The byte-wide memory `xchg` at `0x400f12` has the `xchg` tag too
(Codex's third review of PR #558). -/
theorem xchg_ro_tag (L : Link.Linked) (hL : xchgLink = .ok L) (st : Link.Linked.Stack) :
    xchgAt (L.toImage st) (Int64.ofNat 0x400f12) = true := by
  obtain ⟨-, hat, -⟩ := xchg_run_at L hL
  have he : (L.toImage st).exe = L.exe := rfl
  unfold xchgAt; rw [he, hat]; decide

/-- **The linked `xchg` of read-only data faults after its read**
(Codex's second review of PR #558): `xchg [rip + msg], al` at
`0x400f12` of `xchgLink`, with `msg`'s first byte `b` mapped. The read
is granted and the write refused (`msg` is in `.rodata`), so the open
process steps to `failHw` with the refused write, labelled by the read
alone, with the byte before the step, and tagged as an `xchg`. -/
theorem linked_xchg_ro_fault (L : Link.Linked) (st : Link.Linked.Stack) (F : Iface) (hL : xchgLink = .ok L)
    (s : MachineState) (ctl : List Ctl) (h : Heap) (hpc : s.pc = Int64.ofNat 0x400f12)
    (hoc : OurCode (image L st F) s.pc) (hni : ¬ InnerRet ctl s.pc) {b : BitVec 8}
    (hb : byte s.data.dmem 0x402000 = some b) :
    Step (image L st F) (.run s ctl h) (some (.mem true [.read 0x402000 1 (some [b])]))
      (.failHw s (.noWrite (sp 0x402000 0x402001))) := by
  have htag : xchgAt (image L st F).base s.pc = true := hpc ▸ xchg_ro_tag L hL st
  obtain ⟨-, hat, -, hl, hh, hr, hk, hre⟩ := xchg_run_at L hL
  have he : (image L st F).base.exe = L.exe := rfl
  have hcode : (image L st F).base.codeLo = 0x400f00 ∧ (image L st F).base.codeHi = 0x401020 := by
    constructor <;> simp [image, Link.Linked.toImage, hh]
  have hf : X64.Fetch (image L st F).base s.pc := by
    rw [hpc]
    refine ⟨⟨⟨.instr xchgRoI, 7⟩, ?_, ?_, ?_⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
    · rw [he, hat]; simp
    · exact ⟨xchgRoI, rfl⟩
    · decide
    · rw [he, hat] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      decide
    · rw [he, hat] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact absurd rfl (hn xchgRoI)
    · rw [he, hat] at hd
      rw [hcode.1, hcode.2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide
  have hm : X64.SpanMapped s.data.dmem (sp 0x402000 0x402001) := fun a h1 h2 => by
    have : a = 0x402000 := by simp [sp] at h1 h2; omega
    subst this; rw [hb]; rfl
  have hro : ¬ ((image L st F).base.perms s.data.dmem).write (sp 0x402000 0x402001) := by
    rintro ⟨-, hw⟩
    refine hw 0x402000 (by simp [sp]) (by simp [sp]) ⟨(0x402000, 0x402003), ?_, by decide, by decide⟩
    simp [image, Link.Linked.toImage, hh, hr, hre, hk]
  have ho : OutA ((image L st F).base.perms s.data.dmem) (Executable.step (image L st F).base.exe s .done)
      (.fault (.noWrite (sp 0x402000 0x402001))) [.read (sp 0x402000 0x402001)] := by
    rw [he]
    unfold Executable.step
    rw [hpc, hat]
    simp only [Directives.interp, Directive.interp, Instr.interp, xchgRoI]
    refine OutA.execOk ?_ ?_
    · show X64.Image.canExec _ _
      simp only [X64.Image.canExec, hcode.1, hcode.2]
      decide
    simp only [Operation.interp, RegOrMem.interp, MachineData.load, MachineData.set,
      MachineData.store, MachineData.linear, AddrExpr.interp, ConstExpr.interp!, Kraken.Labels.label!_of_label? hl]
    rw [xchg_addr.2, require_access_eq' _ _ _ (by decide)]
    refine .readOk hm ?_
    have hl1 : Mem.loadInt s.data.dmem (BitVec.ofNat 64 0x402000) Width.W8.bytes = some (Int.ofBytes ([b].map UInt8.ofBitVec)) :=
      Proof.Emit.loadInt_some (by simp [Proof.Emit.readBytes, List.range, List.range.loop, hb])
    simp only [hl1]
    rw [require_access_eq' _ _ _ (by decide)]
    exact .writeBad hro
  have hng : ¬ X64.GuardFault (image L st F).base s.data.dmem (.noWrite (sp 0x402000 0x402001)) := by
    rintro ⟨⟨a, h1, h2, h3, -⟩, -⟩
    have : a = 0x402000 := by simp [sp] at h1 h2; omega
    subst this; rw [hb] at h3; cases h3
  have hs := Step.hwFault hoc hni hf ho (fun hg => hng hg.1) (by simp) (h := h)
  simpa [memLabel, htag, liftAccesses, Abi.liftFrom, Abi.liftAccess, Abi.accByte, Abi.writesAt, sp, DataAccess.span,
    List.range, List.range.loop, hb] using hs

end VerifiedCC.Target.OpenVolTests
