/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Sem
import VerifiedCCSpec.C.Program
import VerifiedCC.Bridge.FlatMem

/-!
# The flat layout: the contract between the memory bridge and the back end

`docs/design/COMPILER-ARCH.md`, *The memory bridge*. The flat semantics
of `Cfg` (`IR/Cfg/Flat.lean`, lane C) and the semantics of the machine
language `Mx` (lane D) are parameterised by a `FlatLayout`: where the
symbols are, the shape of each function's frame, and the stack. The
memory bridge is proved for every layout satisfying its well-formedness
condition (`FlatLayout.WF`); the back end (lane E) computes the layout
of the code it emits and proves it well formed. This is the spike's
arrangement (`Spike.Flat.Layout`, `L.overhead = out.frame` in
`spike_correct`), generalised from a per-function overhead with
dynamically carved objects to static slot offsets.

Symbols are named as the C semantics names them (`C.Sym`): a symbol
with external linkage is `⟨none, name⟩`, one with internal linkage of
unit `u` is `⟨some u, name⟩` (C11 6.2.2). Emission maps the latter to
its unit-qualified label (docs/design/LINKING.md), so two units' static
symbols of one name are two entries here, as they are two blocks there.

Frame of a function, from its frame base `B` (a multiple of 16: the
caller's stack pointer at the call, rounded down as in the spike):

```
B - 8                 return address
[B - off s, B - off s + size s)
                      slot s, below the return address, inside the frame
B - size              the stack pointer during the body
```

The bytes of the frame that are not slots (the return address, spill
slots, saved registers, the outgoing argument area) are the back end's
own: the flat semantics treats them as reserved, so neither the units
nor the environment may access them (`Cfg.FAct.reserved`,
`Cfg.stackReserved`, `IR/Cfg/Flat.lean`; the spike's `StackReserved`),
except in a pending call's argument window, which `Cfg.envReserved`
opens to the environment and `Cfg.accReserved` to program accesses of
the environment's buffers announced there, and except a variadic
activation's register save area R (`Cfg.FAct.inVa`, at `vaOff`) and,
while a caller is suspended at a variadic call, the overflow area O at
the bottom of its outgoing area (`Cfg.FAct.inOut`, `vaOut` bytes),
which are the variadic entry's blocks (varargs-defs 1a-ii).
The outgoing argument area differs from the other reserved homes on
the target. It
is the frame's bottom (`Backend.X64.outArea` bytes), which the back end
gives to a function that may call out, makes a direct call of more
than six arguments, or makes a direct call through a variadic prototype
(`Backend.X64.callsOut`, `callsVa`: a caller whose only call is
`vone(x)` to a variadic `vone` has it), and it holds only the stack
arguments of the call being made (a call's INTEGER arguments past the
sixth, of a call of the units' own functions too). While a call out is
pending the target lets the environment change, unlisted, the call's
argument window above its return slot (`Target.Open.argWindow`, up to
`Target.Open.envBound`), which is that area, outside the live recorded
allocations (`Target.Open.FreeStack`; the target may record one there,
and then, for an executable, the matching source announcement is the
environment's violation under the statements' premise that
`E.imageArea` covers `Open.footprint`, the whole stack included,
`C.Mem.EnvBadOps.allocBad`; the stack term of a shared object's
footprint keeps only the 16 bytes below the stack), so the compiled code keeps
nothing there across a call out; `FrameLayout.WF.out` keeps the window
free of slots for a function that may call out (`Cfg.Func.callsOut`),
and the emission proof relates the target's permitted changes there,
beyond the free stack below `sp`, to the source's share of the stack,
the windows included (`Proof.Emit.envMirror_windows`,
`Mx.EnvStack.windows`).

Owner: lane C (types and `WF`); lane E produces values of these types.
-/

namespace VerifiedCC.Bridge

open VerifiedCC.IR

/-- The frame of one function. -/
structure FrameLayout where
  /-- Bytes from the frame base to the stack pointer during the body. -/
  size : Nat
  /-- The offset below the frame base of the start of each slot's range
  (`B - off s` is the slot's address). -/
  slotOff : SlotId → Option Nat
  /-- The outgoing argument area's size `O`: the bytes `[sp, sp + O)` at
  the bottom of the frame (docs/design/VLA.md section 4.4; the back
  end's `Frame.outAreaOf`, `outAreaFor`). A dynamic allocation reserves
  its block above a new area of this size. -/
  outArea : Nat
  /-- The offset below the frame base of the start of a variadic
  function's register save area `R` (`C.vaRegSaveSize`, 176 bytes,
  varargs-defs 1a-ii): `B - r` is its address, a multiple of 16, where the
  prologue spills `%rdi`-`%r9` and `%xmm0`-`%xmm7` (`movaps`). `frameOf`
  sets it `none` for a function that is not variadic; `FrameLayout.WF.va`
  constrains it only for a variadic one. -/
  vaOff : Option Nat := none

/-- The layout of a linked program in flat memory. -/
structure FlatLayout where
  /-- The address of each object and function symbol. -/
  symAddr : C.Sym → Option Nat
  /-- The frame of each function defined by the units. -/
  frame : C.Sym → Option FrameLayout
  /-- The lowest address of the stack (`Image.stackLo`); the guard is
  below it. -/
  stackLo : Nat
  /-- The initial stack pointer, one past the highest stack byte
  (`Image.top`). -/
  top : Nat
  /-- The bytes of the volatile parts of the units' objects of static
  storage duration, as ranges `[lo, hi)` of flat addresses (volatile part
  (c), c-1c-ii-b; the target's `Target.Open.volRangesOf`). That they are
  bytes of static objects (not of functions, say) is the layout
  producer's to supply: `WF.vols` asks only that each lies in some
  symbol's extent, so outside the stack. An ordinary
  access to one of them is undefined in the flat semantics and in `Mx`
  (`Cfg.ordReserved`, `Mx.ordReserved`), a volatile store's memory
  source in `Mx` included (`Mx.vexec`); the volatile access itself is
  not. -/
  vols : List (Nat × Nat)
  /-- The extents of the objects some unit declares, and uses, as an
  array of unknown length (`T a[];`, a lowered declaration of size 0,
  which has no entry in `symsOf`), each with its effective extent
  (`Target.Open.effObjs`, issue #1207): the size another declaration
  gives it (a used `int a[];` beside another unit's `int a[3];` has 12),
  else the size of the object symbol the link selects for it. -/
  ext : List (C.Sym × Nat) := []

/-- The byte at `x` lies in one of the layout's volatile ranges
(`FlatLayout.vols`). -/
def FlatLayout.volB (FL : FlatLayout) (x : Nat) : Bool :=
  FL.vols.any fun r => decide (r.1 ≤ x ∧ x < r.2)

/-! ### Symbols of a list of `Cfg` units -/

/-- Every symbol unit `u` declares or defines, with the size of its block
(a function's block has size 1, as in the C semantics). A declaration
of size 0 is of an array of unknown length (`Lower.global`, #1207),
whose extent is its definition's, in another unit: it has no entry
here. -/
def unitSymSizes (u : Nat) (g : Cfg.Unit) : List (C.Sym × Nat) :=
  (g.globals.filter (fun x => x.init.isSome || 0 < x.size)).map (fun x => (Cfg.symOfRef u x.name, x.size)) ++
    g.decls.map (fun d => (Cfg.symOfRef u d.name, 1)) ++ g.funcs.map (fun f => (Cfg.symOfRef u f.name, 1))

/-- A definition, or a global of positive size, has its entry. -/
theorem mem_unitSymSizes_global {u : Nat} {g : Cfg.Unit} {y : Lc.Global} (hy : y ∈ g.globals)
    (hp : y.init.isSome = true ∨ 0 < y.size) : (Cfg.symOfRef u y.name, y.size) ∈ unitSymSizes u g := by
  simp only [unitSymSizes, List.mem_append, List.mem_map, List.mem_filter]
  exact .inl (.inl ⟨y, ⟨hy, by rcases hp with hp | hp <;> simp [hp]⟩, rfl⟩)

/-- Every symbol of the units, with its size, in unit order (duplicates of
a symbol with external linkage included). -/
def symsOf (gs : List Cfg.Unit) : List (C.Sym × Nat) :=
  gs.zipIdx.flatMap fun (g, u) => unitSymSizes u g

/-- Every extent the layout knows: the units' symbols (`symsOf`) and the
effective extents of the objects declared `T a[];` (`FlatLayout.ext`). -/
def FlatLayout.syms (FL : FlatLayout) (gs : List Cfg.Unit) : List (C.Sym × Nat) :=
  symsOf gs ++ FL.ext

theorem FlatLayout.mem_syms_of {FL : FlatLayout} {gs : List Cfg.Unit} {s : C.Sym} {n : Nat}
    (h : (s, n) ∈ symsOf gs) : (s, n) ∈ FL.syms gs := List.mem_append_left _ h

/-- The bytes of the symbol `s`'s extent of the declaration size `n`, or
of its layout extent (`FlatLayout.ext`): `x` is in one of them. -/
def FlatLayout.covExt (FL : FlatLayout) (s : C.Sym) (n x : Nat) : Bool :=
  Flat.covers (FL.symAddr s) n x || FL.ext.any fun (s', n') => s' == s && Flat.covers (FL.symAddr s) n' x

/-- The function definitions of the units, with their unit. -/
def funcsOf (gs : List Cfg.Unit) : List (Nat × Cfg.Func) :=
  gs.zipIdx.flatMap fun (g, u) => g.funcs.map (u, ·)

/-- The address range `[a, a + n)` meets `[a', a' + n')`. -/
def Meets (a n a' n' : Nat) : Prop := a < a' + n' ∧ a' < a + n

/-! ### The environment's private bytes -/

/-- The byte at `a` is private to the environment (`Target.Open.Private`
over what the layout knows): canonical (below `2 ^ 47`), outside the
stack and the 16 bytes below it, outside the extent of every symbol of
`syms` (the units' objects and functions, and the objects they declare),
and outside every live allocation of the environment (`h`). While it has
control the environment may change, map or unmap these bytes without
listing it (`Flat.Scribble`): the C library's own state, which no C
object of the source semantics occupies. `Target.Open.Private` also
excludes the code and the whole guard, which the layout does not know;
it is therefore contained in this predicate when the guard covers the
16 bytes below the stack, the units' functions lie in the code and the
units' objects in `Image.visible` (lane E). -/
def FlatLayout.Private (FL : FlatLayout) (syms : List (C.Sym × Nat)) (h : Flat.Heap) (a : Nat) : Prop :=
  a < 2 ^ 47 ∧ ¬ (FL.stackLo - 16 ≤ a ∧ a < FL.top) ∧
    ¬ (∃ s n b, (s, n) ∈ syms ∧ FL.symAddr s = some b ∧ b ≤ a ∧ a < b + n) ∧ ¬ Flat.InRanges h a

/-! ### Well-formedness -/

/-- The function has a direct call through a variadic prototype
(`Sig.va`, varargs-defs 1a-ii): the selected function records it
(`Mx.Func.callsVa`), and both keep the outgoing argument area for it
(`Cfg.Func.callsOut`, `Frame.callsOut`). -/
def _root_.VerifiedCC.IR.Cfg.Func.callsVa (f : Cfg.Func) : Bool :=
  f.blocks.any fun (_, b) => b.body.any fun
    | .op (.call _ (.direct _) sig _) => sig.va
    | _ => false

/-- **A caller of a variadic function records it**: a function with a
direct call through a variadic prototype has `callsVa`, so selection
shows the machine semantics' `Mx.Step.callVaBad` (such a call from a
caller without `callsVa` goes wrong) never fires. -/
theorem _root_.VerifiedCC.IR.Cfg.Func.callsVa_of_call {f : Cfg.Func} {l : IR.Label} {b : Cfg.Block}
    (hb : (l, b) ∈ f.blocks) {dst : Option ATemp} {g : SymRef} {sig : Sig} {args : List AExpr}
    (hi : Cfg.Inst.op (.call dst (.direct g) sig args) ∈ b.body) (hv : sig.va = true) : f.callsVa = true := by
  unfold Cfg.Func.callsVa
  exact List.any_eq_true.2 ⟨(l, b), hb, List.any_eq_true.2 ⟨_, hi, hv⟩⟩

/-- The function needs the outgoing argument area, by the back end's
rule (`Frame.callsOut`): it may call out of the units (an indirect call,
or a direct call of a symbol of external linkage other than itself; a
call of another unit's function counts, as the unit cannot tell), or it
has a direct call passing more than six arguments, whose INTEGER
arguments past the sixth go in the area, or a direct call through a
variadic prototype (`Sig.va`; varargs-defs 1a-ii's option (a)): a
variadic definition of the units it enters has its overflow area at the
caller's stack pointer, in the area (`Cfg.FStep`'s variadic entry). -/
def _root_.VerifiedCC.IR.Cfg.Func.callsOut (f : Cfg.Func) : Bool :=
  (f.blocks.any fun (_, b) => b.body.any fun
    | .op (.call _ (.direct g) _ args) => (!g.internal && g != f.name) || decide (6 < args.length)
    | .op (.call _ (.indirect _) _ _) => true
    | _ => false) || f.callsVa

/-- The outgoing argument area of a function, from whether it needs one
(`Cfg.Func.callsOut`, the back end's `Frame.callsOut`): the argument
window `Flat.argWindow` (128 bytes, a multiple of 16), or none. The
back end's `Frame.outAreaOf` is this. (P4 adds the protection policy,
whose failure call needs the area too.) -/
def outAreaFor (callsOut : Bool) : Nat := if callsOut then Flat.argWindow else 0

/-- The bytes of a frame's header, at its top: the return word `[B - 8,
B)`, and in a function with a dynamic allocation (`dynAlloc` or
`alloca`) the saved `%rbp` below it, `[B - 16, B - 8)`. Such a function
anchors its frame on `%rbp` (its prologue's `push %rbp; mov %rsp, %rbp`,
docs/design/VLA.md section 5.1), as its stack pointer moves, so no slot
may occupy that word. The protection policy is off (P4 adds the canary's
8 bytes below the saved `%rbp`). -/
def _root_.VerifiedCC.IR.Cfg.Func.headerSize (f : Cfg.Func) : Nat :=
  if f.blocks.any fun (_, b) => b.body.any Cfg.Inst.isDyn then 16 else 8

theorem _root_.VerifiedCC.IR.Cfg.Func.eight_le_headerSize (f : Cfg.Func) : 8 ≤ f.headerSize := by
  unfold Cfg.Func.headerSize; split <;> omega

/-- A frame layout is well formed for the function `f`: a whole number of
16-byte units (so that every frame base is 16-byte aligned, System V);
every slot of `f` has an offset, lies inside the frame below the header
(`Cfg.Func.headerSize`: the return word, and the saved `%rbp` of a
function with a dynamic allocation), is aligned to its alignment from
every 16-byte-aligned base, and is disjoint from the other slots; and
the outgoing argument area `[B - size, B - size + outArea)` (the back
end's `Frame.outAreaOf`) lies inside the frame below the header and
below every slot, is 0 or `Flat.argWindow` bytes (so a multiple of 16),
and is the window for a function that needs it (`Cfg.Func.callsOut`):
while its call out is pending those bytes are the environment's
argument window (`Flat.inWindow`), where the environment may announce
storage. -/
structure FrameLayout.WF (fl : FrameLayout) (f : Cfg.Func) : Prop where
  size16 : fl.size % 16 = 0
  slot : ∀ d ∈ f.slots, ∃ o, fl.slotOff d.id = some o ∧ d.size + f.headerSize ≤ o ∧ o ≤ fl.size ∧
    0 < d.align ∧ 16 % d.align = 0 ∧ o % d.align = 0
  disjoint : ∀ d ∈ f.slots, ∀ d' ∈ f.slots, d.id ≠ d'.id → ∀ o o', fl.slotOff d.id = some o →
    fl.slotOff d'.id = some o' → ¬ Meets (fl.size - o) d.size (fl.size - o') d'.size
  /-- TODO(PR 5): this becomes `fl.outArea = outAreaFor f.callsOut` once
  selection proves the selected function's call facts equal the `Cfg`
  function's (docs/design/VLA.md section 4.4). -/
  outSize : fl.outArea = 0 ∨ fl.outArea = Flat.argWindow
  outCalls : f.callsOut = true → fl.outArea = Flat.argWindow
  outHeader : fl.outArea + f.headerSize ≤ fl.size
  outSlots : ∀ d ∈ f.slots, ∀ o, fl.slotOff d.id = some o → o + fl.outArea ≤ fl.size
  /-- A variadic function's register save area `R` (varargs-defs 1a-ii):
  16-aligned from every 16-byte-aligned base (the prologue's `movaps`),
  inside the frame below the header, above the outgoing area, and
  disjoint from every slot. -/
  va : f.va.isSome = true → ∃ r, fl.vaOff = some r ∧ r % 16 = 0 ∧ C.vaRegSaveSize + f.headerSize ≤ r ∧
    r + fl.outArea ≤ fl.size ∧ ∀ d ∈ f.slots, ∀ o, fl.slotOff d.id = some o →
      ¬ Meets (fl.size - r) C.vaRegSaveSize (fl.size - o) d.size

/-- The frame holds its return address at `B - 8`. -/
theorem FrameLayout.WF.retAddr {fl : FrameLayout} {f : Cfg.Func} (h : fl.WF f) : 8 ≤ fl.size := by
  have := h.outHeader; have := f.eight_le_headerSize; omega

/-- The outgoing area is a multiple of 16 bytes. -/
theorem FrameLayout.WF.out16 {fl : FrameLayout} {f : Cfg.Func} (h : fl.WF f) : fl.outArea % 16 = 0 := by
  rcases h.outSize with e | e <;> rw [e] <;> decide

/-- A function that may call out keeps the bottom `Flat.argWindow` bytes
of its frame free of slots and below its return address. -/
theorem FrameLayout.WF.out {fl : FrameLayout} {f : Cfg.Func} (h : fl.WF f) (hc : f.callsOut = true) :
    Flat.argWindow + 8 ≤ fl.size ∧ ∀ d ∈ f.slots, ∀ o, fl.slotOff d.id = some o → o + Flat.argWindow ≤ fl.size := by
  have e := h.outCalls hc
  refine ⟨?_, fun d hd o ho => e ▸ h.outSlots d hd o ho⟩
  have := h.outHeader; have := f.eight_le_headerSize; omega

/-- A slot lies below the return address. -/
theorem FrameLayout.WF.slot8 {fl : FrameLayout} {f : Cfg.Func} (h : fl.WF f) :
    ∀ d ∈ f.slots, ∃ o, fl.slotOff d.id = some o ∧ d.size + 8 ≤ o ∧ o ≤ fl.size ∧
      0 < d.align ∧ 16 % d.align = 0 ∧ o % d.align = 0 := by
  intro d hd
  obtain ⟨o, ho, h1, h2⟩ := h.slot d hd
  exact ⟨o, ho, by have := f.eight_le_headerSize; omega, h2⟩

/-- The layout is well formed for the units `gs`:
* the stack `[stackLo, top)` is 16-byte aligned at both ends, with room
  for the guard's 16 bytes below it (the spike's `stackFree`), and does
  not wrap;
* every function the units define has a well-formed frame;
* every symbol the units reference has an address; every symbol with an
  address is aligned (objects to their alignment), positive, not
  wrapping, outside the stack and the 16 bytes below it;
* distinct symbols have disjoint ranges, and one symbol has one size;
* these speak of every extent the layout knows (`FlatLayout.syms`: the
  units' symbols, and the effective extents of the objects declared
  `T a[];`, `FlatLayout.ext`);
* every volatile byte (`FlatLayout.vols`) lies in a symbol's extent.

The units' own facts that the layout relies on (slots of positive size,
alignments dividing 16) are stated in `FrameLayout.WF` as conditions the
back end checks against the function. -/
structure FlatLayout.WF (FL : FlatLayout) (gs : List Cfg.Unit) : Prop where
  stackLo : 16 ≤ FL.stackLo ∧ FL.stackLo % 16 = 0
  top : FL.stackLo ≤ FL.top ∧ FL.top % 16 = 0 ∧ FL.top ≤ C.Mem.addrBound
  frame : ∀ u f, (u, f) ∈ funcsOf gs → ∃ fl, FL.frame (Cfg.symOfRef u f.name) = some fl ∧ fl.WF f
  globalAlign : ∀ u g x, gs[u]? = some g → x ∈ g.globals → ∀ a, FL.symAddr (Cfg.symOfRef u x.name) = some a →
    0 < x.align ∧ a % x.align = 0
  /-- Every symbol the units reference (`Cfg.syms`: the startup memory's
  blocks, `C.unitSyms`) has an address. An unused declaration need not
  (C11 6.9p5: it needs no definition, so the link may not place it). -/
  symAddr : ∀ s n, (s, n) ∈ FL.syms gs → s ∈ IR.Cfg.syms gs → (FL.symAddr s).isSome
  /-- A symbol with an address is placed positive, not wrapping, outside
  the stack and the 16 bytes below it. -/
  sym : ∀ s n a, (s, n) ∈ FL.syms gs → FL.symAddr s = some a → 0 < a ∧ a + n ≤ C.Mem.addrBound ∧
    (a + n + 16 ≤ FL.stackLo ∨ FL.top ≤ a)
  oneSize : ∀ s n n', (s, n) ∈ FL.syms gs → (s, n') ∈ FL.syms gs → n = n'
  disjoint : ∀ s n s' n' a a', (s, n) ∈ FL.syms gs → (s', n') ∈ FL.syms gs → s ≠ s' →
    FL.symAddr s = some a → FL.symAddr s' = some a' → ¬ Meets a n a' n'
  /-- Every volatile byte of the layout lies in the extent of a symbol of
  the units (so, by `sym`, outside the stack and the 16 bytes below it).
  This is all it establishes: symbol containment and stack exclusion. A
  function's symbol has a one-byte extent (`symsOf`), so a layout may
  mark it and satisfy this field; that the ranges are bytes of static
  objects is the layout producer's to supply (`FlatLayout.vols`).
  This does not keep the environment's allocations off volatile bytes:
  `EnvResp` accepts an allocation over mapped bytes of a symbol; the
  Bridge excludes them by a separate invariant of the environment
  (`ImageAreaOK`, maintained as `HeapInv`). -/
  vols : ∀ x, FL.volB x = true → ∃ s n a, (s, n) ∈ FL.syms gs ∧ FL.symAddr s = some a ∧ a ≤ x ∧ x < a + n

/-- No volatile byte of the layout is in the stack or the 16 bytes below it. -/
theorem FlatLayout.WF.volB_stack {FL : FlatLayout} {gs : List Cfg.Unit} (hwf : FL.WF gs) {x : Nat}
    (h1 : FL.stackLo - 16 ≤ x) (h2 : x < FL.top) : FL.volB x = false := by
  cases h : FL.volB x with
  | false => rfl
  | true =>
    obtain ⟨s, n, a, hs, ha, h3, h4⟩ := hwf.vols x h
    have := (hwf.sym s n a hs ha).2.2
    omega

/-- A layout with no volatile ranges has no volatile byte. -/
theorem FlatLayout.volB_nil {FL : FlatLayout} (h : FL.vols = []) (x : Nat) : FL.volB x = false := by
  simp [FlatLayout.volB, h]

end VerifiedCC.Bridge
