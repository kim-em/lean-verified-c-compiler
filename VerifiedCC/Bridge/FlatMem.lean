/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env

/-!
# Flat memory and the environment's operations on it

The memory of the semantics below the memory bridge (the flat `Cfg`
semantics, `IR/Cfg/Flat.lean`, and lane D's `Mx`): a partial map from
addresses to bytes, as Kraken's `DataMem` is. These are the spike's
definitions (`Spike/Flat.lean`) with the C semantics' environment
operations (`C.EnvOp`: reads, writes, allocations and frees), shared by
both semantics so that the environment behaves identically in each.

The flat machine does not know which objects are alive or shared, so it
constrains the environment only where the back end needs it to:
* reading or writing a byte the back end reserved (frame bytes that are
  not slots, a pending call's pad; the predicate `R`, `Cfg.envReserved`,
  which leaves out the pending calls' argument windows) breaks the
  environment's contract (as in the spike);
* allocating an object over memory the units own (their defined static
  objects, tentative definitions included, their functions and the 16 bytes below the stack;
  the predicate `O`, `Cfg.Owned`) breaks it too; the stack itself is not
  owned, so the environment may announce a stack buffer in its free
  stack or a pending call's argument window:
  the units' objects stay where the layout put them whether or not their
  addresses were ever observed, so an environment object placed over one
  would be a second live object at its address;
* writing the units' read-only objects breaks it, as does reading or
  writing unmapped memory;
* every other access to mapped memory is allowed; an allocation over
  unmapped memory is impossible (no step: the environment maps memory
  before using it).

Everything else the C semantics forbids the environment (touching
unshared or dead objects, writing read-only objects it owns, freeing
what it did not allocate) is a contract violation on the block side only, which
refinement permits (`Beh.Improves`).
-/

namespace VerifiedCC.Bridge.Flat

/-- Flat memory: the mapped bytes. -/
abbrev FMem := Nat → Option (BitVec 8)

/-- Read `n` mapped bytes. -/
def readBytes (m : FMem) (a n : Nat) : Option (List (BitVec 8)) :=
  (List.range n).mapM fun i => m (a + i)

/-- Write bytes, if every target byte is mapped (stores never map memory). -/
def writeBytes (m : FMem) (a : Nat) (bs : List (BitVec 8)) : Option FMem :=
  if (List.range bs.length).all fun i => (m (a + i)).isSome then
    some fun j => if a ≤ j ∧ j < a + bs.length then bs[j - a]? else m j
  else none

/-- Some byte of `[a, a + n)` satisfies `R`. -/
def touches (R : Nat → Bool) (a n : Nat) : Bool := (List.range n).any fun i => R (a + i)

/-- The `n` little-endian bytes of a bit vector of width `w` (`n = w / 8`
for the scalar types). -/
def bytesOf {w : Nat} (v : BitVec w) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

/-- The bit vector of width `w` spelled by little-endian bytes. -/
def ofBytes (w : Nat) (bs : List (BitVec 8)) : BitVec w := BitVec.ofNat w (C.natOfBytes bs)

/-- The 16-byte-aligned stack pointer at or below `sp` at which a frame
starts (System V: the stack is 16-byte aligned at a call). -/
def frameBase (sp : Nat) : Nat := sp / 16 * 16

/-- The environment's use of the free stack `[lo, sp)` while it has
control: those bytes may hold anything, with the mapping unchanged;
every other byte is as before (the spike's `Flat.EnvMem`). -/
def EnvMem (lo sp : Nat) (m m' : FMem) : Prop :=
  ∀ a, (lo ≤ a ∧ a < sp → (m' a).isSome = (m a).isSome) ∧ (¬ (lo ≤ a ∧ a < sp) → m' a = m a)

/-- The environment's live allocations, as ranges `[a, a + n)` (as
`Target.Open.Heap`). -/
abbrev Heap := List (Nat × Nat)

/-- `a` lies in one of the ranges `[lo, hi)`. -/
def InRanges (rs : List (Nat × Nat)) (a : Nat) : Prop := ∃ r ∈ rs, r.1 ≤ a ∧ a < r.2

/-- `a` lies in one of the live allocations (`InRanges`, decided). -/
def inHeap (h : Heap) (a : Nat) : Bool := h.any fun r => decide (r.1 ≤ a) && decide (a < r.2)

/-- `x` lies in the `n` bytes at the address `b?`, if there is one (a
symbol's extent). -/
def covers (b? : Option Nat) (n x : Nat) : Bool :=
  match b? with
  | some b => decide (b ≤ x) && decide (x < b + n)
  | none => false

/-- Remove the first recorded allocation at `a`. -/
def unrecord (a : Nat) : Heap → Heap
  | [] => []
  | r :: rs => if r.1 = a then rs else r :: unrecord a rs

/-- The live allocations after the environment's operations: an
allocation of `n` bytes at `a` is recorded, a free of `a` ends the
recorded allocation at `a` (as `Target.Open.Ops`). -/
def heapAfter : Heap → List C.EnvOp → Heap
  | h, [] => h
  | h, .alloc a n :: ops => heapAfter ((a, a + n) :: h) ops
  | h, .free a :: ops => heapAfter (unrecord a h) ops
  | h, _ :: ops => heapAfter h ops

/-- The live allocations `h` without those meeting `[lo, hi)` (both
nonempty; an empty range drops nothing): the environment's stack buffers
where the units' frames go when they resume (`Cfg.FStep.extRet`,
`Cfg.FStep.callIn`). In the block semantics none is live there: at a
return one below the call out's witness is the environment's violation
(`C.RetBreach`), and the stack the chain holds above it lies in the
environment's area (`C.EnvSpec.area`, where it may not allocate), so
none was announced there; at a call in one meeting the
callee's range is a violation (`C.Mem.EnvMeets`). The flat machine
forgets them. -/
def heapDrop (lo hi : Nat) (h : Heap) : Heap :=
  h.filter fun r => !(decide (lo < hi) && decide (lo < r.2) && decide (r.1 < hi) && decide (r.1 < r.2))

theorem inHeap_heapDrop {lo hi : Nat} {h : Heap} {x : Nat} (hx : inHeap (heapDrop lo hi h) x = true) :
    inHeap h x = true ∧ (x < lo ∨ hi ≤ x) := by
  simp only [inHeap, heapDrop, List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx ⊢
  obtain ⟨r, ⟨hr, hd⟩, h1, h2⟩ := hx
  exact ⟨⟨r, hr, h1, h2⟩, by omega⟩

theorem heapDrop_sublist (lo hi : Nat) (h : Heap) : (heapDrop lo hi h).Sublist h := List.filter_sublist

/-- The bytes `[lo, sp)`: the geometric free stack below the bound `sp`,
part of the environment's stack while it has control (`EnvFree`, with
the pending calls' argument windows, outside the live allocations).
Where the target's bound is larger (a pending call out's argument
window, `Open.envBound`), the windows cover the difference
(`Proof.Emit.EnvMirror`, `envMirror_windows`). -/
@[simp] def below (lo sp a : Nat) : Prop := lo ≤ a ∧ a < sp

instance (lo sp a : Nat) : Decidable (below lo sp a) := inferInstanceAs (Decidable (_ ∧ _))

/-- The maximum extent of a pending call out's argument window above the
call's return slot (`Target.Open.argWindow`; `Proof.Emit.argWindow_eq`
checks the two agree). The window is cut at the stack's top, and what
the environment may change there is the target's (`Target.Open.envBound`,
`Target.Open.FreeStack`). -/
def argWindow : Nat := 128

/-- `x` lies in the argument window of a pending call out made with
stack pointer `sp`, with its alignment pad: `[frameBase sp, sp +
argWindow)`, cut at the top of the stack `top`. It ends at the call's
layout witness (`C.Event.extCall`'s `sp`, `Abi.outWitness`): the units'
suspended chain holds `[witness, chainBase)` above it, the environment
the window; bytes at the chain's base and above may be the host's
(docs/design/CODE-MODELS.md, section 10). -/
def inWindow (top sp x : Nat) : Bool := decide (frameBase sp ≤ x) && decide (x < min (sp + argWindow) top)

/-- `x` lies in the argument window of one of the pending call outs
made with stack pointers `sps` (`inWindow`). -/
def inWindows (top : Nat) (sps : List Nat) (x : Nat) : Bool := sps.any fun sp => inWindow top sp x

theorem inWindows_top {top : Nat} {sps : List Nat} {x : Nat} (h : inWindows top sps x = true) : x < top := by
  simp only [inWindows, inWindow, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, _, _, h2⟩ := h
  omega

/-- **The environment's share of the stack** while it has control, at
a wait state with bound `sp`, pending call outs made with stack
pointers `sps` and live allocations `h`: the free stack `[lo, sp)` and
every pending call's argument window (`inWindows`), outside the live
allocations. The bytes it may change unlisted (`Scribble`): a stack
buffer the environment announced keeps its contents but for listed
writes, as `Target.Open.FreeStack` asks. -/
def EnvFree (lo top sp : Nat) (sps : List Nat) (h : Heap) (x : Nat) : Prop :=
  (below lo sp x ∨ inWindows top sps x = true) ∧ inHeap h x = false

instance (lo top sp : Nat) (sps : List Nat) (h : Heap) (x : Nat) : Decidable (EnvFree lo top sp sps h x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- What the environment may do to memory unlisted while it has control
(`Target.Open.Scribble`): the free stack `F`, the bytes the semantics
lets the environment change unlisted (any disjointness is its own),
may hold anything, with the mapping unchanged; the bytes private to it
(`Pv`) outside `F` may hold anything and be mapped or unmapped; every
other byte is as before. Each semantics says which bytes `F` holds (today the fixed
range `below stackLo sp`). -/
def Scribble (Pv F : Nat → Prop) (m m' : FMem) : Prop :=
  ∀ a, (F a → (m' a).isSome = (m a).isSome) ∧ (¬ F a → ¬ Pv a → m' a = m a)

/-- What a returning activation leaves in memory: its frame `[lo, hi)`
may hold anything (the back end kept its return address, saved
registers and spills there), with the mapping unchanged. -/
def FrameMem (lo hi : Nat) (m m' : FMem) : Prop :=
  ∀ a, (lo ≤ a ∧ a < hi → (m' a).isSome = (m a).isSome) ∧ (¬ (lo ≤ a ∧ a < hi) → m' a = m a)

/-- The environment's operations, in order (`R`: reserved bytes, which
reads and writes may not touch; `O`:
bytes the units own; `W`: bytes the environment may not write, the
units' read-only objects). A read sees the mapped byte, as left by the
earlier writes; a write hits a mapped, writable byte; an allocation
covers mapped bytes; a free changes nothing in flat memory; input and
output, and the loader's handoff, do not touch memory (as
`C.Mem.EnvOps`). -/
inductive EnvOps (R O W : Nat → Prop) : FMem → List C.EnvOp → FMem → Prop
  | nil {m} : EnvOps R O W m [] m
  | read {m m' a v ops} : ¬ R a → m a = some v → EnvOps R O W m ops m' → EnvOps R O W m (.read a v :: ops) m'
  | write {m m₁ m' a v ops} : ¬ R a → ¬ W a → writeBytes m a [v] = some m₁ → EnvOps R O W m₁ ops m' →
      EnvOps R O W m (.write a v :: ops) m'
  | alloc {m m' a n ops} : (∀ i, i < n → ¬ O (a + i) ∧ (m (a + i)).isSome) → EnvOps R O W m ops m' →
      EnvOps R O W m (.alloc a n :: ops) m'
  | free {m m' a ops} : EnvOps R O W m ops m' → EnvOps R O W m (.free a :: ops) m'
  | output {m m' fd v ops} : EnvOps R O W m ops m' → EnvOps R O W m (.output fd v :: ops) m'
  | input {m m' fd v ops} : EnvOps R O W m ops m' → EnvOps R O W m (.input fd v :: ops) m'
  | handoff {m m' ops} : EnvOps R O W m ops m' → EnvOps R O W m (.handoff :: ops) m'

/-- The environment's operations break its contract: the first
operation that reads a reserved or unmapped byte, writes a reserved,
read-only or unmapped byte, or allocates over the units' memory, comes
after operations that were permitted. (An allocation over unmapped
memory is impossible: the environment maps memory before using it.) -/
inductive EnvBadOps (R O W : Nat → Prop) : FMem → List C.EnvOp → Prop
  | readBad {m a v ops} : R a ∨ m a = none → EnvBadOps R O W m (.read a v :: ops)
  | read {m a v ops} : ¬ R a → m a = some v → EnvBadOps R O W m ops → EnvBadOps R O W m (.read a v :: ops)
  | writeBad {m a v ops} : R a ∨ W a ∨ m a = none → EnvBadOps R O W m (.write a v :: ops)
  | write {m m₁ a v ops} : ¬ R a → ¬ W a → writeBytes m a [v] = some m₁ → EnvBadOps R O W m₁ ops →
      EnvBadOps R O W m (.write a v :: ops)
  | allocBad {m a n ops} : (∃ i, i < n ∧ O (a + i)) → EnvBadOps R O W m (.alloc a n :: ops)
  | alloc {m a n ops} : (∀ i, i < n → ¬ O (a + i) ∧ (m (a + i)).isSome) → EnvBadOps R O W m ops →
      EnvBadOps R O W m (.alloc a n :: ops)
  | free {m a ops} : EnvBadOps R O W m ops → EnvBadOps R O W m (.free a :: ops)
  | output {m fd v ops} : EnvBadOps R O W m ops → EnvBadOps R O W m (.output fd v :: ops)
  | input {m fd v ops} : EnvBadOps R O W m ops → EnvBadOps R O W m (.input fd v :: ops)
  | handoff {m ops} : EnvBadOps R O W m ops → EnvBadOps R O W m (.handoff :: ops)

end VerifiedCC.Bridge.Flat
