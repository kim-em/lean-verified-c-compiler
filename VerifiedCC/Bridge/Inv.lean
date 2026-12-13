/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.State
import VerifiedCC.IR.Cfg.Check

/-!
# The memory bridge: the simulation invariant

`StateRel` (`Bridge/State.lean`) relates one flat state to one block
state. The backward simulation of `Bridge.correct` carries more:

* the source state is reachable from the startup state (`reach`), which
  is what the premise `FreshAllocs` is about;
* the flat stack is nested (`Geo`): each activation's frame lies, 16-byte
  aligned, above the guard and below the stack pointer of the activation
  it returns to, which lies below the next suspended one's;
* every live block is outside the stack and the 16 bytes below it, or is
  a live slot instance of an activation of the source state
  (`StackOwn`): so the stack below the running activation, a returning
  activation's frame, and the free stack the environment uses hold no
  live object;
* function blocks are the blocks of the units' function symbols, at the
  symbols' addresses, never freed, and say whether the unit defines the
  function (`FunInv`): so the source and the flat machine decide a call
  alike (internal, external, or undefined);
* the code being run, and the code each suspended activation resumes, is
  the rest of a block of a function of the units (`CodeOf`): so the
  units' well-formedness and typing (`ProgOk`) apply to it;
* the flat stack is mapped (`StackMapped`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg

/-! ### Frames on the flat stack -/

/-- The activation of a flat call-stack frame. -/
def fframeAct : FFrame → FAct
  | .internal a .. => a
  | .pending a .. => a

/-- The stack pointer of the innermost suspended activation (the top of
the stack if there is none). -/
def stkSp (FL : FlatLayout) : List FFrame → Nat
  | [] => FL.top
  | fr :: _ => (fframeAct fr).sp

/-- An activation's frame fits on the stack below `hi`. -/
structure Fits (FL : FlatLayout) (a : FAct) (hi : Nat) : Prop where
  base16 : a.base % 16 = 0
  lo : FL.stackLo + a.fl.size ≤ a.base
  caller : a.base ≤ a.callerSp
  hi : a.callerSp ≤ hi

/-- The suspended activations are nested. -/
def Nested (FL : FlatLayout) : List FFrame → Prop
  | [] => True
  | fr :: stk => Fits FL (fframeAct fr) (stkSp FL stk) ∧ Nested FL stk

/-- The geometry of a flat state. -/
def Geo (FL : FlatLayout) : FState → Prop
  | .run a _ _ stk _ => Fits FL a (stkSp FL stk) ∧ Nested FL stk
  | .wait stk _ sp _ => sp ≤ stkSp FL stk ∧ Nested FL stk
  | _ => True

/-! ### Live blocks -/

/-- The activation of a block call-stack frame. -/
def frameAct : Cfg.Frame → Cfg.Act
  | .internal _ _ _ a => a
  | .pending _ _ _ _ _ _ _ a => a

/-- The live slot instances of the suspended activations. -/
def stkLive (stk : List Cfg.Frame) : List BlockId := stk.flatMap fun fr => (frameAct fr).live

/-- The memory of a source state (empty if it has none). -/
def memOf : Cfg.State → Mem
  | .run _ _ _ _ m => m
  | .wait _ m => m
  | _ => Mem.empty

/-- The live slot instances of a source state. -/
def liveOf : Cfg.State → List BlockId
  | .run _ _ a stk _ => a.live ++ stkLive stk
  | .wait stk _ => stkLive stk
  | _ => []

/-- The flat memory of a flat state (every byte mapped, to zero, if it
has none: the memory facts of `Inv` say nothing of the final states). -/
def fmemOf : FState → FMem
  | .run _ _ _ _ f => f
  | .wait _ f _ _ => f
  | _ => fun _ => some 0

/-- `[x, x + n)` lies outside the stack and the 16 bytes below it. -/
def OutStack (FL : FlatLayout) (x n : Nat) : Prop := x + n + 16 ≤ FL.stackLo ∨ FL.top ≤ x

/-- Every live block is outside the stack, or one of the live slot
instances `L`. -/
def StackOwn (FL : FlatLayout) (ta : TA) (m : Mem) (L : List BlockId) : Prop :=
  ∀ b blk x, m.blocks b = some blk → blk.alive = true → ta b = some x → OutStack FL x blk.size ∨ b ∈ L

/-- The stack and the 16 bytes below it are mapped. -/
def StackMapped (FL : FlatLayout) (f : FMem) : Prop :=
  ∀ x, FL.stackLo - 16 ≤ x → x < FL.top → (f x).isSome

/-! ### The environment's live allocations and private bytes -/

/-- The environment's live allocations a flat state records: the running
activation's, or the wait state's (none in the other states). -/
def heapOf : FState → Heap
  | .run a _ _ _ _ => a.heap
  | .wait _ _ _ h => h
  | _ => []

/-- `x` lies in the extent of a symbol of the units (`FlatLayout.Private`
excludes it). -/
def InSym (gs : List Cfg.Unit) (FL : FlatLayout) (x : Nat) : Prop :=
  ∃ s n b, (s, n) ∈ symsOf gs ∧ FL.symAddr s = some b ∧ b ≤ x ∧ x < b + n

/-- **No live object is private to the environment** (`FlatLayout.Private`,
which the environment may change unlisted, `Flat.Scribble`): every live
allocation of the environment is recorded in the flat state's heap `H`,
and every other live object lies in the stack (or the 16 bytes below it)
or in a symbol's extent. -/
structure HeapInv (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) (m : Mem) (H : Heap) : Prop where
  recorded : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some x →
    (x, x + blk.size) ∈ H
  home : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.isObject = true → blk.owner ≠ .envHeap →
    ta b = some x → ∀ i, i < blk.size → (FL.stackLo - 16 ≤ x + i ∧ x + i < FL.top) ∨ InSym gs FL (x + i)
  /-- A writable live object other than the environment's allocations is
  writable in the flat machine whatever its heap (a slot in the stack, or
  a writable object of the units). -/
  homeW : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.isObject = true →
    kindWritable blk.kind = true → blk.owner ≠ .envHeap → ta b = some x → ∀ i, i < blk.size →
    writableB gs FL [] (x + i) = true
  /-- The environment's live allocations lie outside the symbols' extents. -/
  apart : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some x →
    ∀ i, i < blk.size → ¬ InSym gs FL (x + i)

/-! ### Function blocks -/

/-! ### Code -/

/-- `body`, `term` is the rest of a block of `fn`, a function of unit `u`. -/
def CodeAt (gs : List Cfg.Unit) (u : Nat) (fn : Func) (body : List Inst) (term : Term) : Prop :=
  (u, fn) ∈ funcsOf gs ∧ ∃ l blk, (l, blk) ∈ fn.blocks ∧ body <:+ blk.body ∧ term = blk.term

/-- Every suspended activation resumes the rest of a block of its function. -/
def StkCode (gs : List Cfg.Unit) : List Cfg.Frame → Prop
  | [] => True
  | .internal _ body term a :: stk => CodeAt gs a.unit a.fn body term ∧ StkCode gs stk
  | .pending _ _ _ _ _ body term a :: stk => CodeAt gs a.unit a.fn body term ∧ StkCode gs stk

def CodeOf (gs : List Cfg.Unit) : Cfg.State → Prop
  | .run body term a stk _ => CodeAt gs a.unit a.fn body term ∧ StkCode gs stk
  | .wait stk _ => StkCode gs stk
  | _ => True

/-! ### Premises on the units -/

/-- A call's arguments have the signature's parameter types, and its
destination the signature's result type. -/
def CallTyped : Inst → Prop
  | .op (.call dst _ sig args) => args.map (·.1) = sig.params ∧ ∀ x, dst = some x → some x.1 = sig.ret
  | _ => True

/-- A returned value has the function's result type. -/
def RetTyped (fn : Func) : Term → Prop
  | .ret (some e) => some e.1 = fn.sig.ret
  | _ => True

/-- What the bridge needs of the units beyond `Cfg.Ok`: the flat machine
checks the types of calls and returns, which the block semantics does
not, and it places every slot instance, which `MemInv` asks to be of
positive size. (The lowering produces such units; COMPILER-ARCH.md 3.3.) -/
structure ProgOk (gs : List Cfg.Unit) : Prop where
  ok : ∀ g ∈ gs, Cfg.Ok g
  slotPos : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ d ∈ fn.slots, 0 < d.size
  calls : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ l blk, (l, blk) ∈ fn.blocks → ∀ i ∈ blk.body, CallTyped i
  rets : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ l blk, (l, blk) ∈ fn.blocks → RetTyped fn blk.term

/-- An `alloc` names distinct slots, none of whose current instance is
live, in any execution from `m₀` (`FreshAllocs`, with distinctness: the
flat machine has one address per slot, so two instances of one slot
allocated together would be two live objects at one address). -/
def FreshAllocs' (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr ss body term a stk m log, Sem.Star (Cfg.lts gs E) (.wait [] m₀, []) tr
    (.run (.alloc ss :: body) term a stk m, log) → ss.Nodup ∧ ∀ s ∈ ss, a.instances [s] = []

/-! ### Open semantic gaps

Three places where the flat semantics, as specified, has behaviours the
block semantics lacks, so that `Bridge.correct` needs a decision outside
this lane (reported to the coordinator). They are stated as the
properties the proof would use, and are premises of the step obligation
until resolved.

* **Environment allocation over the units' memory.** The flat
  environment's allocation over `Owned` memory (the stack, the units'
  defined objects, their functions) is a contract violation
  (`Flat.EnvBadOps.allocBad`, so the flat machine steps to `envWrong`),
  but the C semantics' `Mem.EnvOps.alloc` allows it whenever some
  consistent placement puts the units' unrevealed blocks elsewhere. Then
  the flat `envWrong` has no source counterpart. `EnvAllocOwnedBad` is
  the missing source fact (false of the current C semantics).
* **Silent divergence of the environment.** The block semantics lets the
  environment idle during an external call only if the call's contract
  allows it (`Step.envIdle`, `Contract.diverge`); the flat machine has
  no contracts and idles during every external call. `IdleAllowed E` is
  the missing fact.
* **Calls in by C name.** Static functions of different units may share
  a name; the `callIn` event does not say which is meant
  (`CallInNamesUnambiguous`). -/

/-- The source rejects every environment allocation that meets the
units' memory under the layout. -/
def EnvAllocOwnedBad (gs : List Cfg.Unit) (FL : FlatLayout) : Prop :=
  ∀ (m : Mem) (a n : Nat), (∃ i, i < n ∧ (Owned gs FL (a + i) ∨ InSym gs FL (a + i))) →
    ∀ blk, (m.alloc n 1 (.object true) .envHeap).1.blocks m.next = some blk →
      ¬ Mem.ValidAddr (m.alloc n 1 (.object true) .envHeap).1 m.next blk a

/-- Every contract allows the environment to diverge at every point. -/
def IdleAllowed (E : EnvSpec) : Prop := ∀ log f args hist, (E.contract f).diverge log args hist

/-- Two functions of the units with one C name are one symbol: no static
function shares its name with another function of the units. The
environment calls in by C name (the `callIn` event, docs/C-SEMANTICS.md,
*Known imprecisions*), and the flat machine finds the function by it, so
with two static functions `f` of different units both callable (their
addresses shared) the block semantics may enter either and the flat
machine only the first. Distinct symbols (`FuncSymsUnique`) do not rule
this out; a `callIn` event naming the symbol would. -/
def CallInNamesUnambiguous (gs : List Cfg.Unit) : Prop :=
  ∀ u fn u' fn', (u, fn) ∈ funcsOf gs → (u', fn') ∈ funcsOf gs → fn.name.name = fn'.name.name →
    symOfRef u fn.name = symOfRef u' fn'.name

/-! ### The invariant -/

/-- **The simulation invariant**, for target addresses `ta`. -/
structure Inv (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) (ta : TA) (t : FState)
    (s : Cfg.State) (log : List Event) : Prop where
  reach : ∃ tr, Sem.Star (Cfg.lts gs E) (.wait [] m₀, []) tr (s, log)
  rel : StateRel gs FL ta t s
  geo : Geo FL t
  own : StackOwn FL ta (memOf s) (liveOf s)
  fn : FunInv (genvOf gs) gs FL ta (memOf s)
  code : CodeOf gs s
  mapped : StackMapped FL (fmemOf t)
  heap : HeapInv gs FL ta (memOf s) (heapOf t)

end VerifiedCC.Bridge
