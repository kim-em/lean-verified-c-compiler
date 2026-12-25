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
* every live block is outside the stack and the exclusion below it, or is
  a live instance of an activation of the source state (a slot instance,
  or a variadic activation's register save or overflow area), or is an
  environment allocation in the stack no call in progress holds
  (`StackOwn`): so the stack below the running activation and a
  returning activation's frame hold no live object of the units, and the
  free stack the environment uses holds only the environment's own;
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

/-- An activation's frame fits on the stack below `hi`, with its stack
pointer at the frame's floor and no live dynamic block (`FAct.SpStatic`,
which the entry rules establish and which no step of a program with no
dynamic form, `ProgOk.static`, changes). -/
structure Fits (FL : FlatLayout) (a : FAct) (hi : Nat) : Prop where
  sp : a.SpStatic
  base16 : a.base % 16 = 0
  lo : FL.stackLo + a.fl.size ≤ a.base
  caller : a.base ≤ a.callerSp
  hi : a.callerSp ≤ hi

theorem Fits.sp_eq {FL : FlatLayout} {a : FAct} {hi : Nat} (h : Fits FL a hi) : a.sp = a.base - a.fl.size := h.sp.1

theorem Fits.dyn_nil {FL : FlatLayout} {a : FAct} {hi : Nat} (h : Fits FL a hi) : a.dyn = [] := h.sp.2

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

/-- `[x, x + n)` ends at or below the start of the profile's exclusion
below the stack (`x + n + excl ≤ stackLo`; `FlatProfile.excl`, 16 bytes
on x86-64) or starts at or above the stack's top: for a nonempty range,
it is outside the stack and the exclusion. -/
def OutStack (FL : FlatLayout) (x n : Nat) : Prop := x + n + FL.prof.excl ≤ FL.stackLo ∨ FL.top ≤ x

/-! ### The units' calls in progress -/

/-- A call out's layout witness (`C.Event.extCall`'s `sp`) for a pending
call made with stack pointer `sp`: the end of its argument window, cut
at the top of the stack (`Flat.inWindow`; `Abi.outWitness` on the
machine). -/
def outWit (FL : FlatLayout) (sp : Nat) : Nat := min (sp + argWindow) FL.top

/-- The units' calls in progress of a call stack, innermost first, below
a chain of activations whose outermost one so far has frame base `b` and
which waits for a call out with witness `out`, if it does: each chain of
activations entered by one call in (`C.ActiveCall`: the stack's bottom,
the frame base of the activation the call in entered, the witness of the
call out it waits for). -/
def callsOf (FL : FlatLayout) (out : Option Nat) (b : Nat) : List FFrame → List ActiveCall
  | [] => [⟨FL.stackLo, b, out⟩]
  | .internal a .. :: stk => callsOf FL out a.base stk
  | .pending a .. :: stk => ⟨FL.stackLo, b, out⟩ :: callsOf FL (some (outWit FL a.sp)) a.base stk

/-- The units' calls in progress while the environment has control with
call stack `stk`: those of the pending call out's chain and below (none
if no call out is pending). -/
def waitCalls (FL : FlatLayout) : List FFrame → List ActiveCall
  | .pending a .. :: stk => callsOf FL (some (outWit FL a.sp)) a.base stk
  | _ => []

/-- **The units' calls in progress in a flat state**, as the block
semantics reads them off the trace (`C.activeCalls`, `Inv.calls`). -/
def flatCalls (FL : FlatLayout) : FState → List ActiveCall
  | .run a _ _ stk _ => callsOf FL none a.base stk
  | .wait stk _ _ _ => waitCalls FL stk
  | _ => []

/-- The calls in progress the trace `log` records are those of the flat
state `t`, while it runs or waits (`flatCalls`). -/
def CallsOK (FL : FlatLayout) (log : List Event) (t : FState) : Prop :=
  match t with
  | .run .. | .wait .. => activeCalls log = flatCalls FL t
  | _ => True

/-- The activation's frame keeps its bottom `argWindow` bytes free of
slots, inside the frame (`FrameLayout.WF.out`, for a function that may
call out, which also keeps them below the return slot): while its call
out is pending they are the environment's (`Flat.inWindow`). A variadic
function's register save area lies above them too (`FrameLayout.WF.va`). -/
def _root_.VerifiedCC.IR.Cfg.FAct.Room (a : FAct) : Prop :=
  argWindow ≤ a.fl.size ∧ (∀ d ∈ a.fn.slots, ∀ o, a.fl.slotOff d.id = some o → o + argWindow ≤ a.fl.size) ∧
    (a.fn.va.isSome = true → ∀ r, a.fl.vaOff = some r → r + argWindow ≤ a.fl.size)

/-- Every pending call's activation has room for the argument window. -/
def PendRoom : List FFrame → Prop
  | [] => True
  | .internal .. :: stk => PendRoom stk
  | .pending a .. :: stk => a.Room ∧ PendRoom stk

/-- Every pending call of a flat state's call stack has room for its
argument window, and the environment has control only between calls of
the units (`Flat.NotInternal`). -/
def StkRoom : FState → Prop
  | .run _ _ _ stk _ => PendRoom stk
  | .wait stk _ _ _ => PendRoom stk ∧ NotInternal stk
  | _ => True

/-- **The overflow area of a variadic activation lies in its caller's
recorded one** (varargs-defs 1a-ii, `Cfg.FAct.vaOut`): the activation
`a` (flat `fa`) is entered by an internal call, from the frame on top of
`fstk`, whose aligned stack pointer is `fa`'s frame base and whose
recorded overflow area holds `a`'s, inside its outgoing area, below
its frame base. (A call in
enters no variadic function, `Cfg.CallInTarget`.) -/
def VaOutAt (m : Mem) (a : Cfg.Act) (fa : FAct) : List FFrame → Prop
  | .internal c .. :: _ => ∀ vf, a.va = some vf →
      ∃ blk, m.blocks vf.ovf = some blk ∧ frameBase c.sp = fa.base ∧ blk.size ≤ c.vaOut ∧
        fa.base + blk.size ≤ c.base ∧ fa.base + blk.size ≤ c.sp + c.fl.outArea
  | _ => a.va = none

/-- `VaOutAt` for every suspended activation. -/
def VaOutStk (m : Mem) : List Cfg.Frame → List FFrame → Prop
  | fr :: stk, ffr :: fstk => VaOutAt m (frameAct fr) (fframeAct ffr) fstk ∧ VaOutStk m stk fstk
  | _, _ => True

/-- `VaOutAt` for every activation of a state. -/
def VaOK : FState → Cfg.State → Prop
  | .run fa _ _ fstk _, .run _ _ a stk m => VaOutAt m a fa fstk ∧ VaOutStk m stk fstk
  | .wait fstk _ _ _, .wait stk m => VaOutStk m stk fstk
  | _, _ => True

/-- Every live block is outside the stack, or one of the live blocks
`L` (the live slot instances, and the register save areas and overflow
areas of variadic activations, varargs-defs 1a-ii), or an allocation of the environment (a stack buffer it
announced) at or above the stack's bottom, of positive size, outside the stack every call
in progress `C` holds (`C.ActiveCall.Holds`). -/
def StackOwn (FL : FlatLayout) (ta : TA) (m : Mem) (L : List BlockId) (C : List ActiveCall) : Prop :=
  ∀ b blk x, m.blocks b = some blk → blk.alive = true → ta b = some x → OutStack FL x blk.size ∨ b ∈ L ∨
    (blk.owner = .envHeap ∧ FL.stackLo ≤ x ∧ 0 < blk.size ∧ ∀ i, i < blk.size → ∀ c ∈ C, ¬ c.Holds (x + i))

/-- The stack `[stackLo, top)` is mapped. This says nothing of the
exclusion below it: in an x86-64 loaded image its bytes are the upper
end of the unmapped guard (`X64.Loaded.guard` with `Open.Boundary.guard`),
a fact of the loader, not of this predicate; they are kept free of blocks
and owned by the units (`Clear`, `Owned`), but no step of either
semantics reads or writes them. -/
def StackMapped (FL : FlatLayout) (f : FMem) : Prop :=
  ∀ x, FL.stackLo ≤ x → x < FL.top → (f x).isSome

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
and every byte of every other live object lies in the stack (or the
exclusion below it) or in some symbol's extent. -/
structure HeapInv (gs : List Cfg.Unit) (FL : FlatLayout) (ta : TA) (m : Mem) (H : Heap) : Prop where
  recorded : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some x →
    (x, x + blk.size) ∈ H
  home : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.isObject = true → blk.owner ≠ .envHeap →
    ta b = some x → ∀ i, i < blk.size → (FL.stackLo - FL.prof.excl ≤ x + i ∧ x + i < FL.top) ∨ InSym gs FL (x + i)
  /-- A writable live object other than the environment's allocations is
  writable in the flat machine whatever its heap (a slot in the stack, or
  a writable object of the units). -/
  homeW : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.isObject = true →
    wSel blk = true → blk.owner ≠ .envHeap → ta b = some x → ∀ i, i < blk.size →
    writableB gs FL [] (x + i) = true
  /-- The environment's live allocations lie outside the symbols' extents. -/
  apart : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some x →
    ∀ i, i < blk.size → ¬ InSym gs FL (x + i)
  /-- The environment's live allocations have revealed addresses (it
  announces each one at its address, `C.Mem.EnvOps.alloc`). -/
  revealed : ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → blk.addr.isSome = true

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
  | .ret (some e) _ => some e.1 = fn.sig.ret
  | _ => True

/-- An instruction is no dynamic allocation of milestone 9 (`dynAlloc`,
`alloca`), interim: the bridge does not cover them until milestone 9's
PR 4b. (The dynamic pointer operations, `ptrAddDyn` and `ptrDiffDyn`,
are covered, and so are the atomic operations since
docs/design/ATOMICS.md's PR A2, an atomic access that hits a volatile
bit (`Cfg.Step.atomVol`, the flat machine's `FStep.atomVol`) since
A5-1c-iii, and the varargs builtins since varargs-defs PR 1b-ii.) -/
def StaticInst : Inst → Prop
  | .dynAlloc .. | .alloca .. => False
  | _ => True

/-- A return's `first` list is empty (interim, as `StaticInst`): the
dynamic slots it names are milestone 9's PR 4b. -/
def StaticTerm : Term → Prop
  | .ret _ first => first = []
  | _ => True

/-- A function has no dynamic allocation form of milestone 9
(`StaticInst`, `StaticTerm`, no declared dynamic slot). -/
def StaticFn (fn : Func) : Prop :=
  fn.dyns = [] ∧ ∀ l blk, (l, blk) ∈ fn.blocks → (∀ i ∈ blk.body, StaticInst i) ∧ StaticTerm blk.term

/-- A function with no dynamic allocation has the static frame header,
the return slot alone. -/
theorem StaticFn.headerSize {fn : Func} (h : StaticFn fn) (P : FlatProfile) : fn.headerSize P = P.retSlot := by
  unfold Func.headerSize
  rw [if_neg]
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
  intro lb hlb i hi
  have := (h.2 lb.1 lb.2 hlb).1 i hi
  cases i <;> first | rfl | exact this.elim

/-- No function of the units has a dynamic allocation form
(`ProgOk.static`). -/
def StaticProg (gs : List Cfg.Unit) : Prop := ∀ u fn, (u, fn) ∈ funcsOf gs → StaticFn fn

/-- What the bridge needs of the units beyond `Cfg.Ok`: the flat machine
checks the types of calls and returns, which the block semantics does
not, and it places every slot instance, which `MemInv` asks to be of
positive size. (The lowering produces such units; COMPILER-ARCH.md 3.3.)
Until milestone 9's PR 4b, also no dynamic allocation form (`static`:
no declared dynamic slot, no `dynAlloc` or `alloca`, no return with a
nonempty `first`). PR 4b discharges it. And a variadic function's
initial offsets are those of its parameters' types (`vaFix`, as the
lowering computes them: `Main.vaFix_of_pipeline`). -/
structure ProgOk (gs : List Cfg.Unit) : Prop where
  ok : ∀ g ∈ gs, Cfg.Ok g
  slotPos : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ d ∈ fn.slots, 0 < d.size
  calls : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ l blk, (l, blk) ∈ fn.blocks → ∀ i ∈ blk.body, CallTyped i
  rets : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ l blk, (l, blk) ∈ fn.blocks → RetTyped fn blk.term
  static : StaticProg gs
  /-- No slot has a volatile bit (`IR.NoVolTy` of its declared type in
  its function's tables; `Main.slotNoVol_of_pipeline`). No proof of the
  bridge uses it: the flat machine places the live frames' volatile
  slot bytes (`Cfg.volAllB`, `Cfg.FAct.volSlotB`; the third volatile
  flip, docs/design/VOLATILE.md, `Bridge/FrameVol.lean`). The lowering
  admits no parameter or automatic object with a volatile part until
  the flip's admission, which deletes this. -/
  slotNoVol : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ d ∈ fn.slots, NoVolTy (fn.tables.declTy u d.type)
  /-- A variadic function's initial offsets are its parameters'
  (`IR.fvaFixed`, as Lower's `vaOf` computes them from the C types):
  the variadic slots' places then do not overlap (`IR.fvaFixed_fp`), and
  are where a caller passing the arguments the external way puts them. -/
  vaFix : ∀ u fn, (u, fn) ∈ funcsOf gs → ∀ v, fn.va = some v → v = fvaFixed fn.params

/-- The code of a running activation has no dynamic allocation form
(`ProgOk.static`). -/
theorem static_of_code {gs : List Cfg.Unit} (hs : StaticProg gs) {u : Nat} {fn : Func} {body : List Inst} {term : Term}
    (hc : CodeAt gs u fn body term) : (∀ i ∈ body, StaticInst i) ∧ StaticTerm term ∧ fn.dyns = [] := by
  obtain ⟨hmem, l, blk, hlb, hsuf, rfl⟩ := hc
  have h := (hs _ _ hmem).2 l blk hlb
  exact ⟨fun i hi => h.1 i (hsuf.subset hi), h.2, (hs _ _ hmem).1⟩

/-- What flat progress needs of the code (milestone 9, interim): no
dynamic allocation and no declared dynamic slot (whose release has no
step unless it pops the newest segment), which the bridge does not cover
until PR 4b. -/
def NoStuckCode (gs : List Cfg.Unit) : Prop :=
  ∀ u fn body term, CodeAt gs u fn body term → (∀ i ∈ body, i.isDyn = false) ∧ fn.dyns = []

theorem StaticProg.noStuck {gs : List Cfg.Unit} (hs : StaticProg gs) : NoStuckCode gs := by
  intro u fn body term hc
  obtain ⟨hi, -, hd⟩ := static_of_code hs hc
  refine ⟨fun i hm => ?_, hd⟩
  have := hi i hm
  cases i <;> first | rfl | exact this.elim

/-- An `alloc` names distinct slots, none of whose current instance is
live, in any execution from `m₀` (`FreshAllocs`, with distinctness: the
flat machine has one address per slot, so two instances of one slot
allocated together would be two live objects at one address). -/
def FreshAllocs' (gs : List Cfg.Unit) (E : EnvSpec) (m₀ : Mem) : Prop :=
  ∀ tr ss body term a stk m log, Sem.Star (Cfg.lts gs E) (.wait [] m₀, []) tr
    (.run (.alloc ss :: body) term a stk m, log) → ss.Nodup ∧ ∀ s ∈ ss, a.instances [s] = []

/-! ### The environment's allocations

The flat environment may not allocate over `Owned` memory (the profile's
exclusion below the stack, the units' defined objects, their functions; the stack
itself is not owned, so it may announce a stack buffer there):
that is a contract violation (`Flat.EnvBadOps.allocBad`). It may
allocate over the extent of another symbol of the units (an object or
function of the environment that they declare); in the flat machine
that leaves each byte there as writable as it was (`Cfg.writableB`).
The source rejects both allocations through the image's area
(`EnvSpec.imageArea`, `Mem.EnvBadOps.allocBad`), which `Bridge.Correct`
asks to cover them (`ImageAreaOK`): the C semantics knows no layout and
no stack, and `Mem.ValidAddr` alone could accept an allocation over an
unrevealed block of the units that no placement constraint pins, over
the stack, or over a symbol that has no block (a
declaration the units do not use, which `Cfg.syms` leaves out, as
`C.Linked.syms` does, but the layout places, `FlatLayout.WF.sym`). -/

/-- The image's area covers the memory the units own and every symbol's
extent in the layout. -/
def ImageAreaOK (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) : Prop :=
  ∀ x, Owned gs FL x ∨ InSym gs FL x → E.imageArea x

/-! ### The invariant -/

/-- **The simulation invariant**, for target addresses `ta`. -/
structure Inv (gs : List Cfg.Unit) (E : EnvSpec) (FL : FlatLayout) (m₀ : Mem) (ta : TA) (t : FState)
    (s : Cfg.State) (log : List Event) : Prop where
  reach : ∃ tr, Sem.Star (Cfg.lts gs E) (.wait [] m₀, []) tr (s, log)
  rel : StateRel gs FL ta t s
  geo : Geo FL t
  own : StackOwn FL ta (memOf s) (liveOf s) (flatCalls FL t)
  fn : FunInv (genvOf gs) gs FL ta (memOf s)
  code : CodeOf gs s
  mapped : StackMapped FL (fmemOf t)
  heap : HeapInv gs FL ta (memOf s) (heapOf t)
  /-- The calls in progress the trace records are the flat state's. -/
  calls : CallsOK FL log t
  /-- Every pending call has room for its argument window; the
  environment has control only between calls of the units. -/
  room : StkRoom t
  /-- Each variadic activation's overflow area lies in its caller's
  recorded one (`VaOK`). -/
  va : VaOK t s

end VerifiedCC.Bridge
