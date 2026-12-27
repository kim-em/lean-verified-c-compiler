/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Sem

/-!
# Regression tests of the `Cfg` semantics, independent of any proof

These tests import only the definitions (`IR/Cfg/Sem.lean` and what it
builds on), like `C/SemTests.lean` for the C semantics.
They are ordinary regression tests: the compiler's IRs are outside the
mutation scope, covered by the proofs (docs/design/MUTATIONS.md).

The instruction rules are a parameter of the semantics (lane A's, not
yet written); the tests use small rules of their own (`R`: temporaries,
constants, `+`, symbol and slot addresses; `set`), which is enough for
the rules this file tests, all of them `Cfg`'s own:

* edges: `branch_takes_true`, `branch_undef_ub` (`Step.branch`,
  `Step.branchUB`), `edge_simultaneous` (`Act.enter`, `Temps.setAll`);
* slots: `alloc_scope_first` (`Step.alloc`: the new scope first in
  `Act.live`), `alloc_unplaceable_ub` (`AllocSlots`, `Step.allocUB`),
  `free_kills` (`Step.free`);
* returns: `ret_frees_live` (`Step.retInternal`), `ret_none_nonvoid_defined`
  (`retVal`), `retOut_local_exposed` (`Step.retOut`: the value is
  converted while the activation's objects are alive);
* dynamic slots and `alloca` (milestone 9): `dynAlloc_front`,
  `dynAlloc_zero_bytes` (`Step.dynAlloc`, `allocDyn`, `C.vlaBytes`),
  `dynAlloc_indet_ub`, `dynAlloc_unplaceable_ub` (`Step.dynAllocUB`),
  `dynAlloc_undeclared_stuck`, `free_dynamic` (`Step.free`),
  `alloca_appended` (`Step.alloca`: at the end of `Act.live`),
  `alloca_indet_ub` (`Step.allocaUB`), `ret_first_frees_first`
  (`Act.retFrees`: a return's `first` dies first); `dynAlloc_fail_size`
  (a size that does not evaluate; an undeclared slot stays stuck),
  `alloca_unplaceable_ub`, `free_two_dynamic` (the free list's order),
  `ret_two_first` (`first`'s order), `ret_first_failures` (`retUB`,
  `retIndetUB`, `retOutUB` with a nonempty `first`),
  `retOut_first_dynamic` (`Step.retOut`: converted before the death;
  after it the dead array's address 32 is no longer shared, the
  surviving global's 64 still is), `retOut_reveal_dynamic` (the cleanup
  starts from the memory the conversion revealed), `ret_two_first_in_order`
  (`first = [3, 4]` against the same live list), `alloca_fits_boundary`
  (the last size that fits, `Mem.addrBound - 16`, and the first that
  does not), `alloca_zero_twice_ret` (two one-byte blocks,
  dying in allocation order after the static instance), `alloca_fail_size`,
  `dynAlloc_rebinds` (a new instance after the old one's end rebinds the
  slot), `dynAlloc_typed` (a `const` array's block, C's typed one, and a
  size that is not the instance's);
  `alloca_fresh_stale_binding` (an `alloca` after a VLA's end takes a
  block that is not the slot's stale binding, nor live, nor any slot's),
  `dynAlloc_fresh_across_call` (a one-site loop's VLA live across an
  external call: freed after the call returns, and at the site again it
  has no live instance and the next allocation binds a new block);
  from startup (`.wait []`, a `callIn`, along a `Star` of `ltsWith`):
  `alloca_fresh_from_startup` (the stale-binding sequence in the
  called function's entry block, `FreshAllocas`'s conditions where the
  `alloca` is reached), `dynAlloc_fresh_across_callback` (the loop's VLA
  live across an external call during which the environment calls back
  another function, the trace the five events, and `FreshDynAllocs`'s
  conclusion at the site again);
* calls: `call_internal_silent`, `call_external_event` (`CallStep`),
  `extRet_sets_dst` (`Step.extRet`, `Act.setDst`), `call_va_enters`
  (`CallStep.internal` into a variadic definition: `VaEntry.va`),
  `call_resParam_enters` (an internal call into a temp entry parameter and
  a slot parameter: the head in the temporary, one block, for the slot),
  `callIn_resParam` (a call in to a temp entry parameter, `Func.resParam`:
  the argument in the temporary, no block; `callIn_resParam_not_wrong`:
  not also undefined);
* symbols: `syms_shared_and_static` (`syms`, `resolve`);
* the environment: `idle_needs_contract` (`Step.envIdle`), `idle_forbidden_envBad`
  (`Step.envIdle`: no finite violation);
* floating values at the ABI boundary: `flt_abi_bits` (`ToAbi`, `OfAbi`,
  `ToAbiRet.missingFlt`: the bits, a NaN's payload kept, of class SSE),
  `flt_ofAbi_class_width` (`OfAbi`: class and width checked);
* pointers to functions at the ABI boundary: `fnPtr_ofAbi` (`OfAbi.fnPtr`:
  a marked pointer is the function exposed at the address if there is
  one, else the bare address, the memory unchanged).
-/

namespace VerifiedCC.IR.Cfg.SemTests

open VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.C (Val Mem Event EnvSpec BlockId)
open VerifiedCC.Sem

/-! ### Test instruction rules -/

/-- Evaluation of the expressions the tests use. -/
def ev (c : Ctx) (ρ : Temps) : {t : Sty} → Expr t → Option Val
  | _, .temp x => some (ρ ⟨_, x⟩)
  | _, @Expr.const _ s v => some (.int (if s then v.toInt else v.toNat))
  | _, @Expr.bin w s .add a b => match ev c ρ a, ev c ρ b with
    | some (.int x), some (.int y) => (C.intArith .add s w.n x y).map .int
    | _, _ => none
  | _, .sym g => (c.sym g).map fun b => .ptr (.blk b 0 .whole)
  | _, .slot s => (c.slot s).map fun b => .ptr (.blk b 0 .whole)
  | _, _ => none

/-- The one instruction the tests run: `x := e`. -/
inductive ex : Ctx → Temps → Mem → Instr → Temps → Mem → Prop
  | set {c ρ m t} {x : Temp t} {e : Expr t} {v} : ev c ρ e = some v → ex c ρ m (.set x e) (ρ.set ⟨t, x⟩ v) m

def R : InstrSem := ⟨ev, ex, fun _ _ _ _ _ _ _ => False, fun _ _ _ _ _ _ _ => False⟩

def x0 : Temp .cint := ⟨0⟩
def x1 : Temp .cint := ⟨1⟩

/-- Temporaries `x0 = a`, `x1 = b`. -/
def temps2 (a b : Val) : Temps := (Temps.init.set ⟨_, x0⟩ a).set ⟨_, x1⟩ b

def intSig : Sig := { params := [], ret := some .cint }
def voidSig : Sig := { params := [], ret := none }

/-- `int` and `char[n]`, the slots' declared types. -/
def intQ : LeanCFrontend.Ast.QualType := .mk (.int .int) {} none
def charsQ (n : Nat) : LeanCFrontend.Ast.QualType := .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

/-- A function with slots 0 and 1 (an `int` each), slot 2 (a `char[2 ^ 64]`)
and the given blocks. -/
def fn (sig : Sig) (blocks : List (Label × Block)) : Func :=
  { name := ⟨"f", false⟩, sig,
    slots := [⟨0, 4, 4, false, intQ⟩, ⟨1, 4, 4, false, intQ⟩, ⟨2, 2 ^ 64, 1, false, charsQ (2 ^ 64)⟩],
    params := [], entry := 0, blocks }

def blkRet (v : Option AExpr) : Block := { params := [], body := [], term := .ret v }

def act (f : Func) (ρ : Temps) (slots : SlotId → Option BlockId := fun _ => none) (live : List BlockId := []) : Act :=
  { unit := 0, fn := f, slots, live, temps := ρ }

/-! ### Edges -/

def twoWay : Func := fn intSig [(1, blkRet (some ⟨_, .const (s := true) (w := .b32) 1⟩)),
  (2, blkRet (some ⟨_, .const (s := true) (w := .b32) 2⟩))]

/-- A branch on a nonzero integer takes the first edge (C11 6.8.4.1p2). -/
theorem branch_takes_true (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [] (.branch (.temp x0) ⟨1, []⟩ ⟨2, []⟩) (act twoWay (temps2 (.int 2) (.int 0))) [] m) none
      (.run [] (.ret (some ⟨_, .const (s := true) (w := .b32) 1⟩)) (act twoWay (temps2 (.int 2) (.int 0))) [] m) :=
  .branch (v := .int 2) (b := true) (blk := blkRet (some ⟨_, .const (s := true) (w := .b32) 1⟩)) rfl rfl
    ⟨rfl, [], rfl, rfl, rfl⟩

/-- A branch on an indeterminate integer is undefined, and takes no edge. -/
theorem branch_undef_ub (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [] (.branch (.temp x0) ⟨1, []⟩ ⟨2, []⟩) (act twoWay Temps.init) [] m) none .wrong ∧
    ∀ l s', Step R [] E [] (.run [] (.branch (.temp x0) ⟨1, []⟩ ⟨2, []⟩) (act twoWay Temps.init) [] m) l s' →
      s' = .wrong := by
  refine ⟨.branchUB fun v h => ?_, fun l s' h => ?_⟩
  · cases h; rfl
  · cases h with
    | branch hv ht => cases hv; cases ht
    | branchUB => rfl
    | branchEdgeUB => rfl

/-- The target of a swap: parameters `x0`, `x1`. -/
def swapBlk : Block := { params := [⟨_, x0⟩, ⟨_, x1⟩], body := [], term := .ret (some ⟨_, .temp x0⟩) }

def swapFn : Func := fn intSig [(1, swapBlk)]

/-- An edge transfers its arguments simultaneously: jumping with
`(x1, x0)` to a block with parameters `(x0, x1)` swaps them. -/
theorem edge_simultaneous (E : EnvSpec) (m : Mem) :
    ∃ a', Step R [] E [] (.run [] (.jump ⟨1, [⟨_, .temp x1⟩, ⟨_, .temp x0⟩]⟩) (act swapFn (temps2 (.int 1) (.int 2))) [] m)
      none (.run swapBlk.body swapBlk.term a' [] m) ∧ a'.temps ⟨_, x0⟩ = .int 2 ∧ a'.temps ⟨_, x1⟩ = .int 1 :=
  ⟨_, .jump ⟨rfl, [.int 2, .int 1], rfl, rfl, rfl⟩, rfl, rfl⟩

/-! ### Slots -/

/-- The memory with one `int` object, block 0. -/
def mem1 : Mem := (Mem.empty.alloc 4 4 (({} : ObjTables).declTy 0 intQ) (.object true) .unit false).1

theorem mem1_consistent : Mem.Consistent mem1 (fun _ => 16) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [mem1, Mem.alloc, Mem.update, Mem.empty] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [mem1, Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
      subst hb; refine ⟨rfl, by decide, by decide, fun a ha => by cases ha⟩
    · simp [mem1, Mem.alloc, Mem.update, Mem.empty, h] at hb
  · by_cases h : b = 0
    · by_cases h' : b' = 0
      · exact absurd (h.trans h'.symm) hne
      · simp [mem1, Mem.alloc, Mem.update, Mem.empty, h'] at hb'
    · simp [mem1, Mem.alloc, Mem.update, Mem.empty, h] at hb

def bodyFn : Func := fn voidSig [(0, blkRet none)]

/-- `alloc [0]` creates a new instance of slot 0 (block 0 of the empty
memory), and the new scope comes first among the live instances, before
those allocated earlier (here a stand-in block 7), so that a return frees
it first, as the C semantics does (`Cont.scopes`). -/
theorem alloc_scope_first (E : EnvSpec) :
    ∃ a', Step R [] E [] (.run [.alloc [0]] (.ret none) (act bodyFn Temps.init (live := [7])) [] Mem.empty) none
      (.run [] (.ret none) a' [] mem1) ∧ a'.live = [0, 7] ∧ a'.slots 0 = some 0 :=
  ⟨_, .alloc (.cons rfl ⟨_, mem1_consistent⟩ .nil), rfl, rfl⟩

/-- An object that no placement can hold (slot 2, of `2 ^ 64` bytes) is
undefined (the explicit restriction), and gets no instance. -/
theorem alloc_unplaceable_ub (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [.alloc [2]] (.ret none) (act bodyFn Temps.init) [] m) none .wrong := by
  refine .allocUB (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; rfl) ?_
  rintro ⟨σ, m', bs, h⟩
  cases h with
  | cons hd hc _ =>
    simp only [act, bodyFn, fn, Func.slotDecl] at hd
    cases hd
    obtain ⟨pl, hpl, -⟩ := hc
    have := (hpl m.next _ (by simp [Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
    simp only [Mem.addrBound] at this; omega

/-- `free [0]` ends the lifetime of slot 0's live instance and removes it
from the live instances. -/
theorem free_kills (E : EnvSpec) :
    ∃ a' m', Step R [] E [] (.run [.free [0]] (.ret none) (act bodyFn Temps.init (fun s => if s = 0 then some 0 else none) [0])
      [] mem1) none (.run [] (.ret none) a' [] m') ∧ a'.live = [] ∧ (m'.aliveB 0 = false) :=
  ⟨_, _, .free, rfl, rfl⟩

/-! ### Returns -/

def caller : Act := act bodyFn Temps.init

/-- Returning into a caller frees the activation's live instances. -/
theorem ret_frees_live (E : EnvSpec) :
    ∃ m', Step R [] E [] (.run [] (.ret none) (act bodyFn Temps.init (live := [0])) [.internal none [] (.ret none) caller] mem1)
      none (.run [] (.ret none) caller [] m') ∧ m'.aliveB 0 = false :=
  ⟨_, .retInternal rfl (by simp [act, Val.Indet, bodyFn, fn, voidSig]), rfl⟩

/-- Falling off the end of a function with a result (`ret none`) returns
no value (`.void`, C11 6.9.1p12, as the C semantics' `nullStop`): the
return into a caller of the units is defined (only a use of the value
is undefined), and the environment receives any bits of the result's
width. -/
theorem ret_none_nonvoid_defined (E : EnvSpec) (m : Mem) (x : BitVec 32) :
    Step R [] E [] (.run [] (.ret none) (act (fn intSig []) Temps.init) [.internal none [] (.ret none) caller] m) none
      (.run [] (.ret none) caller [] m) ∧
    ToAbiRet m (some .cint) .void m (some (.mk 32 x)) :=
  ⟨.retInternal rfl (by simp [Val.Indet]), .missing (t := .cint) rfl⟩

/-- Block 0 of `mem1`, as `Mem.alloc` makes it (`mem1_blocks_0`). -/
def obj0 : C.Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := ({} : ObjTables).declTy 0 intQ }

theorem mem1_blocks_0 : mem1.blocks 0 = some obj0 := rfl

/-- Block 0 of `mem1`, revealed at 16 and exposed. -/
def blkE : C.Block := { obj0 with addr := some 16, exposed := true }

def exposedObj : Mem := mem1.update 0 blkE

def ptrFn : Func := fn { params := [], ret := some .ptr } []

/-- Returning the address of a local to the environment is defined: the
value is converted to its ABI value (16) while the object is alive, and
only then does the object die (C11 6.2.4p2 makes the pointer
indeterminate afterwards, not before). -/
theorem retOut_local_exposed (E : EnvSpec) :
    ∃ m', Step R [] E [] (.run [] (.ret (some ⟨_, .slot 0⟩)) (act ptrFn Temps.init (fun _ => some 0) [0]) [] exposedObj)
      (some (.retOut (some (.mk 64 16)) fun _ => none)) (.wait [] m') := by
  have hb : exposedObj.blocks 0 = some blkE := by simp [exposedObj, Mem.update]
  -- After the return no block is alive, so nothing is shared.
  have hdead : ∀ b blk', (((exposedObj.update 0 { blkE with exposed := true }).freeAll
      (act ptrFn Temps.init (fun _ => some 0) [0]).live).blocks b = some blk') → blk'.alive = false := by
    intro b blk' hb'
    by_cases h : b = 0
    · subst h
      simp [act, Mem.freeAll, Mem.free, Mem.update, exposedObj, blkE] at hb'
      subst hb'; rfl
    · simp [act, Mem.freeAll, Mem.free, Mem.update, exposedObj, mem1, Mem.alloc, Mem.empty, h] at hb'
  refine ⟨_, .retOut (by intro _ _ _ _ _ h; cases h) rfl
    (.plain <| .val (.ptr ⟨_, hb, rfl⟩ (.blk hb (by decide) (.mk (.known hb rfl rfl) hb))))
    (.done fun b blk hr _ => ?_)
    (.done fun _ ⟨_, b, blk', _, _, ⟨hb', ha, _⟩, _⟩ => by simp [hdead b blk' hb'] at ha)
    fun _ b blk' _ ⟨hb', ha, _⟩ => by simp [hdead b blk' hb'] at ha⟩
  obtain ⟨⟨blk', hb', ha⟩, -⟩ := hr
  simp [hdead b blk' hb'] at ha

/-! ### Calls -/

/-- A unit defining `g` and declaring the external `h`. -/
def gFn : Func := { name := ⟨"g", false⟩, sig := voidSig, slots := [], params := [], entry := 0, blocks := [(0, blkRet none)] }

def unitG : Unit := { target := "x86_64-linux", syms := [⟨"h", false⟩, ⟨"g", false⟩], globals := [], decls := [⟨⟨"h", false⟩, voidSig, false⟩], funcs := [gFn] }

/-- The memory with `h` (block 0, the environment's) and `g` (block 1,
unit 0's), as in the startup state. -/
def memGH : Mem := ((Mem.empty.alloc 1 1 .untyped (.function none "h") .env false).1.alloc 1 1 .untyped (.function (some 0) "g") .unit false).1

theorem syms_GH : syms [unitG] = [⟨none, "h"⟩, ⟨none, "g"⟩] := by decide

def callerG : Act := { unit := 0, fn := gFn, slots := fun _ => none, live := [], temps := Temps.init }

theorem memGH_blocks (b : BlockId) (blk : C.Block) (h : memGH.blocks b = some blk) :
    blk.exposed = false ∧ blk.size = 1 := by
  by_cases h1 : b = 1
  · subst h1; simp [memGH, Mem.alloc, Mem.update, Mem.empty] at h; subst h; exact ⟨rfl, rfl⟩
  · by_cases h0 : b = 0
    · subst h0; simp [memGH, Mem.alloc, Mem.update, Mem.empty] at h; subst h; exact ⟨rfl, rfl⟩
    · simp [memGH, Mem.alloc, Mem.update, Mem.empty, h0, h1] at h

/-- `memGH`'s blocks are functions, not objects: none can be shared
bytes. -/
theorem memGH_notObject (b : BlockId) (blk : C.Block) (h : memGH.blocks b = some blk) : ¬ blk.isObject := by
  by_cases h1 : b = 1
  · subst h1; simp [memGH, Mem.alloc, Mem.update, Mem.empty] at h; subst h; decide
  · by_cases h0 : b = 0
    · subst h0; simp [memGH, Mem.alloc, Mem.update, Mem.empty] at h; subst h; decide
    · simp [memGH, Mem.alloc, Mem.update, Mem.empty, h0, h1] at h

/-- Nothing in `memGH` is reachable from no roots: there is nothing to share. -/
theorem memGH_closed : Mem.ExposeClosure [] memGH memGH := by
  refine .done fun b blk hr _ => ?_
  obtain ⟨-, ⟨blk', hb, he⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, -, hi, -⟩⟩ := hr
  · rw [(memGH_blocks b blk' hb).1] at he; cases he
  · cases hv
  · rw [(memGH_blocks b' blk' hb').2] at hi; omega

/-- A call to a function the units define is internal: no event, and the
callee starts at its entry block. -/
theorem call_internal_silent (E : EnvSpec) :
    Step R [unitG] E [] (.run [.op (.call none (.direct ⟨"g", false⟩) voidSig [])] (.ret none) callerG [] memGH) none
      (.run [] (.ret none) (Act.start 0 gFn (fun _ => none) [] []) [.internal none [] (.ret none) callerG] memGH) := by
  refine .call (.internal (p := .blk 1 0 .whole) (b := 1) (vs := []) (u := 0) (sym := "g") (fn := gFn)
    (eb := blkRet none) (σ := fun _ => none) (bs := []) (m' := memGH) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl rfl (by simp [SigFits, gFn])
    (by simp) .nil .plain rfl)
  decide

/-- `g`, now variadic with no named parameter: its entry frame starts
at `gp_offset` 0, `fp_offset` 48 and overflow offset 0. -/
def gVa : Func := { gFn with va := some (0, C.vaGpEnd, 0) }

def unitGVa : Unit := { unitG with funcs := [gVa] }

/-- `g` as `void g(int, ...)`: one named `int` parameter, slot 0, and
the offsets past it, `gp_offset` 8, `fp_offset` 48, overflow offset 0
(`fvaFixed`). -/
def slotI : SlotDecl := { id := 0, size := 4, align := 4 }

def gVaI : Func :=
  { gFn with
    va := some (8, C.vaGpEnd, 0)
    slots := [slotI]
    params := [(0, .cint)]
    sig := { voidSig with params := [.cint] } }

def unitGVaI : Unit := { unitG with funcs := [gVaI] }

/-- The layout of `g(5)`'s variadic argument. -/
def layG : List C.VaSlot :=
  match C.vaLayout LeanCFrontend.Target.x86_64_linux 0 C.vaGpEnd 0 (C.vaArgsOf 0 [.int .int] [.int 5]) with
  | some (l, _) => l
  | none => []

/-- A memory with no constraints, all of whose blocks are below `N ≤ 1024`,
small, aligned to a divisor of 256 and unplaced, is placed by putting
block `b` at `256 * (b + 1)`. -/
theorem consistent_fin (m : Mem) (N : Nat) (hN : N ≤ 1024) (hc : m.constraints = [])
    (hout : ∀ b, N ≤ b → m.blocks b = none)
    (hin : ∀ b blk, m.blocks b = some blk → blk.size ≤ 256 ∧ blk.align ∣ 256 ∧ blk.addr = none) :
    m.Consistent (fun b => 256 * (b + 1)) := by
  have key : ∀ b blk, m.blocks b = some blk → b < N ∧ blk.size ≤ 256 ∧ blk.align ∣ 256 ∧ blk.addr = none := by
    intro b blk hb
    refine ⟨?_, hin b blk hb⟩
    by_cases h : N ≤ b
    · rw [hout b h] at hb; cases hb
    · exact Nat.lt_of_not_le h
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [hc]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := key b blk hb
    have h0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h₃ (Nat.dvd_mul_right 256 (b + 1)))
    have hpos := (fun x : Nat => show 0 < 256 * (x + 1) by omega) b
    refine ⟨h0, hpos, C.Block.fits_of_le h0 hpos ?_ (by simp [h₄]), by simp [h₄]⟩
    exact (fun (x s : Nat) (_ : x < N) (_ : s ≤ 256) => show 256 * (x + 1) + s ≤ Mem.addrBound from
      Nat.le_trans (by omega : 256 * (x + 1) + s ≤ 2 ^ 20) (by decide)) b _ h₁ h₂
  · obtain ⟨-, h₂, -⟩ := key b blk hb
    obtain ⟨-, h₂', -⟩ := key b' blk' hb'
    have : ∀ x y s s' : Nat, x ≠ y → s ≤ 256 → s' ≤ 256 →
        256 * (x + 1) + s ≤ 256 * (y + 1) ∨ 256 * (y + 1) + s' ≤ 256 * (x + 1) := by intros; omega
    exact this b b' _ _ hne h₂ h₂'

/-- `memGH` with `g`'s variadic frame allocated (blocks 2 and 3) is
placed. -/
theorem vaAlloc_consistent : ∃ pl, Mem.Consistent (vaAlloc memGH 0).1 pl := by
  refine ⟨_, consistent_fin _ 4 (by decide) rfl (fun b hb => ?_) (fun b blk hb => ?_)⟩
  · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
    have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 2 by omega) b hb
    have h₃ : b ≠ 3 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 3 by omega) b hb
    simp [vaAlloc, memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂, h₃]
  · by_cases h₀ : b = 0
    · subst h₀; simp [vaAlloc, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₁ : b = 1
    · subst h₁; simp [vaAlloc, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₂ : b = 2
    · subst h₂; simp [vaAlloc, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₃ : b = 3
    · subst h₃; simp [vaAlloc, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    simp [vaAlloc, memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂, h₃] at hb

/-- **A variadic definition is entered with its frame** (`VaEntry.va`):
`g(5)`, `g` variadic with no named parameter, starts with the register
save area and the overflow area (blocks 2 and 3) as its last live
blocks, and the frame `⟨2, 3, 0, 48, 0⟩` (the offsets past the named
parameters, here none), with the `int` 5 at offset 0 of the register
save area. -/
theorem call_va_enters (E : EnvSpec) :
    ∃ m'', Step R [unitGVa] E []
      (.run [.op (.call none (.direct ⟨"g", false⟩) { voidSig with params := [.cint], vaTys := [.int .int], va := true }
        [⟨.cint, .const 5⟩])] (.ret none) callerG [] memGH) none
      (.run [] (.ret none) { Act.start 0 gVa (fun _ => none) [2, 3] [.int 5] with va := some ⟨2, 3, 0, C.vaGpEnd, 0⟩ }
        [.internal none [] (.ret none) callerG] m'') ∧
      (m''.blocks 2).map (Mem.getBytes · 0 4) = some (([5, 0, 0, 0] : List (BitVec 8)).map .int) := by
  have hlay : C.vaLayout LeanCFrontend.Target.x86_64_linux 0 C.vaGpEnd 0
      (C.vaArgsOf 0 [.int .int] [.int 5]) = some (layG, 0) := rfl
  refine ⟨_, .call (.internal (p := .blk 1 0 .whole) (b := 1) (vs := [.int 5]) (u := 0) (sym := "g") (fn := gVa)
    (eb := blkRet none) (σ := fun _ => none) (bs := []) (m' := memGH) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl rfl
    ⟨by simp [gVa, gFn, voidSig], rfl, rfl, rfl, .cons (fun _ _ hk hch => by
      simp (config := {decide := true}) [C.vaClass, C.vaWords, C.scalarSize, C.chunkOf,
        LeanCFrontend.Target.x86_64_linux] at hk hch
      subst_vars; exact ⟨rfl, rfl⟩) .nil, rfl⟩
    (by simp [Val.Indet]) .nil (.va hlay vaAlloc_consistent) rfl), ?_⟩
  · decide
  · decide

/-- **A call with another number of named parameters is undefined**
(varargs-defs 1a-ii, `SigFits`): `gVa` is `void g(...)`, and a call
through `void g(int, ...)` passing 5 and 6 has one trailing argument for
two trailing parameters (`VaTysFit`), so it has no silent step but a
refusal for want of a placement (`placeRefused`, to an external block): the call
is `callUB`, as in C (C17 6.5.2.2p9 with 6.7.6.3p15). -/
theorem call_va_named_mismatch (log : List Event) (a : Act) (dst : Option ATemp) (f : Callee) (body : List Inst)
    (term : Term) (stk : List Frame) (m : Mem) (s' : State) (hs' : s' ≠ .refused) :
    ¬ CallStep R [unitGVa] log a dst f { voidSig with params := [.cint, .cint], vaTys := [.int .int], va := true }
      [⟨.cint, .const 5⟩, ⟨.cint, .const 6⟩] body term stk m none s' := by
  intro h
  cases h with
  | placeRefused => exact hs' rfl
  | internal _ _ _ _ _ _ hf hs =>
    have hfn : ∀ u sym fn, funcIn [unitGVa] u sym = some fn → fn = gVa := by
      intro u sym fn hfn
      unfold funcIn at hfn
      rcases u with _ | u
      · simp only [List.getElem?_cons_zero, unitGVa, List.find?] at hfn
        split at hfn <;> cases hfn; rfl
      · simp at hfn
    cases hfn _ _ _ hf
    obtain ⟨-, -, -, -, hv, -⟩ := hs
    cases hv with
    | cons _ hv => cases hv

/-- `memGH` with `gVaI`'s parameter (block 2) allocated. -/
def memGI : Mem × BlockId :=
  memGH.alloc slotI.size slotI.align (gVaI.tables.declTy 0 slotI.type) (.object true) .unit false

theorem memGI_consistent : ∃ pl, Mem.Consistent memGI.1 pl := by
  refine ⟨_, consistent_fin _ 3 (by decide) rfl (fun b hb => ?_) (fun b blk hb => ?_)⟩
  · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 3 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 3 ≤ x) => show x ≠ 1 by omega) b hb
    have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 3 ≤ x) => show x ≠ 2 by omega) b hb
    simp [memGI, memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂]
  · by_cases h₀ : b = 0
    · subst h₀; simp [memGI, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₁ : b = 1
    · subst h₁; simp [memGI, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₂ : b = 2
    · subst h₂; simp [memGI, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    simp [memGI, memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂] at hb

/-- **The control: a call through the variadic prototype enters**
(`SigFits`, `BindParams`, `VaEntry.va`): `g(5)` through
`void g(int, ...)` binds 5 to slot 0 and enters `gVaI` with its
variadic frame, so the refusal below is the signature's, not the
fixture's. -/
theorem call_va_named_enters (E : EnvSpec) :
    ∃ a' m'', Step R [unitGVaI] E []
      (.run [.op (.call none (.direct ⟨"g", false⟩) { voidSig with params := [.cint], va := true }
        [⟨.cint, .const 5⟩])] (.ret none) callerG [] memGH) none
      (.run [] (.ret none) a' [.internal none [] (.ret none) callerG] m'') ∧
      a'.fn = gVaI ∧ a'.va.isSome = true := by
  obtain ⟨pl, hpl⟩ := memGI_consistent
  have hb2 : memGI.1.blocks 2 = some _ := rfl
  have hal : Mem.Aligned memGI.1 (.blk 2 0 .whole) 4 := fun pl' hc => by
    have h := (hc.1.1 2 _ hb2).1
    simp only [Mem.locOf]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_zero 4))
  have hbind : BindParams gVaI 0 (fun _ => none) memGH gVaI.params [.int 5] _ _ [2] :=
    .cons (d := slotI) rfl ⟨pl, hpl⟩ (.mk (.blk hb2 rfl rfl (by decide) hal) hb2 rfl) .nil
  refine ⟨_, _, .call (.internal (p := .blk 1 0 .whole) (b := 1) (vs := [.int 5]) (u := 0) (sym := "g") (fn := gVaI)
    (eb := blkRet none) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl rfl
    ⟨by simp [gVaI, gFn, voidSig], rfl, rfl, rfl, .nil, rfl⟩
    (by simp [Val.Indet]) hbind (.va (lay := []) (osz := 0) rfl ?_) rfl), rfl, rfl⟩
  · decide
  · refine ⟨_, consistent_fin _ 5 (by decide) rfl (fun b hb => ?_) (fun b blk hb => ?_)⟩
    · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 5 ≤ x) => show x ≠ 0 by omega) b hb
      have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 5 ≤ x) => show x ≠ 1 by omega) b hb
      have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 5 ≤ x) => show x ≠ 2 by omega) b hb
      have h₃ : b ≠ 3 := (fun x : Nat => fun (_ : 5 ≤ x) => show x ≠ 3 by omega) b hb
      have h₄ : b ≠ 4 := (fun x : Nat => fun (_ : 5 ≤ x) => show x ≠ 4 by omega) b hb
      simp [vaAlloc, memGI, memGH, Mem.alloc, Mem.update, Mem.empty, Mem.commit, h₀, h₁, h₂, h₃, h₄]
    · by_cases h₀ : b = 0
      · subst h₀; simp [vaAlloc, memGI, memGH, Mem.alloc, Mem.update, Mem.empty, Mem.commit] at hb; subst hb; decide
      by_cases h₁ : b = 1
      · subst h₁; simp [vaAlloc, memGI, memGH, Mem.alloc, Mem.update, Mem.empty, Mem.commit] at hb; subst hb; decide
      by_cases h₂ : b = 2
      · subst h₂; simp [vaAlloc, memGI, memGH, Mem.alloc, Mem.update, Mem.empty, Mem.commit] at hb; subst hb; decide
      by_cases h₃ : b = 3
      · subst h₃; simp [vaAlloc, memGI, memGH, Mem.alloc, Mem.update, Mem.empty, Mem.commit] at hb; subst hb; decide
      by_cases h₄ : b = 4
      · subst h₄; simp [vaAlloc, memGI, memGH, Mem.alloc, Mem.update, Mem.empty, Mem.commit] at hb; subst hb; decide
      simp [vaAlloc, memGI, memGH, Mem.alloc, Mem.update, Mem.empty, Mem.commit, h₀, h₁, h₂, h₃, h₄] at hb

/-- `g` as `void g(void *p, int a)`: `p` in temporary 0, a temp entry
parameter (`Func.resParam`), and `a` in slot 0. -/
def gR : Func :=
  { gFn with
    slots := [slotI]
    params := [(0, .cint)]
    resParam := some ⟨.ptr, ⟨0⟩⟩
    sig := { voidSig with params := [.ptr, .cint] } }

def unitGR : Unit := { unitG with funcs := [gR] }

/-- **An internal call into a temp entry parameter and a slot**: the IR
call of `g` with the address of `g`'s function block (block 1, an IR
pointer value) and 5 starts `gR` with that pointer in temporary 0 and 5
in slot 0, whose instance (block 2, holding 5's bytes) is the call's one
allocation: the head argument initialises the temporary, the rest are
bound to the slot parameters. -/
theorem call_resParam_enters (E : EnvSpec) :
    ∃ a' m'', Step R [unitGR] E []
      (.run [.op (.call none (.direct ⟨"g", false⟩) gR.sig [⟨.ptr, .sym ⟨"g", false⟩⟩, ⟨.cint, .const 5⟩])] (.ret none)
        callerG [] memGH) none
      (.run [] (.ret none) a' [.internal none [] (.ret none) callerG] m'') ∧
      a'.fn = gR ∧ a'.temps ⟨.ptr, ⟨0⟩⟩ = .ptr (.blk 1 0 .whole) ∧ a'.slots 0 = some 2 ∧ a'.live = [2] ∧
      m''.next = memGH.next + 1 ∧
      ((m''.blocks 2).map fun b => (List.range 4).map b.contents) = some ((C.bytesOfInt Bits.b32.bytes 5).map .int) := by
  obtain ⟨pl, hpl⟩ := memGI_consistent
  have hb2 : memGI.1.blocks 2 = some _ := rfl
  have hal : Mem.Aligned memGI.1 (.blk 2 0 .whole) 4 := fun pl' hc => by
    have h := (hc.1.1 2 _ hb2).1
    simp only [Mem.locOf]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_zero 4))
  have hbind : BindParams gR 0 (fun _ => none) memGH gR.params [.int 5] _ _ [2] :=
    .cons (d := slotI) rfl ⟨pl, hpl⟩ (.mk (.blk hb2 rfl rfl (by decide) hal) hb2 rfl) .nil
  refine ⟨_, _, .call (.internal (p := .blk 1 0 .whole) (b := 1) (vs := [.ptr (.blk 1 0 .whole), .int 5]) (u := 0) (sym := "g")
    (fn := gR) (eb := blkRet none) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl rfl (by simp [SigFits, gR, gFn])
    (by simp [Val.Indet]) hbind .plain rfl), rfl, ?_, rfl, rfl, rfl, ?_⟩
  · decide
  · simp [Act.start, Temps.start, Temps.setAll, Temps.set, gR]
  · decide

/-- **A call through a type that is not variadic is undefined**
(varargs-defs 1a-ii, `SigFits`, C17 6.5.2.2p9 with 6.7.6.3p15): `gVaI`
is `void g(int, ...)`, and a call through `void g(int)` (`Sig.va`
false, the lowering's mark of a call through a variadic prototype)
passing 5 has no silent step but a refusal for want of a placement
(`placeRefused`): the call is `callUB`. Only that mark
differs from the control `call_va_named_enters`. -/
theorem call_va_not_variadic (log : List Event) (a : Act) (dst : Option ATemp) (f : Callee) (body : List Inst)
    (term : Term) (stk : List Frame) (m : Mem) (s' : State) (hs' : s' ≠ .refused) :
    ¬ CallStep R [unitGVaI] log a dst f { voidSig with params := [.cint] }
      [⟨.cint, .const 5⟩] body term stk m none s' := by
  intro h
  cases h with
  | placeRefused => exact hs' rfl
  | internal _ _ _ _ _ _ hf hs =>
    have hfn : ∀ u sym fn, funcIn [unitGVaI] u sym = some fn → fn = gVaI := by
      intro u sym fn hfn
      unfold funcIn at hfn
      rcases u with _ | u
      · simp only [List.getElem?_cons_zero, unitGVaI, List.find?] at hfn
        split at hfn <;> cases hfn; rfl
      · simp at hfn
    cases hfn _ _ _ hf
    obtain ⟨-, -, -, -, -, hv⟩ := hs
    cases hv

/-- **A direct call of `g` whose signature `gVaI` does not fit is
undefined** (`Step.callUB`): with `g` the unit's function `gVaI`, every
`CallStep` of the call is ruled out, the internal one by `SigFits` and
the external one by `g`'s block, a function of the units. -/
theorem call_gVaI_ub (E : EnvSpec) (sig : Sig) (args : List AExpr)
    (hs : ¬ SigFits gVaI.va gVaI.sig sig) :
    Step R [unitGVaI] E [] (.run [.op (.call none (.direct ⟨"g", false⟩) sig args)] (.ret none) callerG [] memGH)
      none .wrong := by
  refine .callUB ?_
  rintro ⟨l, s, h⟩
  have hc : calleeVal R (callerG.ctx [unitGVaI]) callerG.temps (.direct ⟨"g", false⟩) = some (.ptr (.blk 1 0 .whole)) := by
    decide
  cases h with
  | internal hc' _ hn hb _ _ hf hs' =>
    have hfn : ∀ u sym fn, funcIn [unitGVaI] u sym = some fn → fn = gVaI := by
      intro u sym fn hfn
      unfold funcIn at hfn
      rcases u with _ | u
      · simp only [List.getElem?_cons_zero, unitGVaI, List.find?] at hfn
        split at hfn <;> cases hfn; rfl
      · simp at hfn
    cases hfn _ _ _ hf
    exact hs hs'
  | placeRefused hc' _ hn hb _ hk =>
    rw [hc] at hc'; cases hc'
    have hn1 : memGH.norm (.blk 1 0 .whole) = .blk 1 0 .whole := by decide
    obtain ⟨_, hn⟩ := hn; rw [hn1] at hn; cases hn
    simp [memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb
    cases hk
  | external hc' _ hn hb _ hk =>
    rw [hc] at hc'; cases hc'
    have hn1 : memGH.norm (.blk 1 0 .whole) = .blk 1 0 .whole := by decide
    obtain ⟨_, hn⟩ := hn; rw [hn1] at hn; cases hn
    simp [memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb
    cases hk

/-- **A call with another number of named parameters reaches `callUB`**
(C17 6.5.2.2p9 with 6.7.6.3p15): `g(5, 6)` through `void g(int, int, ...)`
against `gVaI`, `void g(int, ...)`: the call's second named parameter is
the definition's first trailing one, which the call's type does not
record (`VaTysFit`), so the call is undefined. The control
`call_va_named_enters` enters `gVaI` through `void g(int, ...)`. -/
theorem call_va_named_mismatch_ub (E : EnvSpec) :
    Step R [unitGVaI] E []
      (.run [.op (.call none (.direct ⟨"g", false⟩) { voidSig with params := [.cint, .cint], va := true }
        [⟨.cint, .const 5⟩, ⟨.cint, .const 6⟩])] (.ret none) callerG [] memGH) none .wrong :=
  call_gVaI_ub E _ _ fun h => by
    obtain ⟨-, -, -, -, hv, -⟩ := h
    cases hv

/-- **A call through a type that is not variadic reaches `callUB`**
(C17 6.5.2.2p9 with 6.7.6.3p15): `g(5)` through `void g(int)` against
`gVaI`, `void g(int, ...)`; only the mark `Sig.va` differs from the
control `call_va_named_enters`. -/
theorem call_va_not_variadic_ub (E : EnvSpec) :
    Step R [unitGVaI] E []
      (.run [.op (.call none (.direct ⟨"g", false⟩) { voidSig with params := [.cint] } [⟨.cint, .const 5⟩])]
        (.ret none) callerG [] memGH) none .wrong :=
  call_gVaI_ub E _ _ fun h => by
    obtain ⟨-, -, -, -, -, hv⟩ := h
    cases hv

/-- A call to a function of the environment is an `extCall` event. -/
theorem call_external_event :
    Step R [unitG] EnvSpec.any [] (.run [.op (.call none (.direct ⟨"h", false⟩) voidSig [])] (.ret none) callerG [] memGH)
      (some (.extCall "h" [] 0)) (.wait [.pending "h" [] [] none none [] (.ret none) callerG] memGH.pushView) := by
  refine .call (.external (p := .blk 0 0 .whole) (b := 0) (vs := []) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl (by intro ds hds d hd; simp [unitG] at hds; subst hds; simp at hd; subst hd; intro; rfl) .nil rfl memGH_closed
    (.done fun _ ⟨_, b, blk, _, _, ⟨hb, _, hobj, _⟩, _⟩ => absurd hobj (memGH_notObject b blk hb)))
  decide

/-- **An external call agrees with the declarations** (`Lc.ExtSigOK`,
lane E6): `unitG` declares `void h(void)`, so a call of `h` with any other
signature is no step (it is undefined, `callUB`), as in C for a call
through an incompatible type (C17 6.2.7p2, 6.5.2.2p9). Signatures are
compared literally, marks included (`Sig`), so one that differs only in
a mark that means nothing is another signature too: that case is the
IR's own rule, with no C counterpart, as no lowered call has such a
mark. -/
theorem ext_sig_mismatch (log : List Event) (a : Act) (dst : Option ATemp) (f : Callee) (sig : Sig)
    (args : List AExpr) (body : List Inst) (term : Term) (stk : List Frame) (m : Mem)
    (abis : List VerifiedCC.C.AbiVal) (s' : State) (hs : sig ≠ voidSig) :
    ¬ CallStep R [unitG] log a dst f sig args body term stk m (some (.extCall "h" abis 0)) s' := by
  intro h
  cases h with
  | external _ _ _ _ _ _ hx => exact hs (hx _ (List.mem_map_of_mem (List.mem_singleton_self unitG)) _ (List.mem_singleton_self _) rfl).symm

/-- When the environment returns 5 from an external call whose result
goes to `x0`, the caller continues with `x0 = 5`. -/
theorem extRet_sets_dst (m : Mem) :
    ∃ a', Step R [unitG] EnvSpec.any [] (.wait [.pending "h" [] [] (some ⟨.cint, false⟩) (some ⟨_, x0⟩) [] (.ret none) callerG] m)
      (some (.extRet (some (.mk 32 5)) [])) (.run [] (.ret none) a' [] m.popView) ∧ a'.temps ⟨_, x0⟩ = .int 5 :=
  ⟨_, .extRet .nil (.val (.int (s := true) (w := .b32) (v := 5))) (C.RetBreach.nil _), by simp [Act.setDst, Temps.set]; rfl⟩

/-! ### Calls whose result is returned in memory (Quake Q5 PR C2-low-2a) -/

/-- An entry fixture for a call whose result is returned in memory: `g`
with one pointer parameter, the result object's address, in temporary 0
(the temp entry parameter `Func.resParam`), and no slots. Its signature
has no return value, and its body is `gFn`'s bare return. -/
def gML : Func := { gFn with sig := { voidSig with params := [.ptr] }, resParam := some ⟨.ptr, ⟨0⟩⟩ }

def unitGML : Unit := { unitG with funcs := [gML] }

/-- `memGH` with the result object allocated (block 2). -/
def memGML : Mem := (memGH.alloc 24 8 .untyped (.object true) .unit false).1

theorem memGML_consistent : ∃ pl, Mem.Consistent memGML pl := by
  refine ⟨_, consistent_fin _ 3 (by decide) rfl (fun b hb => ?_) (fun b blk hb => ?_)⟩
  · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 3 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 3 ≤ x) => show x ≠ 1 by omega) b hb
    have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 3 ≤ x) => show x ≠ 2 by omega) b hb
    simp [memGML, memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂]
  · by_cases h₀ : b = 0
    · subst h₀; simp [memGML, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₁ : b = 1
    · subst h₁; simp [memGML, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    by_cases h₂ : b = 2
    · subst h₂; simp [memGML, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    simp [memGML, memGH, Mem.alloc, Mem.update, Mem.empty, h₀, h₁, h₂] at hb

/-- **`callMem` allocates the result object and enters the callee**, as
`Lc.SemTests.lc_callMem_enters`: block 2, the call's one allocation, of
the result's size and alignment, is the value of `g`'s temp entry
parameter; the caller's frame holds its address in the destination 7
and lists it as the full expression's result object (`Act.withRes`). -/
theorem callMem_enters (E : EnvSpec) :
    Step R [unitGML] E [] (.run [.callMem ⟨7⟩ (.direct ⟨"g", false⟩) gML.sig 24 8 [], .endFull] (.ret none) callerG []
        memGH) none
      (.run [] (.ret none) (Act.start 0 gML (fun _ => none) [] [.ptr (.blk 2 0 .whole)])
        [.internal none [.endFull] (.ret none) (callerG.withRes ⟨7⟩ 2)] memGML) ∧
    (callerG.withRes ⟨7⟩ 2).temps ⟨.ptr, ⟨7⟩⟩ = .ptr (.blk 2 0 .whole) ∧ (callerG.withRes ⟨7⟩ 2).tmps = [2] ∧
    ((memGML.blocks 2).map fun b => (b.size, b.align, b.alive)) = some (24, 8, true) := by
  refine ⟨.callMem (.internal (p := .blk 1 0 .whole) (b := 1) (vs := []) (u := 0) (sym := "g") (fn := gML)
    (eb := blkRet none) (σ := fun _ => none) (bs := []) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl rfl rfl rfl (by simp) rfl
    memGML_consistent .nil rfl), ?_, rfl, rfl⟩
  · decide
  · simp [Act.withRes, Temps.set]

/-- **`endFull` frees the full expression's result objects** and clears
the list, as `Lc.SemTests.lc_endFull_frees`. -/
theorem endFull_frees (E : EnvSpec) :
    Step R [unitGML] E [] (.run [.endFull] (.ret none) (callerG.withRes ⟨7⟩ 2) [] memGML) none
      (.run [] (.ret none) { callerG.withRes ⟨7⟩ 2 with tmps := [] } [] (memGML.freeAll [2])) ∧
    memGML.aliveB 2 = true ∧ (memGML.freeAll [2]).aliveB 2 = false :=
  ⟨.endFull, rfl, rfl⟩

/-- **A return frees the result objects no `endFull` freed**, after the
live instances (`Act.retAll`), as `Lc.SemTests.lc_ret_frees_tmps`: a
return of an activation with block 2 pending frees block 2. -/
theorem ret_frees_tmps (E : EnvSpec) :
    ∃ m', Step R [unitGML] E [] (.run [] (.ret none) (callerG.withRes ⟨7⟩ 2) [.internal none [] (.ret none) callerG]
      memGML) none (.run [] (.ret none) callerG [] m') ∧ m'.aliveB 2 = false :=
  ⟨_, .retInternal rfl (by simp [callerG, Act.withRes, Val.Indet, gFn, voidSig]), rfl⟩

/-- A `callMem` of an undeclared symbol is undefined (`Step.callMemUB`),
as `Lc.SemTests.lc_callMem_undeclared_ub`. -/
theorem callMem_undeclared_ub (E : EnvSpec) :
    Step R [unitGML] E [] (.run [.callMem ⟨7⟩ (.direct ⟨"nope", false⟩) gML.sig 24 8 []] (.ret none) callerG []
      memGH) none .wrong :=
  .callMemUB fun ⟨_, _, h⟩ => by
    cases h with
    | internal hv => cases hv
    | external hv => cases hv
    | placeRefused hv => cases hv
    | placeMemRefused hv => cases hv

/-! ### Symbols -/

def unitS (n : String) (internal : Bool) : Unit :=
  { target := "x86_64-linux", syms := [⟨n, internal⟩], globals := [{ name := ⟨n, internal⟩, size := 4, align := 4, readOnly := false, init := none }],
    decls := [], funcs := [] }

/-- An external-linkage symbol is one block across the units; an
internal-linkage one is each unit's own (C11 6.2.2). -/
theorem syms_shared_and_static :
    resolve [unitS "n" false, unitS "n" false] 0 ⟨"n", false⟩ = resolve [unitS "n" false, unitS "n" false] 1 ⟨"n", false⟩ ∧
    resolve [unitS "s" true, unitS "s" true] 0 ⟨"s", true⟩ = some 0 ∧
    resolve [unitS "s" true, unitS "s" true] 1 ⟨"s", true⟩ = some 1 := by decide

/-! ### The environment's silent step -/

/-- An environment whose contracts allow no silent divergence. -/
def noIdle : EnvSpec := { contract := fun _ => { diverge := fun _ _ _ _ => False } }

/-- During an external call, the environment computes silently whatever
the call's contract says (as the C semantics' `envIdle`). -/
theorem idle_needs_contract (m : Mem) :
    Step R [] noIdle [] (.wait [.pending "f" [] [] none none [] (.ret none) caller] m) none
      (.wait [.pending "f" [] [] none none [] (.ret none) caller] m) ∧
    Step R [] EnvSpec.any [] (.wait [.pending "f" [] [] none none [] (.ret none) caller] m) none
      (.wait [.pending "f" [] [] none none [] (.ret none) caller] m) :=
  ⟨.envIdle, .envIdle⟩

/-- Silent divergence the call's contract forbids is no finite contract
violation: no silent step reaches `envWrong` (PR 21's second review). -/
theorem idle_forbidden_envBad (m : Mem) :
    ¬ Step R [] noIdle [] (.wait [.pending "f" [] [] none none [] (.ret none) caller] m) none .envWrong :=
  fun h => by cases h


/-! ### `trap` (milestone 4, `__builtin_trap()`) -/

/-- The terminator `trap` steps to `trapped`, the LTS's trap, which is not
final. -/
theorem cfg_trap {R : InstrSem} {gs : List Unit} {E : EnvSpec} {lg : List Event} {a : Act} {stk : List Frame}
    {m : Mem} :
    (ltsWith R gs E).step (.run [] .trap a stk m, lg) none (.trapped, lg) ∧ (ltsWith R gs E).trap (.trapped, lg) ∧
      ¬ (ltsWith R gs E).final (.trapped, lg) :=
  ⟨⟨.trap, by simp⟩, trivial, fun h => h⟩

/-! ### Floating values at the ABI boundary -/

/-- A signalling NaN with a payload: not the canonical NaN. -/
def sNaN : BitVec 64 := 0x7FF4000000000001

/-- A `double` crosses a call or a return as an SSE value of its exact
bits, a noncanonical NaN's payload kept (`ToAbi.f64`, `OfAbi.f64`); one
returned missing is any SSE bits (`ToAbiRet.missingFlt`). -/
theorem flt_abi_bits (m : Mem) :
    ToAbi m (.flt .f64) (.f64 sNaN) m (.sse 64 sNaN) ∧ OfAbi m ⟨.flt .f64, false⟩ (.sse 64 sNaN) m (.f64 sNaN) ∧
      ToAbiRet m (some (.flt .f64)) .void m (some (.sse 64 sNaN)) :=
  ⟨.f64, .f64, .missingFlt⟩

/-- An inbound `double` must be of class SSE and of its width: an INTEGER
value of the same width, or a `float`-width SSE value, is no `double`. -/
theorem flt_ofAbi_class_width (m m' : Mem) (v : Val) (b : BitVec 32) :
    ¬ OfAbi m ⟨.flt .f64, false⟩ (.mk 64 sNaN) m' v ∧ ¬ OfAbi m ⟨.flt .f64, false⟩ (.sse 32 b) m' v :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-! ### Pointers to functions -/

/-- A pointer to a function read from the ABI (marked: `Sig.fnParams`,
`Sig.fnRet`) is the function exposed at the address if there is one,
else the bare address (`Mem.IntToFunPtr`, as `C.OfAbi.funPtr` reads
it), and the read leaves
the memory unchanged; an unmarked pointer is read as by an
integer-to-pointer conversion (`OfAbi.ptr`, `Mem.IntToPtr`). -/
theorem fnPtr_ofAbi (m : Mem) (a : BitVec 64) (p : C.Ptr) (h : m.IntToFunPtr a p) :
    OfAbi m ⟨.ptr, true⟩ (.mk 64 a) m (.ptr p) ∧
      (∀ m' v, OfAbi m ⟨.ptr, true⟩ (.mk 64 a) m' v → m' = m ∧ ∃ q, v = .ptr q ∧ m.IntToFunPtr a q) ∧
      (∀ m' v, OfAbi m ⟨.ptr, false⟩ (.mk 64 a) m' v → ∃ q, v = .ptr q ∧ m.IntToPtr a q) :=
  ⟨.fnPtr h, fun _ _ h => by cases h with | fnPtr h => exact ⟨rfl, _, rfl, h⟩,
    fun _ _ h => by cases h with | ptr h => exact ⟨_, rfl, h⟩⟩

/-- A marked pointer takes only a 64-bit INTEGER value, as
`C.OfAbi.funPtr`: not a 32-bit one, an SSE one, an aggregate's bytes or
an argument never read (`unread`, though of the right shape). -/
theorem fnPtr_ofAbi_shape (m m' : Mem) (v : Val) (a : BitVec 32) (b : BitVec 64) (bs : List (BitVec 8)) :
    ¬ OfAbi m ⟨.ptr, true⟩ (.mk 32 a) m' v ∧ ¬ OfAbi m ⟨.ptr, true⟩ (.sse 64 b) m' v ∧
      ¬ OfAbi m ⟨.ptr, true⟩ (.agg bs) m' v ∧ ¬ OfAbi m ⟨.ptr, true⟩ (.unread false 64) m' v :=
  ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩

/-! ### Volatile accesses -/

/-- `t0 := *t1`, a volatile byte load. -/
def vl : Instr := .vload (t := .int .b8 false) ⟨0⟩ (.temp ⟨1⟩) 1 .plain

/-- Rules giving every instruction a silent no-op step (`exec`), and
none an event (`vexec`). -/
def RAll : InstrSem :=
  ⟨ev, fun _ ρ m _ ρ' m' => ρ' = ρ ∧ m' = m, fun _ _ _ _ _ _ _ => False, fun _ _ _ _ _ _ _ => False⟩

/-- A volatile access never steps by `op`, whatever the rules' `exec`:
with no `vexec` step it goes wrong (`volUB`), and only that. -/
theorem vol_not_op (E : EnvSpec) (m : Mem) :
    Step RAll [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    ∀ l s', Step RAll [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) l s' → s' = .wrong := by
  refine ⟨.volUB rfl fun ⟨_, _, _, _, h⟩ => h, fun l s' h => ?_⟩
  cases h with
  | op _ hv _ => cases hv
  | opUB => rfl
  | vaArgPlacedUB hva => cases hva
  | vol _ _ hx => exact hx.elim
  | atomVol _ _ hx => exact hx.elim
  | volUB => rfl

/-- Rules giving a volatile access the event `e`. -/
def RVol (e : Event) : InstrSem :=
  ⟨ev, ex, fun _ ρ m _ e' ρ' m' => e' = e ∧ ρ' = ρ ∧ m' = m, fun _ _ _ _ _ _ _ => False⟩

/-- A byte read at 0x10 of 7. -/
def rd : Event := .vol false 0x10 (.mk 8 7)

/-- A volatile access in a callback, one internal frame above a pending
external call to `f` (itself in a callback of a pending call to `g`),
records its event after `f`'s history (as `C.Step.vol`), past the
internal frame, and in no other frame's. -/
theorem vol_records (E : EnvSpec) (m : Mem) (e₀ e₁ : Event) (a₁ a₂ : Act) :
    Step (RVol rd) [] E [] (.run [.op vl] (.ret none) a₁
        [.internal none [] (.ret none) a₂, .pending "f" [] [e₀] none none [] (.ret none) a₂,
          .pending "g" [] [e₁] none none [] (.ret none) a₂] m) (some rd)
      (.run [] (.ret none) { a₁ with temps := a₁.temps }
        [.internal none [] (.ret none) a₂, .pending "f" [] [e₀, rd] none none [] (.ret none) a₂,
          .pending "g" [] [e₁] none none [] (.ret none) a₂] m) :=
  .vol rfl rfl ⟨rfl, rfl, rfl⟩

/-- Rules giving a volatile access a write event: a load cannot make it
(`VolEv`), so it has no step but `volUB`; nor can rules give it an
event other than an access's (`.exit`). -/
theorem vol_wrong_dir (E : EnvSpec) (m : Mem) (l : Event) (s' : State) :
    ¬ Step (RVol (.vol true 0x10 (.mk 8 7))) [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) (some l) s' ∧
    ¬ Step (RVol (.exit 0 [])) [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) (some l) s' := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h <;>
    first | (rename_i hx; exact hx.elim) | (rename_i he hx; obtain ⟨rfl, -, -⟩ := hx; exact he)

/-- `*t1 = 7`, a volatile byte store. -/
def vs : Instr := .vstore (t := .int .b8 false) (.temp ⟨1⟩) (.const 7) 1

/-- ... but goes wrong (`volUB`), as does a store given a read, or a
write of the wrong width: rules' events outside `VolEv` are no step. -/
theorem vol_bad_rules_wrong (E : EnvSpec) (m : Mem) :
    Step (RVol (.vol true 0x10 (.mk 8 7))) [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    Step (RVol (.exit 0 [])) [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    Step (RVol rd) [] E [] (.run [.op vs] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    Step (RVol (.vol true 0x10 (.mk 64 7))) [] E [] (.run [.op vs] (.ret none) (act twoWay Temps.init) [] m) none .wrong := by
  refine ⟨.volUB rfl ?_, .volUB rfl ?_, .volUB rfl ?_, .volUB rfl ?_⟩ <;>
    rintro ⟨_, _, _, he, rfl, -, -⟩ <;> first | exact he | exact absurd (show 64 = 8 from he) (by decide)

/-- A binary32 volatile load, `t0 := *t1`. -/
def vlf : Instr := .vload (t := .flt .f32) ⟨0⟩ (.temp ⟨1⟩) 4 .plain

/-- A binary32 volatile store, `*t1 = t2`. -/
def vsf : Instr := .vstore (t := .flt .f32) (.temp ⟨1⟩) (.temp ⟨2⟩) 4

/-- The load's width is checked too, and so is each access's payload
kind (`.mk`, never `.sse`, even for a floating access of the right
width): all are no step, so `volUB`. -/
theorem vol_bad_payload_wrong (E : EnvSpec) (m : Mem) :
    Step (RVol (.vol false 0x10 (.mk 64 7))) [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    Step (RVol (.vol false 0x10 (.sse 32 7))) [] E [] (.run [.op vlf] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    Step (RVol (.vol true 0x10 (.sse 32 7))) [] E [] (.run [.op vsf] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    Step (RVol (.vol false 0x10 (.agg [7]))) [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) none .wrong ∧
    Step (RVol (.vol true 0x10 (.agg [7]))) [] E [] (.run [.op vs] (.ret none) (act twoWay Temps.init) [] m) none .wrong := by
  refine ⟨.volUB rfl ?_, .volUB rfl ?_, .volUB rfl ?_, .volUB rfl ?_, .volUB rfl ?_⟩ <;>
    rintro ⟨_, _, _, he, rfl, -, -⟩ <;> first | exact he | exact absurd (show 64 = 8 from he) (by decide)

/-- ... while the binary32 accesses' own events, `.mk 32`, step. -/
theorem vol_f32_ok (E : EnvSpec) (m : Mem) :
    Step (RVol (.vol false 0x10 (.mk 32 7))) [] E [] (.run [.op vlf] (.ret none) (act twoWay Temps.init) [] m)
      (some (.vol false 0x10 (.mk 32 7))) (.run [] (.ret none) (act twoWay Temps.init) [] m) ∧
    Step (RVol (.vol true 0x10 (.mk 32 7))) [] E [] (.run [.op vsf] (.ret none) (act twoWay Temps.init) [] m)
      (some (.vol true 0x10 (.mk 32 7))) (.run [] (.ret none) (act twoWay Temps.init) [] m) :=
  ⟨.vol rfl rfl ⟨rfl, rfl, rfl⟩, .vol rfl rfl ⟨rfl, rfl, rfl⟩⟩

/-- With rules giving the load its event, it has no silent step to
`.wrong`: not `opUB` (it is volatile), not `volUB` (it has a step). -/
theorem vol_defined_not_wrong (E : EnvSpec) (m : Mem) :
    ¬ Step (RVol rd) [] E [] (.run [.op vl] (.ret none) (act twoWay Temps.init) [] m) none .wrong := by
  intro h
  cases h with
  | opUB _ hv _ _ => cases hv
  | vaArgPlacedUB hva => cases hva
  | volUB _ hno => exact hno ⟨rd, _, _, rfl, rfl, rfl, rfl⟩

/-! ### Dynamic slots and `alloca` (milestone 9) -/

/-- A size: a constant of type `size_t`. -/
def sz (v : Nat) : Expr .size := .const (BitVec.ofNat 64 v)

/-- `const int[•]`, the template of a `const` array with one variable
length. -/
def cintN : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .int) { const := true } none) (.variable "n")) {} none

/-- `const int[k]`, its instance for `[k]`. -/
def cintK (k : Nat) : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.int .int) { const := true } none) (.fixed k)) {} none

/-- The declared type of an instance of the byte template
(`DynDecl.bytes`) of `n` bytes, in the test functions' tables and unit:
`unsigned char[n]`. -/
def dT (n : Nat) : C.DeclTy := ({} : ObjTables).declTy 0 (DynDecl.bytesOf n)

/-- `unsigned char[•][•]`, a template of two holes, and its instance
`unsigned char[x][y]`. -/
def uc2N : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.array (.mk (.int .uchar) {} none) (.variable "m")) {} none) (.variable "n")) {} none
def uc2 (x y : Nat) : LeanCFrontend.Ast.QualType :=
  .mk (.array (.mk (.array (.mk (.int .uchar) {} none) (.fixed y)) {} none) (.fixed x)) {} none

/-- A function with the slots of `fn` and the dynamic slots 3 and 4, of
the byte template (`DynDecl.bytes`, `unsigned char[•]`), 6, of the
template `const int[•]` (`cintN`, as `dynAlloc_typed` asserts), and 10,
of `unsigned char[•][•]` (`uc2N`). -/
def dynFn : Func :=
  { fn intSig [(0, blkRet none)] with dyns := [{ id := 3 }, { id := 4 }, { id := 6, type := cintN }, { id := 10, type := uc2N }] }

/-- A one-block memory made by `allocDyn` from the empty memory, placed at 16. -/
theorem allocDyn_consistent (n : Int) (k : C.BlockKind) (hn : C.vlaBytes n + 16 ≤ Mem.addrBound) {ty : C.DeclTy} :
    Mem.Consistent (allocDyn Mem.empty n k ty).1 (fun _ => 16) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [allocDyn, Mem.alloc, Mem.update, Mem.empty] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [allocDyn, Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      refine ⟨by simp [DynDecl.align], by decide, ⟨by simp [DynDecl.align], ?_, fun a ha => by cases ha⟩,
        fun a ha => by cases ha⟩
      simp only [DynDecl.align] at hn ⊢; omega
    · simp [allocDyn, Mem.alloc, Mem.update, Mem.empty, h] at hb
  · by_cases h : b = 0
    · by_cases h' : b' = 0
      · exact absurd (h.trans h'.symm) hne
      · simp [allocDyn, Mem.alloc, Mem.update, Mem.empty, h'] at hb'
    · simp [allocDyn, Mem.alloc, Mem.update, Mem.empty, h] at hb

/-- `dynAlloc 3 4` makes a new instance of the dynamic slot 3: a block of
4 bytes at alignment 16 (`allocDyn`, as C's `vlaAllocV`), slot 3's
instance, first among the live instances (before a stand-in block 7). -/
theorem dynAlloc_front (E : EnvSpec) :
    ∃ a', Step R [] E [] (.run [.dynAlloc 3 (sz 4) [sz 4]] (.ret none) (act dynFn Temps.init (live := [7])) [] Mem.empty) none
      (.run [] (.ret none) a' [] (allocDyn Mem.empty 4 (.object true) (dT 4)).1) ∧ a'.live = [0, 7] ∧ a'.slots 3 = some 0 ∧
      ((allocDyn Mem.empty 4 (.object true) (dT 4)).1.blocks 0).map (fun b => (b.size, b.align, b.alive)) = some (4, 16, true) :=
  ⟨_, .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl ⟨_, allocDyn_consistent 4 _ (by decide)⟩, rfl, rfl, rfl⟩

/-- A request of no bytes allocates one (`C.vlaBytes`: the block of a
zero-length array is still an object of its own). -/
theorem dynAlloc_zero_bytes (E : EnvSpec) :
    Step R [] E [] (.run [.dynAlloc 3 (sz 0) [sz 0]] (.ret none) (act dynFn Temps.init) [] Mem.empty) none
      (.run [] (.ret none) { act dynFn Temps.init with slots := setSlot (fun _ => none) 3 0, live := [0] } []
        (allocDyn Mem.empty 0 (.object true) (dT 0)).1) ∧
      ((allocDyn Mem.empty 0 (.object true) (dT 0)).1.blocks 0).map (·.size) = some 1 :=
  ⟨.dynAlloc (sz := 0) (d := { id := 3 }) rfl rfl rfl rfl ⟨_, allocDyn_consistent 0 _ (by decide)⟩, rfl⟩

/-- A dynamic allocation whose size is indeterminate is undefined (as C's
`vlaAllocUB`). -/
theorem dynAlloc_indet_ub (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [.dynAlloc 3 (.temp ⟨0⟩) [.temp ⟨0⟩]] (.ret none) (act dynFn Temps.init) [] m) none .wrong :=
  .dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, h, _⟩ => by cases h

/-- A block no placement can hold (`2 ^ 64 - 1` bytes) is undefined. -/
theorem dynAlloc_unplaceable_ub (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [.dynAlloc 3 (sz (2 ^ 64 - 1)) [sz (2 ^ 64 - 1)]] (.ret none) (act dynFn Temps.init) [] m) none .wrong := by
  refine .dynAllocUB (d := { id := 3 }) rfl ?_
  rintro ⟨n, _, _, hn, -, -, pl, hpl, -⟩
  cases hn
  have := (hpl m.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
  simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega

/-- A dynamic allocation of an undeclared dynamic slot has no step (as C's,
whose array has no declaration). -/
theorem dynAlloc_undeclared_stuck (E : EnvSpec) (m : Mem) (l : Option Event) (s' : State) :
    ¬ Step R [] E [] (.run [.dynAlloc 5 (sz 4) [sz 4]] (.ret none) (act dynFn Temps.init) [] m) l s' := by
  intro h
  cases h with
  | dynAlloc _ hd _ _ _ => cases hd
  | dynAllocUB hd _ => cases hd

/-- `free` ends a dynamic slot's instance as a static one's. -/
theorem free_dynamic (E : EnvSpec) :
    ∃ a' m', Step R [] E [] (.run [.free [3]] (.ret none) (act dynFn Temps.init (fun s => if s = 3 then some 0 else none) [0])
      [] (allocDyn Mem.empty 4 (.object true)).1) none (.run [] (.ret none) a' [] m') ∧ a'.live = [] ∧ m'.aliveB 0 = false :=
  ⟨_, _, .free, rfl, rfl⟩

/-- The pointer temporary of `alloca`. -/
def xp : Temp .ptr := ⟨5⟩

/-- Two `alloca`s, of 4 bytes each, from the empty memory. -/
def mA1 : Mem := (allocDyn Mem.empty 4 (.object true)).1
def mA2 : Mem := (allocDyn mA1 4 (.object true)).1

theorem mA2_consistent : Mem.Consistent mA2 (fun b => 16 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [mA2, mA1, allocDyn, Mem.alloc, Mem.update, Mem.empty] at hc⟩
  · by_cases h1 : b = 1
    · subst h1; simp only [mA2, mA1, allocDyn, Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
      subst hb; exact ⟨rfl, by decide, by decide, fun a ha => by cases ha⟩
    · by_cases h0 : b = 0
      · subst h0; simp [mA2, mA1, allocDyn, Mem.alloc, Mem.update, Mem.empty] at hb
        subst hb; exact ⟨rfl, by decide, by decide, fun a ha => by cases ha⟩
      · simp [mA2, mA1, allocDyn, Mem.alloc, Mem.update, Mem.empty, h0, h1] at hb
  · have hs : ∀ b blk, mA2.blocks b = some blk → (b = 0 ∨ b = 1) ∧ blk.size = 4 := by
      intro b blk hb
      by_cases h1 : b = 1
      · subst h1; simp [mA2, mA1, allocDyn, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb
        exact ⟨.inr rfl, rfl⟩
      · by_cases h0 : b = 0
        · subst h0; simp [mA2, mA1, allocDyn, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb
          exact ⟨.inl rfl, rfl⟩
        · simp [mA2, mA1, allocDyn, Mem.alloc, Mem.update, Mem.empty, h0, h1] at hb
    obtain ⟨hb0, hsz⟩ := hs b blk hb
    obtain ⟨hb0', hsz'⟩ := hs b' blk' hb'
    rw [hsz, hsz']
    rcases hb0 with rfl | rfl <;> rcases hb0' with rfl | rfl <;> first | exact absurd rfl hne | decide

theorem mA1_consistent : Mem.Consistent mA1 (fun _ => 16) := allocDyn_consistent 4 _ (by decide)

/-- `x := alloca(4)` twice: each block goes at the end of the live list
(after the stand-in block 7 and the first `alloca`'s), so a return,
which frees the live list in order, frees them after every other
instance and in allocation order (as C's `Cont.addBase`). -/
theorem alloca_appended (E : EnvSpec) :
    ∃ a₁ a₂, Step R [] E [] (.run [.alloca xp (sz 4), .alloca xp (sz 4)] (.ret none) (act dynFn Temps.init (live := [7])) [] Mem.empty)
        none (.run [.alloca xp (sz 4)] (.ret none) a₁ [] mA1) ∧
      Step R [] E [] (.run [.alloca xp (sz 4)] (.ret none) a₁ [] mA1) none (.run [] (.ret none) a₂ [] mA2) ∧
      a₁.temps ⟨_, xp⟩ = .ptr (.blk 0 0 .whole) ∧ a₂.temps ⟨_, xp⟩ = .ptr (.blk 1 0 .whole) ∧ a₂.live = [7, 0, 1] ∧
      a₂.retFrees [] = [7, 0, 1] :=
  ⟨_, _, .alloca (sz := 4) rfl ⟨_, mA1_consistent⟩, .alloca (sz := 4) rfl ⟨_, mA2_consistent⟩,
    by simp [Temps.set, allocDyn, Mem.alloc, Mem.empty], by simp [Temps.set, allocDyn, Mem.alloc, mA1, Mem.empty], rfl, rfl⟩

/-- An `alloca` of an indeterminate size is undefined (as C's `allocaUB`). -/
theorem alloca_indet_ub (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [.alloca xp (.temp ⟨0⟩)] (.ret none) (act dynFn Temps.init) [] m) none .wrong :=
  .allocaUB fun ⟨_, h, _⟩ => by cases h

/-- `int a[n]; { int x = 1; return x; }`: `a`, the dynamic slot 3, was
allocated first (block 0), `x`, slot 0, after it (block 1), so `x`'s
instance is first in the live list; the return leaves `a`'s scope, so
its `first` is `[3]` (docs/design/VLA.md section 4.2), and it frees `a`
then `x`, as the C semantics does (`a` dies at clock 2, `x` at 3). -/
def memAX : Mem := ((allocDyn Mem.empty 4 (.object true)).1.alloc 4 4 (({} : ObjTables).declTy 0 intQ) (.object true) .unit false).1

def actAX : Act := act dynFn Temps.init (fun s => if s = 3 then some 0 else if s = 0 then some 1 else none) [1, 0]

theorem ret_first_frees_first (E : EnvSpec) :
    ∃ m', Step R [] E [] (.run [] (.ret (some ⟨_, .const (s := true) (w := .b32) 1⟩) [3]) actAX
        [.internal none [] (.ret none) caller] memAX) none (.run [] (.ret none) caller [] m') ∧
      actAX.retFrees [3] = [0, 1] ∧ (m'.blocks 0).bind (·.died) = some 2 ∧ (m'.blocks 1).bind (·.died) = some 3 :=
  ⟨_, .retInternal rfl (by simp [Val.Indet]), by decide,
    by simp [actAX, act, Act.retAll, Act.retFrees, Act.instances, eraseEach, memAX, allocDyn, Mem.freeAll, Mem.free, Mem.alloc,
      Mem.update, Mem.empty],
    by simp [actAX, act, Act.retAll, Act.retFrees, Act.instances, eraseEach, memAX, allocDyn, Mem.freeAll, Mem.free, Mem.alloc,
      Mem.update, Mem.empty]⟩

/-! #### Milestone 9: more allocation, cleanup and return cases -/

/-- Memories whose blocks each fit 16 bytes, unrevealed and with no
constraint: placed 16 apart (block `b` at `16 * (b + 1)`), they are
consistent (`consistent_spread`). -/
def Spread (m : Mem) : Prop :=
  m.constraints = [] ∧ ∀ b blk, m.blocks b = some blk →
    blk.size ≤ 16 ∧ 0 < blk.align ∧ 16 % blk.align = 0 ∧ blk.addr = none

theorem spread_empty : Spread Mem.empty := ⟨rfl, fun _ _ h => by simp [Mem.empty] at h⟩

theorem Spread.alloc {m : Mem} (h : Spread m) {n al : Nat} (hn : n ≤ 16) (ha : 0 < al) (hal : 16 % al = 0)
    (ty : C.DeclTy) (k : C.BlockKind) (o : C.Owner) (rl : Bool) :
    Spread (m.alloc n al ty k o rl).1 := by
  refine ⟨h.1, fun b blk hb => ?_⟩
  simp only [Mem.alloc, Mem.update] at hb
  split at hb
  · cases hb; exact ⟨hn, ha, hal, rfl⟩
  · exact h.2 b blk hb

theorem Spread.allocDyn {m : Mem} (h : Spread m) {n : Int} (hn : C.vlaBytes n ≤ 16) (k : C.BlockKind) {ty : C.DeclTy} :
    Spread (allocDyn m n k ty).1 := h.alloc hn (by decide) (by decide) _ _ _ _

theorem consistent_spread {m : Mem} (h : Spread m) : Mem.Consistent m (fun b => 16 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by rw [h.1] at hc; cases hc⟩
  · obtain ⟨hs, ha, hal, hn⟩ := h.2 b blk hb
    have hle : blk.align ≤ 16 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero hal)
    refine ⟨?_, Nat.mul_pos (by decide) (Nat.succ_pos _), ⟨ha, Nat.le_trans (by omega : blk.align + blk.size ≤ 32) (by decide),
      fun a ha' => by rw [hn] at ha'; cases ha'⟩,
      fun a ha' => by rw [hn] at ha'; cases ha'⟩
    show 16 * (b + 1) % blk.align = 0
    rw [Nat.mul_mod, hal, Nat.zero_mul, Nat.zero_mod]
  · have := (h.2 b blk hb).1; have := (h.2 b' blk' hb').1
    dsimp only
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · left; omega
    · right; omega

/-- A size whose evaluation fails (`1 / 0`, C17 6.5.5p5: the test rules
evaluate no division). -/
def szFail : Expr .size := .bin .div (sz 1) (sz 0)

/-- A declared dynamic allocation whose size does not evaluate is
undefined; an undeclared one has no step, even then (the declaration is
checked first, as C's array has none to allocate). -/
theorem dynAlloc_fail_size (E : EnvSpec) (m : Mem) (l : Option Event) (s' : State) :
    Step R [] E [] (.run [.dynAlloc 3 szFail [szFail]] (.ret none) (act dynFn Temps.init) [] m) none .wrong ∧
      ¬ Step R [] E [] (.run [.dynAlloc 5 szFail [szFail]] (.ret none) (act dynFn Temps.init) [] m) l s' := by
  refine ⟨.dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, h, _⟩ => ?_, fun h => ?_⟩
  · cases h
  · cases h with
    | dynAlloc _ hd _ _ _ => cases hd
    | dynAllocUB hd _ => cases hd

/-- A valid size with a dimension that is indeterminate (`.undef`) or
does not evaluate (`1 / 0`): a declared dynamic allocation is undefined
(`evalDims` fails); an undeclared one has no step, even then. -/
theorem dynAlloc_bad_dim (E : EnvSpec) (m : Mem) (l : Option Event) (s' : State) :
    Step R [] E [] (.run [.dynAlloc 3 (sz 4) [.temp ⟨0⟩]] (.ret none) (act dynFn Temps.init) [] m) none .wrong ∧
      Step R [] E [] (.run [.dynAlloc 3 (sz 4) [szFail]] (.ret none) (act dynFn Temps.init) [] m) none .wrong ∧
      ¬ Step R [] E [] (.run [.dynAlloc 5 (sz 4) [.temp ⟨0⟩]] (.ret none) (act dynFn Temps.init) [] m) l s' ∧
      ¬ Step R [] E [] (.run [.dynAlloc 5 (sz 4) [szFail]] (.ret none) (act dynFn Temps.init) [] m) l s' := by
  refine ⟨.dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, _, h, _⟩ => ?_,
    .dynAllocUB (d := { id := 3 }) rfl fun ⟨_, _, _, _, h, _⟩ => ?_, fun h => ?_, fun h => ?_⟩
  · cases h
  · cases h
  all_goals cases h with
    | dynAlloc _ hd _ _ _ => cases hd
    | dynAllocUB hd _ => cases hd

/-- A failing dimension after one that evaluates: slot 10
(`unsigned char[•][•]`) of 6 bytes with the dimensions `[2, 1 / 0]` is
undefined (C17 6.5.5p5); the undeclared slot 5 has no step, even then. -/
theorem dynAlloc_bad_second_dim (E : EnvSpec) (m : Mem) (l : Option Event) (s' : State) :
    Step R [] E [] (.run [.dynAlloc 10 (sz 6) [sz 2, szFail]] (.ret none) (act dynFn Temps.init) [] m) none .wrong ∧
      ¬ Step R [] E [] (.run [.dynAlloc 5 (sz 6) [sz 2, szFail]] (.ret none) (act dynFn Temps.init) [] m) l s' := by
  refine ⟨.dynAllocUB (d := { id := 10, type := uc2N }) rfl fun ⟨_, _, _, _, h, _⟩ => ?_, fun h => ?_⟩
  · cases h
  · cases h with
    | dynAlloc _ hd _ _ _ => cases hd
    | dynAllocUB hd _ => cases hd

/-- An `alloca` no placement can hold (`2 ^ 64 - 1` bytes) is undefined. -/
theorem alloca_unplaceable_ub (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [.alloca xp (sz (2 ^ 64 - 1))] (.ret none) (act dynFn Temps.init) [] m) none .wrong := by
  refine .allocaUB ?_
  rintro ⟨n, hn, pl, hpl, -⟩
  cases hn
  have := (hpl m.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
  simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega

/-- Two dynamic slots, 3 (block 0) and 4 (block 1), allocated in that
order, at clock 2. -/
def mD2 : Mem := (allocDyn (allocDyn Mem.empty 4 (.object true)).1 4 (.object true)).1

def aD2 : Act := act dynFn Temps.init (fun s => if s = 3 then some 0 else if s = 4 then some 1 else none) [1, 0]

/-- `free` ends the instances in the order of its list: `free [3, 4]`
kills block 0 (at clock 2) then block 1 (at 3), `free [4, 3]` the
reverse. -/
theorem free_two_dynamic (E : EnvSpec) :
    ∃ m₁ m₂, Step R [] E [] (.run [.free [3, 4]] (.ret none) aD2 [] mD2) none
        (.run [] (.ret none) { aD2 with live := [] } [] m₁) ∧
      Step R [] E [] (.run [.free [4, 3]] (.ret none) aD2 [] mD2) none (.run [] (.ret none) { aD2 with live := [] } [] m₂) ∧
      (m₁.blocks 0).bind (·.died) = some 2 ∧ (m₁.blocks 1).bind (·.died) = some 3 ∧
      (m₂.blocks 0).bind (·.died) = some 3 ∧ (m₂.blocks 1).bind (·.died) = some 2 :=
  ⟨_, _, .free, .free, by decide, by decide, by decide, by decide⟩

/-- `x` (slot 0, block 2) allocated after the dynamic slots 3 and 4. -/
def mD3 : Mem := (mD2.alloc 4 4 (({} : ObjTables).declTy 0 intQ) (.object true) .unit false).1

def aD3 : Act :=
  act dynFn Temps.init (fun s => if s = 3 then some 0 else if s = 4 then some 1 else if s = 0 then some 2 else none) [2, 1, 0]

/-- A return with two `first` entries frees their instances in `first`'s
order (4's, block 1, at clock 3, then 3's, block 0, at 4), then the rest
of the live list (`x`, block 2, at 5). -/
theorem ret_two_first (E : EnvSpec) :
    ∃ m', Step R [] E [] (.run [] (.ret (some ⟨_, .const (s := true) (w := .b32) 1⟩) [4, 3]) aD3
        [.internal none [] (.ret none) caller] mD3) none (.run [] (.ret none) caller [] m') ∧
      aD3.retFrees [4, 3] = [1, 0, 2] ∧ (m'.blocks 1).bind (·.died) = some 3 ∧
      (m'.blocks 0).bind (·.died) = some 4 ∧ (m'.blocks 2).bind (·.died) = some 5 :=
  ⟨_, .retInternal rfl (by simp [Val.Indet]), by decide, by decide, by decide, by decide⟩

/-- An `int` value whose evaluation fails (`1 / 0`, C17 6.5.5p5). -/
def ciFail : Expr .cint := .bin .div (.const (s := true) (w := .b32) 1) (.const 0)

/-- The same state with `first = [3, 4]`: 3's instance (block 0) dies at
clock 3, then 4's (block 1) at 4, then `x` at 5, in `first`'s order,
not the live list's (`[2, 1, 0]`). -/
theorem ret_two_first_in_order (E : EnvSpec) :
    ∃ m', Step R [] E [] (.run [] (.ret (some ⟨_, .const (s := true) (w := .b32) 1⟩) [3, 4]) aD3
        [.internal none [] (.ret none) caller] mD3) none (.run [] (.ret none) caller [] m') ∧
      aD3.retFrees [3, 4] = [0, 1, 2] ∧ (m'.blocks 0).bind (·.died) = some 3 ∧
      (m'.blocks 1).bind (·.died) = some 4 ∧ (m'.blocks 2).bind (·.died) = some 5 :=
  ⟨_, .retInternal rfl (by simp [Val.Indet]), by decide, by decide, by decide, by decide⟩

/-- The failure arms of a return with a nonempty `first`: a value that
does not evaluate (`retUB`, of the function's result type `int`), an
indeterminate one into a caller (`retIndetUB`), and one to the
environment (`retOutUB`, no ABI value). -/
theorem ret_first_failures (E : EnvSpec) (m : Mem) :
    Step R [] E [] (.run [] (.ret (some ⟨_, ciFail⟩) [3]) aD2 [] m) none .wrong ∧
      Step R [] E [] (.run [] (.ret (some ⟨_, .temp x0⟩) [3]) aD2 [.internal none [] (.ret none) caller] m) none .wrong ∧
      Step R [] E [] (.run [] (.ret (some ⟨_, .temp x0⟩) [3]) aD2 [] m) none .wrong :=
  ⟨.retUB rfl, .retIndetUB rfl (by simp [Val.Indet, aD2, act, Temps.init]),
    .retOutUB (fun _ _ _ _ _ h => by cases h) rfl fun ⟨_, _, _, _, he, h⟩ => by
      cases he
      change ToAbiRet _ _ .undef _ _ at h
      cases h with | val h => cases h⟩

/-- The outward-return fixture (docs/design/VLA.md section 4.2): block 0
a global, shared and revealed at 64, which survives the return; block 1
the instance of the dynamic slot 3 (an `allocDyn` block: alignment 16,
writable), shared earlier and revealed at 32; block 2 the instance of
`x` (slot 0), unrevealed. The activation allocated `a` (block 1, born at
clock 1), then `x` (block 2, born at 2), each at the front of the live
list, which is `[2, 1]`. -/
def blkG : C.Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := some 64, exposed := true,
    shared := true, born := 0, died := none, kind := .object true, owner := .unit,
    ty := ({} : ObjTables).declTy 0 intQ }
def blkV : C.Block :=
  { size := 4, align := DynDecl.align, contents := fun _ => .undef, alive := true, addr := some 32, exposed := true,
    shared := true, born := 1, died := none, kind := .object true, owner := .unit, ty := .untyped }
def blkX : C.Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 2,
    died := none, kind := .object true, owner := .unit, ty := ({} : ObjTables).declTy 0 intQ }

def memOut : Mem :=
  { blocks := fun b => if b = 0 then some blkG else if b = 1 then some blkV else if b = 2 then some blkX else none,
    next := 3, clock := 3, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A pointer-returning function with the dynamic slot 3. -/
def ptrDynFn : Func := { ptrFn with dyns := [{ id := 3 }] }

def aOut : Act :=
  act ptrDynFn (Temps.init.set ⟨_, xp⟩ (.ptr (.blk 1 0 .whole))) (fun s => if s = 3 then some 1 else if s = 0 then some 2 else none)
    [2, 1]

/-- The memory after the return: `a`'s block exposed by the conversion,
then `a` and `x` freed (`retFrees [3] = [1, 2]`). -/
def m3Out : Mem := (memOut.update 1 { blkV with exposed := true }).freeAll [1, 2]

/-- The raw snapshot the environment is given: a byte at `a`'s address
32, and the global's bytes. -/
def sOut : Nat → Option (BitVec 8) := fun a => if 64 ≤ a ∧ a < 68 then some 9 else if a = 32 then some 7 else none

theorem m3Out_blocks (b : BlockId) (blk : C.Block) (h : m3Out.blocks b = some blk) : (b = 0 ∧ blk = blkG) ∨ blk.alive = false := by
  by_cases h0 : b = 0
  · subst h0; simp [m3Out, Mem.freeAll, Mem.free, Mem.update, memOut] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [m3Out, Mem.freeAll, Mem.free, Mem.update, memOut] at h; subst h; exact .inr rfl
    · by_cases h2 : b = 2
      · subst h2; simp [m3Out, Mem.freeAll, Mem.free, Mem.update, memOut] at h; subst h; exact .inr rfl
      · simp [m3Out, Mem.freeAll, Mem.free, Mem.update, memOut, h0, h1, h2] at h

theorem m3Out_shared (a : Nat) : m3Out.sharedMask a ↔ 64 ≤ a ∧ a < 68 := by
  constructor
  · rintro ⟨b, blk, base, hb, ha, -, -, hbase, h1, h2⟩
    rcases m3Out_blocks b blk hb with ⟨rfl, rfl⟩ | hd
    · simp [blkG] at hbase h2; subst hbase; omega
    · simp [hd] at ha
  · intro h
    exact ⟨0, blkG, 64, by simp [m3Out, Mem.freeAll, Mem.free, Mem.update, memOut], rfl, rfl, rfl, rfl, h.1,
      by simp [blkG]; omega⟩

/-- **Returning to the environment through a pending external call**,
with `first = [3]`: the value, a pointer to the live dynamic array, is
converted (to 32) while the array is alive; then `a` dies (at clock 3)
before `x` (at 4), in `first`'s order, not the live list's. After the
return the dead array is no longer shared: the history entry the pending
call records restricts the raw snapshot to the post-return mask, which
omits 32 (where the raw snapshot had a byte) and keeps the surviving
global's 64 (no over-masking); the same mask is the one `recordRet`
records. -/
theorem retOut_first_dynamic (E : EnvSpec) :
    Step R [] E [] (.run [] (.ret (some ⟨_, .temp xp⟩) [3]) aOut [.pending "f" [] [] none none [] (.ret none) caller] memOut)
      (some (.retOut (some (.mk 64 32)) sOut))
      (.wait [.pending "f" [] [.retOut (some (.mk 64 32)) (C.Snapshot.restrict sOut m3Out.sharedMask)] none none []
        (.ret none) caller] m3Out.recordRet) ∧
      C.Snapshot.restrict sOut m3Out.sharedMask 32 = none ∧ C.Snapshot.restrict sOut m3Out.sharedMask 64 = some 9 ∧
      m3Out.recordRet.retMasks = [m3Out.sharedMask] ∧
      (m3Out.blocks 1).bind (·.died) = some 3 ∧ (m3Out.blocks 2).bind (·.died) = some 4 := by
  have hb : memOut.blocks 1 = some blkV := rfl
  refine ⟨.retOut (v := .ptr (.blk 1 0 .whole)) (m₁ := memOut.update 1 { blkV with exposed := true }) (fun _ _ _ _ _ h => by cases h)
    rfl (.plain <| .val (.ptr ⟨_, hb, rfl⟩ (.blk hb (by decide) (.mk (.known hb rfl rfl) hb)))) (.done fun b blk hr hb' => ?_)
    (.done fun _ ⟨_, b, blk, _, _, ⟨hb', ha, _⟩, hc⟩ => ?_) ?_,
    ?_, ?_, ?_, by decide, by decide⟩
  · obtain ⟨⟨blk', hb'', ha⟩, -⟩ := hr
    rcases m3Out_blocks b blk hb' with ⟨rfl, rfl⟩ | hd
    · rfl
    · rw [hb''] at hb'; cases hb'; simp [hd] at ha
  · rcases m3Out_blocks b blk hb' with ⟨rfl, rfl⟩ | hd
    · simp [blkG] at hc
    · simp [hd] at ha
  · intro a b blk base hs
    have hm : m3Out.sharedMask a := ⟨b, blk, base, hs⟩
    rw [m3Out_shared] at hm
    obtain ⟨hb', ha, -, -, hbase, h1, h2⟩ := hs
    rcases m3Out_blocks b blk hb' with ⟨rfl, rfl⟩ | hd
    · refine ⟨9, by simp [sOut, hm], fun w hw => ?_⟩
      simp [blkG, Mem.intByte] at hw
    · simp [hd] at ha
  · have : ¬ m3Out.sharedMask 32 := fun h => by rw [m3Out_shared] at h; omega
    simp [C.Snapshot.restrict, this]
  · have : m3Out.sharedMask 64 := (m3Out_shared 64).2 (by omega)
    simp [C.Snapshot.restrict, this, sOut]
  · simp [m3Out, Mem.freeAll, Mem.free, Mem.update, memOut]

/-- A live, unrevealed and unexposed dynamic instance (block 0, of slot
3), the only block. -/
def mU : Mem := (allocDyn Mem.empty 4 (.object true)).1

def aU : Act := act ptrDynFn (Temps.init.set ⟨_, xp⟩ (.ptr (.blk 0 0 .whole))) (fun s => if s = 3 then some 0 else none) [0]

theorem mU_bounded : Mem.Bounded mU (fun _ => 16) := fun b blk hb => by
  by_cases h : b = 0
  · subst h; simp only [mU, allocDyn, Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb
    subst hb; simp [C.vlaBytes, Mem.addrBound]
  · simp [mU, allocDyn, Mem.alloc, Mem.update, Mem.empty, h] at hb

/-- **The cleanup starts from the memory the conversion produced**:
returning a pointer to the unrevealed array `a` to the environment
reveals it (here at 16) and exposes it, and the block keeps that address
and exposure after `a` dies, as a cleanup of the converted memory, not
of the memory before the conversion, gives. -/
theorem retOut_reveal_dynamic (E : EnvSpec) :
    ∃ m₃ : Mem, Step R [] E [] (.run [] (.ret (some ⟨_, .temp xp⟩) [3]) aU [.pending "f" [] [] none none [] (.ret none) caller] mU)
        (some (.retOut (some (.mk 64 16)) (fun _ => none)))
        (.wait [.pending "f" [] [.retOut (some (.mk 64 16)) (C.Snapshot.restrict (fun _ => none) m₃.sharedMask)] none none []
          (.ret none) caller] m₃.recordRet) ∧
      (m₃.blocks 0).map (fun b => (b.addr, b.exposed, b.alive)) = some (some 16, true, false) := by
  refine ⟨_, .retOut (v := .ptr (.blk 0 0 .whole)) (fun _ _ _ _ _ h => by cases h) rfl
    (.plain <| .val (.ptr ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.fresh rfl rfl rfl
      ⟨by decide, by decide, by simp [C.vlaBytes, Mem.addrBound],
        fun b' _ _ hne hb _ _ => by simp [mU, allocDyn, Mem.alloc, Mem.update, Mem.empty, hne] at hb,
        ⟨_, Mem.placement_of_bounded (allocDyn_consistent 4 _ (by decide)) mU_bounded, rfl⟩⟩) rfl))))
    (.done fun b blk hr hb' => ?_) (.done fun _ ⟨a, b, blk, base, _, hs, _⟩ => ?_) (fun a b blk base hs => ?_), ?_⟩
  · obtain ⟨⟨blk', hb'', ha⟩, -⟩ := hr
    by_cases h : b = 0
    · subst h; simp [Mem.freeAll, Mem.free, Mem.update, Act.retAll, Act.retFrees, Act.instances, eraseEach, aU, act, mU, allocDyn,
        Mem.alloc, Mem.empty] at hb''
      subst hb''; simp at ha
    · simp [Mem.freeAll, Mem.free, Mem.update, Act.retAll, Act.retFrees, Act.instances, eraseEach, aU, act, mU, allocDyn,
        Mem.alloc, Mem.empty, h] at hb''
  · obtain ⟨hb', ha, -⟩ := hs
    by_cases h : b = 0
    · subst h; simp [Mem.freeAll, Mem.free, Mem.update, Act.retAll, Act.retFrees, Act.instances, eraseEach, aU, act, mU, allocDyn,
        Mem.alloc, Mem.empty] at hb'
      subst hb'; simp at ha
    · simp [Mem.freeAll, Mem.free, Mem.update, Act.retAll, Act.retFrees, Act.instances, eraseEach, aU, act, mU, allocDyn,
        Mem.alloc, Mem.empty, h] at hb'
  · obtain ⟨hb', ha, -⟩ := hs
    by_cases h : b = 0
    · subst h; simp [Mem.freeAll, Mem.free, Mem.update, Act.retAll, Act.retFrees, Act.instances, eraseEach, aU, act, mU, allocDyn,
        Mem.alloc, Mem.empty] at hb'
      subst hb'; simp at ha
    · simp [Mem.freeAll, Mem.free, Mem.update, Act.retAll, Act.retFrees, Act.instances, eraseEach, aU, act, mU, allocDyn,
        Mem.alloc, Mem.empty, h] at hb'
  · simp [Mem.freeAll, Mem.free, Mem.update, Act.retAll, Act.retFrees, Act.instances, eraseEach, aU, act, mU, allocDyn,
      Mem.alloc, Mem.empty]

/-- The last size that fits the address space from the empty memory,
`Mem.addrBound - 16` (at the first address of alignment 16), and the
first that does not, for `dynAlloc` and `alloca` (the model's
address-space restriction, docs/C-SEMANTICS.md, *Restrictions*). -/
theorem alloca_fits_boundary (E : EnvSpec) :
    (∃ s', Step R [] E [] (.run [.dynAlloc 3 (sz (Mem.addrBound - 16)) [sz (Mem.addrBound - 16)]] (.ret none) (act dynFn Temps.init) [] Mem.empty)
        none s' ∧ s' ≠ .wrong) ∧
      Step R [] E [] (.run [.dynAlloc 3 (sz (Mem.addrBound - 15)) [sz (Mem.addrBound - 15)]] (.ret none) (act dynFn Temps.init) [] Mem.empty) none
        .wrong ∧
      (∃ s', Step R [] E [] (.run [.alloca xp (sz (Mem.addrBound - 16))] (.ret none) (act dynFn Temps.init) [] Mem.empty)
        none s' ∧ s' ≠ .wrong) ∧
      Step R [] E [] (.run [.alloca xp (sz (Mem.addrBound - 15))] (.ret none) (act dynFn Temps.init) [] Mem.empty) none
        .wrong := by
  have e : R.eval ((act dynFn Temps.init).ctx []) (act dynFn Temps.init).temps (sz (Mem.addrBound - 15)) =
      some (.int (Mem.addrBound - 15 : Nat)) := by decide
  refine ⟨⟨_, .dynAlloc (sz := (Mem.addrBound - 16 : Nat)) (d := { id := 3 }) (by decide) rfl rfl rfl
      ⟨_, allocDyn_consistent _ _ (by decide)⟩, fun h => by cases h⟩,
    .dynAllocUB (d := { id := 3 }) rfl ?_,
    ⟨_, .alloca (sz := (Mem.addrBound - 16 : Nat)) (by decide) ⟨_, allocDyn_consistent _ _ (by decide)⟩, fun h => by cases h⟩,
    .allocaUB ?_⟩
  · rintro ⟨n, _, _, hn, -, -, pl, hpl, -⟩
    rw [e] at hn; cases hn
    have := (hpl Mem.empty.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
    simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega
  · rintro ⟨n, hn, pl, hpl, -⟩
    rw [e] at hn; cases hn
    have := (hpl Mem.empty.next _ (by simp [allocDyn, Mem.alloc, Mem.update]; rfl)).2.2.1.2.1
    simp only [C.vlaBytes, Mem.addrBound, DynDecl.align] at this; omega

/-- `mem1` (slot 0's instance, block 0) and two zero-byte `alloca`s after
it. -/
def mZ1 : Mem := (allocDyn mem1 0 (.object true)).1
def mZ2 : Mem := (allocDyn mZ1 0 (.object true)).1

theorem spread_mem1 : Spread mem1 := spread_empty.alloc (by decide) (by decide) (by decide) _ _ _ _

/-- Two zero-byte `alloca`s after a live instance of slot 0: each is a
distinct live block of one byte (`C.vlaBytes`), appended after slot 0's;
the return frees slot 0's instance (at clock 3), then the `alloca`
blocks in allocation order (4, 5). -/
theorem alloca_zero_twice_ret (E : EnvSpec) :
    ∃ a₁ a₂ m', Step R [] E [] (.run [.alloca xp (sz 0), .alloca xp (sz 0)] (.ret none) (act bodyFn Temps.init (fun s => if s = 0 then some 0 else none) [0])
        [.internal none [] (.ret none) caller] mem1) none (.run [.alloca xp (sz 0)] (.ret none) a₁ [.internal none [] (.ret none) caller] mZ1) ∧
      Step R [] E [] (.run [.alloca xp (sz 0)] (.ret none) a₁ [.internal none [] (.ret none) caller] mZ1) none
        (.run [] (.ret none) a₂ [.internal none [] (.ret none) caller] mZ2) ∧
      Step R [] E [] (.run [] (.ret none) a₂ [.internal none [] (.ret none) caller] mZ2) none (.run [] (.ret none) caller [] m') ∧
      a₂.live = [0, 1, 2] ∧ (mZ2.blocks 1).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      (mZ2.blocks 2).map (fun b => (b.size, b.alive)) = some (1, true) ∧
      (m'.blocks 0).bind (·.died) = some 3 ∧ (m'.blocks 1).bind (·.died) = some 4 ∧ (m'.blocks 2).bind (·.died) = some 5 :=
  ⟨_, _, _, .alloca (sz := 0) rfl ⟨_, consistent_spread (spread_mem1.allocDyn (by decide) _)⟩,
    .alloca (sz := 0) rfl ⟨_, consistent_spread ((spread_mem1.allocDyn (by decide) _).allocDyn (by decide) _)⟩,
    .retInternal rfl (by simp [Val.Indet]), rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- An `alloca` whose size does not evaluate is undefined, and has no
successful step. -/
theorem alloca_fail_size (E : EnvSpec) (m : Mem) (a' : Act) (m' : Mem) :
    Step R [] E [] (.run [.alloca xp szFail] (.ret none) (act dynFn Temps.init) [] m) none .wrong ∧
      ¬ Step R [] E [] (.run [.alloca xp szFail] (.ret none) (act dynFn Temps.init) [] m) none (.run [] (.ret none) a' [] m') :=
  ⟨.allocaUB fun ⟨_, h, _⟩ => (by cases h), fun h => by cases h with | alloca hv _ => cases hv⟩

theorem Spread.freeAll {m : Mem} (h : Spread m) : ∀ bs : List BlockId, Spread (m.freeAll bs) := by
  intro bs
  induction bs generalizing m with
  | nil => exact h
  | cons b bs ih =>
    simp only [Mem.freeAll]
    split
    · rename_i blk hb
      refine ih ⟨h.1, fun b' blk' hb' => ?_⟩
      simp only [Mem.free, Mem.update] at hb'
      split at hb'
      · cases hb'; exact h.2 b blk hb
      · exact h.2 b' blk' hb'
    · exact ih h

/-- The memory after a first instance of slot 3 (block 0) was allocated
and freed, and a second allocated (block 1). -/
def mR1 : Mem := (allocDyn Mem.empty 4 (.object true) (dT 4)).1
def mR2 : Mem := mR1.freeAll [0]
def mR3 : Mem := (allocDyn mR2 4 (.object true) (dT 4)).1

/-- Executing a VLA declaration again after its instance's end (C17
6.2.4p7): `dynAlloc 3`, `free [3]`, `dynAlloc 3` rebinds slot 3 to the
new block 1, the dead block 0 left behind. -/
theorem dynAlloc_rebinds (E : EnvSpec) :
    ∃ a₁ a₂ a₃, Step R [] E [] (.run [.dynAlloc 3 (sz 4) [sz 4], .free [3], .dynAlloc 3 (sz 4) [sz 4]] (.ret none) (act dynFn Temps.init) [] Mem.empty)
        none (.run [.free [3], .dynAlloc 3 (sz 4) [sz 4]] (.ret none) a₁ [] mR1) ∧
      Step R [] E [] (.run [.free [3], .dynAlloc 3 (sz 4) [sz 4]] (.ret none) a₁ [] mR1) none (.run [.dynAlloc 3 (sz 4) [sz 4]] (.ret none) a₂ [] mR2) ∧
      Step R [] E [] (.run [.dynAlloc 3 (sz 4) [sz 4]] (.ret none) a₂ [] mR2) none (.run [] (.ret none) a₃ [] mR3) ∧
      a₁.slots 3 = some 0 ∧ a₂.live = [] ∧ a₃.slots 3 = some 1 ∧ a₃.live = [1] ∧ mR3.aliveB 0 = false ∧ mR3.aliveB 1 = true :=
  ⟨_, _, _, .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .free, .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl
      ⟨_, consistent_spread (((spread_empty.allocDyn (by decide) _).freeAll [0]).allocDyn (by decide) _)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The memories of one site run twice with different shapes: slot 10's
first instance (block 0) of `unsigned char[2][3]`, freed, then a second
(block 1) of `unsigned char[3][2]`. -/
def mS1 : Mem := (allocDyn Mem.empty 6 (.object true) (({} : ObjTables).declTy 0 (uc2 2 3))).1
def mS2 : Mem := mS1.freeAll [0]
def mS3 : Mem := (allocDyn mS2 6 (.object true) (({} : ObjTables).declTy 0 (uc2 3 2))).1

/-- **Each instance has its own shape** (C17 6.2.4p7, 6.7.6.2p5): one
site run with the dimensions `[2, 3]`, freed, and run again with `[3,
2]` binds slot 10 to a new block 1 of type `unsigned char[3][2]`, the
dead block 0 keeping `unsigned char[2][3]`. -/
theorem dynAlloc_rebinds_shapes (E : EnvSpec) :
    ∃ a₁ a₂ a₃,
      Step R [] E [] (.run [.dynAlloc 10 (sz 6) [sz 2, sz 3], .free [10]] (.ret none) (act dynFn Temps.init) [] Mem.empty)
        none (.run [.free [10]] (.ret none) a₁ [] mS1) ∧
      Step R [] E [] (.run [.free [10]] (.ret none) a₁ [] mS1) none (.run [] (.ret none) a₂ [] mS2) ∧
      Step R [] E [] (.run [.dynAlloc 10 (sz 6) [sz 3, sz 2]] (.ret none) a₂ [] mS2) none (.run [] (.ret none) a₃ [] mS3) ∧
      a₁.slots 10 = some 0 ∧ a₃.slots 10 = some 1 ∧ mS3.aliveB 0 = false ∧ mS3.aliveB 1 = true ∧
      (mS3.blocks 0).map (·.ty) = some (({} : ObjTables).declTy 0 (uc2 2 3)) ∧
      (mS3.blocks 1).map (·.ty) = some (({} : ObjTables).declTy 0 (uc2 3 2)) :=
  ⟨_, _, _, .dynAlloc (sz := 6) (d := { id := 10, type := uc2N }) rfl rfl rfl rfl
      ⟨_, consistent_spread (spread_empty.allocDyn (by decide) _)⟩,
    .free, .dynAlloc (sz := 6) (d := { id := 10, type := uc2N }) rfl rfl rfl rfl
      ⟨_, consistent_spread (((spread_empty.allocDyn (by decide) _).freeAll [0]).allocDyn (by decide) _)⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A dynamic slot (6, of a `const int` array) gets C's typed block (ruling
Q-D): `object true`, with the declared type its template instantiated
with the dimension `[1]` gives, `const int[1]` (C's `vlaTy`), whose bits
are `const` (`Block.ConstAt`, as in C's `vlaAllocV` block; the store
refusal is `Compile.LineariseTests.lin_const_vla`); with the
dimension `[2]` the size 4 is not the instance's (8 bytes), and the
allocation is undefined. -/
theorem dynAlloc_typed (E : EnvSpec) :
    (∃ a', Step R [] E [] (.run [.dynAlloc 6 (sz 4) [sz 1]] (.ret none) (act dynFn Temps.init) [] Mem.empty) none
      (.run [] (.ret none) a' [] (allocDyn Mem.empty 4 (.object true) (({} : ObjTables).declTy 0 (cintK 1))).1) ∧
      ((allocDyn Mem.empty 4 (.object true) (({} : ObjTables).declTy 0 (cintK 1))).1.blocks 0).map
        (fun b => (b.kind, b.ty)) = some (.object true, ({} : ObjTables).declTy 0 (cintK 1))) ∧
    Step R [] E [] (.run [.dynAlloc 6 (sz 4) [sz 2]] (.ret none) (act dynFn Temps.init) [] Mem.empty) none .wrong :=
  ⟨⟨_, .dynAlloc (sz := 4) (d := { id := 6, type := cintN }) rfl rfl rfl rfl ⟨_, allocDyn_consistent 4 _ (by decide)⟩,
    rfl⟩, .dynAllocUB (d := { id := 6, type := cintN }) rfl fun ⟨_, _, _, h1, h2, h3, _⟩ => by
      cases h1; cases h2; cases h3⟩

/-! #### Milestone 9: fresh allocations (`Proof/Opt/SlotsDyn.lean`'s conclusions) -/

/-- `alloca` after a VLA's end, the slot map still binding the dead
block: `alloc [0]` (block 0, live), `dynAlloc 3` (block 1), `free [3]`
(block 1 dead, slot 3 still bound to it), then `alloca`, whose block is
the memory's `next`, 2: neither the stale binding of slot 3, nor live,
nor any slot's current instance (both conclusions of `FreshAllocas`). -/
theorem alloca_fresh_stale_binding (E : EnvSpec) :
    ∃ a₁ a₂ a₃ a₄ m₁ m₂ m₃ m₄,
      Step R [] E [] (.run [.alloc [0], .dynAlloc 3 (sz 4) [sz 4], .free [3], .alloca xp (sz 4)] (.ret none) (act dynFn Temps.init) [] Mem.empty)
        none (.run [.dynAlloc 3 (sz 4) [sz 4], .free [3], .alloca xp (sz 4)] (.ret none) a₁ [] m₁) ∧
      Step R [] E [] (.run [.dynAlloc 3 (sz 4) [sz 4], .free [3], .alloca xp (sz 4)] (.ret none) a₁ [] m₁)
        none (.run [.free [3], .alloca xp (sz 4)] (.ret none) a₂ [] m₂) ∧
      Step R [] E [] (.run [.free [3], .alloca xp (sz 4)] (.ret none) a₂ [] m₂) none (.run [.alloca xp (sz 4)] (.ret none) a₃ [] m₃) ∧
      Step R [] E [] (.run [.alloca xp (sz 4)] (.ret none) a₃ [] m₃) none (.run [] (.ret none) a₄ [] m₄) ∧
      a₃.slots 0 = some 0 ∧ a₃.slots 3 = some 1 ∧ a₃.live = [0] ∧ m₃.aliveB 1 = false ∧ m₃.next = 2 ∧
      m₃.next ≠ 1 ∧ m₃.next ∉ a₃.live ∧ (∀ y, a₃.slots y ≠ some 2) ∧
      a₄.temps ⟨_, xp⟩ = .ptr (.blk 2 0 .whole) ∧ a₄.live = [0, 2] := by
  refine ⟨_, _, _, _, _, _, _, _, .alloc (.cons rfl ⟨_, mem1_consistent⟩ .nil),
    .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl ⟨_, consistent_spread (spread_mem1.allocDyn (by decide) _)⟩,
    .free, .alloca (sz := 4) rfl ⟨_, consistent_spread (((spread_mem1.allocDyn (by decide) _).freeAll _).allocDyn (by decide) _)⟩, ?_⟩
  refine ⟨rfl, rfl, rfl, by decide, rfl, by decide, by decide, fun y => ?_, by simp [Temps.set]; rfl, rfl⟩
  by_cases h3 : y = 3
  · subst h3; simp only [setSlot]; decide
  · by_cases h0 : y = 0
    · subst h0; simp only [setSlot, h3]; decide
    · simp [setSlot, act, h3, h0]

/-- The function `g` of `unitG` with the dynamic slot 3 and one block,
label 0: `dynAlloc 3 4`, a call of the external `h`, `free [3]`, and a
jump back to its own start, the one allocation site of slot 3. -/
def loopBody : List Inst := [.dynAlloc 3 (sz 4) [sz 4], .op (.call none (.direct ⟨"h", false⟩) voidSig []), .free [3]]
def loopBlk : Block := { params := [], body := loopBody, term := .jump ⟨0, []⟩ }
def loopG : Func := { gFn with dyns := [{ id := 3 }], blocks := [(0, loopBlk)] }
def unitLoop : Unit := { unitG with funcs := [loopG] }
def actLoop : Act := { callerG with fn := loopG }

/-- The blocks of `memGH` fit `Spread`'s placement. -/
theorem memGH_spread : Spread memGH := by
  refine ⟨rfl, fun b blk hb => ?_⟩
  by_cases h1 : b = 1
  · subst h1; simp [memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
  · by_cases h0 : b = 0
    · subst h0; simp [memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    · simp [memGH, Mem.alloc, Mem.update, Mem.empty, h0, h1] at hb

/-- `memGH` with a VLA's block (2). -/
def memL1 : Mem := (allocDyn memGH 4 (.object true) (dT 4)).1

/-- No block of `memL1` is exposed, and none is large enough to hold a
pointer, so nothing is reachable from no roots: the external call shares
nothing. -/
theorem memL1_closed : Mem.ExposeClosure [] memL1 memL1 := by
  have hs : ∀ b blk, memL1.blocks b = some blk → blk.exposed = false ∧ blk.size ≤ 4 := by
    intro b blk hb
    by_cases h2 : b = 2
    · subst h2; simp [memL1, allocDyn, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    · have : memGH.blocks b = some blk := by
        simpa [memL1, allocDyn, Mem.alloc, Mem.update, show memGH.next = 2 from rfl, h2] using hb
      exact ⟨(memGH_blocks b blk this).1, by rw [(memGH_blocks b blk this).2]; decide⟩
  refine .done fun b blk hr _ => ?_
  obtain ⟨-, ⟨blk', hb, he⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, -, hi, -⟩⟩ := hr
  · rw [(hs b blk' hb).1] at he; cases he
  · cases hv
  · have := (hs b' blk' hb').2; omega

/-- `memL1`'s shared bytes hold no fragment: its one object, the VLA's
block, is not shared. -/
theorem memL1_resolved : memL1.SharedResolved := by
  rintro _ ⟨_, b, blk, _, _, ⟨hb, _, ho, hs, _⟩, _⟩
  by_cases h2 : b = 2
  · subst h2; simp [memL1, allocDyn, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; cases hs
  · have : memGH.blocks b = some blk := by
      simpa [memL1, allocDyn, Mem.alloc, Mem.update, show memGH.next = 2 from rfl, h2] using hb
    exact absurd ho (memGH_notObject b blk this)

/-- **A one-site loop's VLA across a suspension**: `dynAlloc 3` binds
slot 3 to block 2; the call of `h` suspends the activation with the VLA
live; the environment takes its turn (`envStep` with no operations: a
reduced form of a callback, which would call into the units and return
out before the call resumes, not run here) and returns; the `free [3]`
ends the instance, and the jump reaches the allocation site
again. There the old binding (block 2) has no live instance
(`FreshDynAllocs`'s conclusion, `instances [3] = []`) though the slot
map still names it, and the next allocation binds slot 3 to a new block,
3. -/
theorem dynAlloc_fresh_across_call :
    ∃ a₁ a₂ a₃ a₄ m₂ m₄,
      Step R [unitLoop] EnvSpec.any [] (.run loopBody (.jump ⟨0, []⟩) actLoop [] memGH) none
        (.run (loopBody.drop 1) (.jump ⟨0, []⟩) a₁ [] memL1) ∧
      Step R [unitLoop] EnvSpec.any [] (.run (loopBody.drop 1) (.jump ⟨0, []⟩) a₁ [] memL1) (some (.extCall "h" [] 0))
        (.wait [.pending "h" [] [] none none [.free [3]] (.jump ⟨0, []⟩) a₁] memL1.pushView) ∧
      Step R [unitLoop] EnvSpec.any [] (.wait [.pending "h" [] [] none none [.free [3]] (.jump ⟨0, []⟩) a₁] memL1.pushView)
        (some (.envStep [])) (.wait [.pending "h" [] [.envStep []] none none [.free [3]] (.jump ⟨0, []⟩) a₁] memL1.pushView) ∧
      Step R [unitLoop] EnvSpec.any [] (.wait [.pending "h" [] [.envStep []] none none [.free [3]] (.jump ⟨0, []⟩) a₁] memL1.pushView)
        (some (.extRet none [])) (.run [.free [3]] (.jump ⟨0, []⟩) a₁ [] memL1.pushView.popView) ∧
      Step R [unitLoop] EnvSpec.any [] (.run [.free [3]] (.jump ⟨0, []⟩) a₁ [] memL1) none (.run [] (.jump ⟨0, []⟩) a₂ [] m₂) ∧
      Step R [unitLoop] EnvSpec.any [] (.run [] (.jump ⟨0, []⟩) a₂ [] m₂) none (.run loopBody (.jump ⟨0, []⟩) a₃ [] m₂) ∧
      Step R [unitLoop] EnvSpec.any [] (.run loopBody (.jump ⟨0, []⟩) a₃ [] m₂) none
        (.run (loopBody.drop 1) (.jump ⟨0, []⟩) a₄ [] m₄) ∧
      a₁.slots 3 = some 2 ∧ a₁.live = [2] ∧ a₃.slots 3 = some 2 ∧ a₃.instances [3] = [] ∧ m₂.aliveB 2 = false ∧
      a₄.slots 3 = some 3 ∧ a₄.live = [3] := by
  refine ⟨_, _, _, _, _, _,
    .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl ⟨_, consistent_spread (memGH_spread.allocDyn (by decide) _)⟩,
    .call (.external (p := .blk 0 0 .whole) (b := 0) (vs := []) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl
      (by intro ds hds d hd; simp [unitLoop, unitG] at hds; subst hds; simp at hd; subst hd; intro; rfl) .nil rfl memL1_closed
      (.done memL1_resolved)),
    .envStep .nil, .extRet .nil .void (C.RetBreach.nil _), .free, .jump (blk := loopBlk) ⟨rfl, [], rfl, rfl, rfl⟩,
    .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl
      ⟨_, consistent_spread (((memGH_spread.allocDyn (by decide) _).freeAll _).allocDyn (by decide) _)⟩, ?_⟩
  · decide
  · exact ⟨rfl, rfl, rfl, by decide, by decide, rfl, rfl⟩

/-! #### Milestone 9: fresh allocations from startup -/

/-- `Spread` where a block may also be revealed, at its place, at an
address of at most 256. -/
def SpreadA (m : Mem) : Prop :=
  m.constraints = [] ∧ ∀ b blk, m.blocks b = some blk →
    blk.size ≤ 16 ∧ 0 < blk.align ∧ 16 % blk.align = 0 ∧ ∀ a, blk.addr = some a → a = 16 * (b + 1) ∧ a ≤ 256

theorem SpreadA.alloc {m : Mem} (h : SpreadA m) {n al : Nat} (hn : n ≤ 16) (ha : 0 < al) (hal : 16 % al = 0)
    (ty : C.DeclTy) (k : C.BlockKind) (o : C.Owner) (rl : Bool) :
    SpreadA (m.alloc n al ty k o rl).1 := by
  refine ⟨h.1, fun b blk hb => ?_⟩
  simp only [Mem.alloc, Mem.update] at hb
  split at hb
  · cases hb; exact ⟨hn, ha, hal, fun _ h => by cases h⟩
  · exact h.2 b blk hb

theorem SpreadA.allocDyn {m : Mem} (h : SpreadA m) {n : Int} (hn : C.vlaBytes n ≤ 16) (k : C.BlockKind) {ty : C.DeclTy} :
    SpreadA (allocDyn m n k ty).1 := h.alloc hn (by decide) (by decide) _ _ _ _

theorem SpreadA.freeAll {m : Mem} (h : SpreadA m) : ∀ bs : List BlockId, SpreadA (m.freeAll bs) := by
  intro bs
  induction bs generalizing m with
  | nil => exact h
  | cons b bs ih =>
    simp only [Mem.freeAll]
    split
    · rename_i blk hb
      refine ih ⟨h.1, fun b' blk' hb' => ?_⟩
      simp only [Mem.free, Mem.update] at hb'
      split at hb'
      · cases hb'; subst_vars; exact h.2 _ blk hb
      · exact h.2 b' blk' hb'
    · exact ih h

theorem SpreadA.recordRet {m : Mem} (h : SpreadA m) : SpreadA m.recordRet := h

theorem consistent_spreadA {m : Mem} (h : SpreadA m) : Mem.Consistent m (fun b => 16 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by rw [h.1] at hc; cases hc⟩
  · obtain ⟨hs, ha, hal, hn⟩ := h.2 b blk hb
    have hle : blk.align ≤ 16 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero hal)
    refine ⟨?_, Nat.mul_pos (by decide) (Nat.succ_pos _), ⟨ha, Nat.le_trans (by omega : blk.align + blk.size ≤ 32) (by decide),
      fun a ha' => ?_⟩, fun a ha' => (hn a ha').1.symm⟩
    · show 16 * (b + 1) % blk.align = 0
      rw [Nat.mul_mod, hal, Nat.zero_mul, Nat.zero_mod]
    · have h1 : a = 16 * (b + 1) := (hn a ha').1
      have h2 : a ≤ 256 := (hn a ha').2
      have : a + blk.size ≤ 288 := by omega
      exact Nat.le_trans this (by decide)
  · have := (h.2 b blk hb).1; have := (h.2 b' blk' hb').1
    dsimp only
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · left; omega
    · right; omega

/-- Reveal block `b` at `a`, exposed and shared with the environment. -/
def shareAt (m : Mem) (b a : Nat) : Mem :=
  match m.blocks b with
  | some blk => m.update b { blk with addr := some a, exposed := true, shared := true }
  | none => m

/-- The startup memory of the fixtures below: the external `h` (block
0), and `g` (block 1, at 32) and `k` (block 2, at 48) of unit 0, both
shared, so the environment may call them. -/
def memS : Mem :=
  shareAt (shareAt (memGH.alloc 1 1 .untyped (.function (some 0) "k") .unit false).1 1 32) 2 48

theorem memS_spread : SpreadA memS := by
  refine ⟨rfl, fun b blk hb => ?_⟩
  by_cases h0 : b = 0
  · subst h0; simp [memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; simp
  · by_cases h1 : b = 1
    · subst h1; simp [memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; simp
    · by_cases h2 : b = 2
      · subst h2; simp [memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; simp
      · simp [memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty, h0, h1, h2] at hb

/-- `g`, its entry block the sequence of `alloca_fresh_stale_binding`:
`alloc [0]`, `dynAlloc 3`, `free [3]`, `alloca`, a return. -/
def staleBody : List Inst := [.alloc [0], .dynAlloc 3 (sz 4) [sz 4], .free [3], .alloca xp (sz 4)]
def staleBlk : Block := { params := [], body := staleBody, term := .ret none }
def staleSlots : List SlotDecl := [⟨0, 4, 4, false, intQ⟩]
def staleG : Func := { gFn with slots := staleSlots, dyns := [{ id := 3 }], blocks := [(0, staleBlk)] }
def unitStale : Unit := { unitG with syms := [⟨"h", false⟩, ⟨"g", false⟩, ⟨"k", false⟩], funcs := [staleG] }

/-- The call in to `g` at 32, with no argument and an empty stack range. -/
def cinG : Event := .callIn 32 [] [] 0 0

theorem not_meets_empty (m : Mem) : ¬ m.EnvMeets 0 0 := fun ⟨_, _, _, _, _, _, _, h, _⟩ => by omega

/-- A step of `Step` is a step of `ltsWith`, its event appended to the trace. -/
theorem lstep {gs : List Unit} {E : EnvSpec} {log : List Event} {s : State} {l : Option Event} {s' : State}
    (h : Step R gs E log s l s') : (ltsWith R gs E).step (s, log) l (s', log ++ l.toList) := ⟨h, rfl⟩

/-- The environment calls `g` at 32: its entry block starts, no slot bound. -/
theorem callIn_stale :
    Step R [unitStale] EnvSpec.any [] (.wait [] memS) (some cinG)
      (.run staleBody (.ret none) (Act.start 0 staleG (fun _ => none) [] []) [] memS) :=
  .callIn (u := 0) (fn := staleG) (m₁ := memS) (m₂ := memS) (vs := []) (σ := fun _ => none) (bs := []) (by trivial)
    ⟨1, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil .nil .nil rfl (not_meets_empty _)

/-- `g` receiving its pointer argument in temporary 0, a temp entry
parameter (`Func.resParam`), and no slot parameter. -/
def resG : Func := { gFn with sig := { voidSig with params := [.ptr] }, resParam := some ⟨.ptr, ⟨0⟩⟩ }
def unitRes : Unit := { unitStale with funcs := [resG] }

/-- **A call in to a temp entry parameter**: the environment calls `g` at
32 with a pointer; `g` starts with the pointer in temporary 0, no slot
bound and no block allocated: the memory is exactly the result of
reading the pointer (`OfAbi.ptr`, which advances the ambiguity counter,
`Mem.bumpAmb`), with `next` unchanged. -/
theorem callIn_resParam (a : BitVec 64) (p : C.Ptr) (h : memS.IntToPtr a p) :
    Step R [unitRes] EnvSpec.any [] (.wait [] memS) (some (.callIn 32 [.mk 64 a] [] 0 0))
      (.run [] (.ret none) (Act.start 0 resG (fun _ => none) [] [.ptr p]) [] memS.bumpAmb) ∧
    (Act.start 0 resG (fun _ => none) [] [.ptr p]).temps ⟨.ptr, ⟨0⟩⟩ = .ptr p ∧
    (Act.start 0 resG (fun _ => none) [] [.ptr p]).live = [] ∧
    memS.bumpAmb.next = memS.next :=
  ⟨.callIn (u := 0) (fn := resG) (m₁ := memS) (m₂ := memS.bumpAmb) (vs := [.ptr p]) (σ := fun _ => none) (bs := [])
    (by trivial) ⟨1, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil (.cons (.ptr h) .nil) .nil rfl (not_meets_empty _),
    by simp [resG, Act.start, Temps.start, Temps.setAll, Temps.set], rfl, rfl⟩

/-- **The same call in is not undefined**: `callInUB` needs the slot
parameters' binding of the arguments after the head (`Func.slotArgs`:
none) to fail, and binding no parameter succeeds. -/
theorem callIn_resParam_not_wrong (a : BitVec 64) :
    ¬ Step R [unitRes] EnvSpec.any [] (.wait [] memS) (some (.callIn 32 [.mk 64 a] [] 0 0)) .wrong := by
  intro hs
  cases hs with
  | callInUB _ ht _ hv hnb _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := ht
    have hfn : ∀ u sym fn, funcIn [unitRes] u sym = some fn → fn = resG := by
      intro u sym fn hfn
      unfold funcIn at hfn
      rcases u with _ | u
      · simp only [List.getElem?_cons_zero, unitRes, List.find?] at hfn
        split at hfn <;> cases hfn; rfl
      · simp at hfn
    cases hfn _ _ _ hf
    cases hv with
    | cons _ hv => cases hv with
      | nil => exact hnb ⟨_, _, _, .nil⟩

/-- **The stale-binding sequence from startup**: the environment calls
`g` (`callIn`), whose entry block runs `alloc [0]` (block 3), `dynAlloc
3` (block 4), `free [3]`; the state the execution reaches at the
`alloca` is one `FreshAllocas` quantifies over, and there the memory's
`next`, 5, is not live and no slot's current instance, though slot 3
still names the dead block 4. -/
theorem alloca_fresh_from_startup :
    ∃ tr a m log, Star (ltsWith R [unitStale] EnvSpec.any) (.wait [] memS, []) tr
        (.run [.alloca xp (sz 4)] (.ret none) a [] m, log) ∧
      tr = [cinG] ∧ log = [cinG] ∧ m.next = 5 ∧ a.slots 0 = some 3 ∧ a.slots 3 = some 4 ∧ a.live = [3] ∧
      m.aliveB 4 = false ∧ m.next ∉ a.live ∧ ∀ y, a.slots y ≠ some m.next := by
  have hs := memS_spread
  obtain ⟨a₁, a₂, a₃, m₁, m₂, m₃, h₁, h₂, h₃, ha⟩ : ∃ a₁ a₂ a₃ m₁ m₂ m₃,
      Step R [unitStale] EnvSpec.any [cinG] (.run staleBody (.ret none) (Act.start 0 staleG (fun _ => none) [] []) [] memS)
        none (.run (staleBody.drop 1) (.ret none) a₁ [] m₁) ∧
      Step R [unitStale] EnvSpec.any [cinG] (.run (staleBody.drop 1) (.ret none) a₁ [] m₁)
        none (.run (staleBody.drop 2) (.ret none) a₂ [] m₂) ∧
      Step R [unitStale] EnvSpec.any [cinG] (.run (staleBody.drop 2) (.ret none) a₂ [] m₂)
        none (.run [.alloca xp (sz 4)] (.ret none) a₃ [] m₃) ∧
      m₃.next = 5 ∧ a₃.slots 0 = some 3 ∧ a₃.slots 3 = some 4 ∧ a₃.live = [3] ∧ m₃.aliveB 4 = false ∧
        m₃.next ∉ a₃.live ∧ ∀ y, a₃.slots y ≠ some m₃.next := by
    refine ⟨_, _, _, _, _, _,
      .alloc (.cons rfl ⟨_, consistent_spreadA (hs.alloc (by decide) (by decide) (by decide) _ _ _ _)⟩ .nil),
      .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl
        ⟨_, consistent_spreadA ((hs.alloc (by decide) (by decide) (by decide) _ _ _ _).allocDyn (by decide) _)⟩,
      .free, rfl, rfl, rfl, rfl, by decide, by decide, fun y => ?_⟩
    by_cases h3 : y = 3
    · subst h3; simp only [setSlot]; decide
    · by_cases h0 : y = 0
      · subst h0; simp only [setSlot, h3]; decide
      · simp [setSlot, Act.start, h3, h0]
  exact ⟨_, _, _, _, .step (lstep callIn_stale) (.step (lstep h₁) (.step (lstep h₂) (.step (lstep h₃) (.refl _)))),
    rfl, rfl, ha⟩

/-- `k`, a callback that returns at once. -/
def kFn : Func := { gFn with name := ⟨"k", false⟩ }

/-- The loop of `dynAlloc_fresh_across_call` as `g`, beside `k`. -/
def unitLoopK : Unit := { unitG with syms := [⟨"h", false⟩, ⟨"g", false⟩, ⟨"k", false⟩], funcs := [loopG, kFn] }

/-- The events of the execution below: the call in to `g`, its call of
`h`, the callback to `k` at 48 during it, `k`'s return, `h`'s return. -/
def cinK : Event := .callIn 48 [] [] 0 0
def callH : Event := .extCall "h" [] 0
def retK : Event := .retOut none fun _ => none
def retH : Event := .extRet none []

/-- `memS` with `g`'s VLA (block 3). -/
def memL : Mem := (allocDyn memS 4 (.object true) (dT 4)).1

/-- The blocks of `memL`: exposed ones are shared, each has at most 4
bytes, and no object is shared. -/
theorem memL_blocks (b : BlockId) (blk : C.Block) (hb : memL.blocks b = some blk) :
    (blk.exposed = true → blk.shared = true) ∧ blk.size ≤ 4 ∧ (blk.isObject = true → blk.shared = false) := by
  by_cases h0 : b = 0
  · subst h0; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
  · by_cases h1 : b = 1
    · subst h1; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    · by_cases h2 : b = 2
      · subst h2; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
      · by_cases h3 : b = 3
        · subst h3; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
        · simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty, h0, h1, h2, h3] at hb

/-- No object block of `memL` is shared or exposed, and the shared
blocks (the functions) are too small to hold a pointer: what the
environment can reach is shared already. -/
theorem memL_closed (vs : List Val) (hv : ∀ v ∈ vs, ∀ b, ¬ Mem.ValReach memL v b) : Mem.ExposeClosure vs memL memL := by
  refine .done fun b blk hr hb => ?_
  obtain ⟨-, ⟨blk', hb', he⟩ | ⟨v, hv', hr'⟩ | ⟨b', blk', i, hb', -, -, hi, -⟩⟩ := hr
  · rw [hb] at hb'; cases hb'; exact (memL_blocks b _ hb).1 he
  · exact absurd hr' (hv v hv' b)
  · have := (memL_blocks b' blk' hb').2.1; omega

/-- `memL_closed`, with `memL`'s shared view pushed (a pending external
call's memory). -/
theorem memL_closed_pushView (vs : List Val) (hv : ∀ v ∈ vs, ∀ b, ¬ Mem.ValReach memL.pushView v b) :
    Mem.ExposeClosure vs memL.pushView memL.pushView := by
  refine .done fun b blk hr hb => ?_
  obtain ⟨-, ⟨blk', hb', he⟩ | ⟨v, hv', hr'⟩ | ⟨b', blk', i, hb', -, -, hi, -⟩⟩ := hr
  · rw [hb] at hb'; cases hb'; exact (memL_blocks b _ hb).1 he
  · exact absurd hr' (hv v hv' b)
  · have := (memL_blocks b' blk' hb').2.1; omega

theorem memL_snap : memL.SnapOK fun _ => none := by
  rintro a b blk base ⟨hb, -, ho, hsh, -⟩
  have := ((by
    intro b blk hb
    by_cases h0 : b = 0
    · subst h0; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    · by_cases h1 : b = 1
      · subst h1; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
      · by_cases h2 : b = 2
        · subst h2; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
        · by_cases h3 : b = 3
          · subst h3; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
          · simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty, h0, h1, h2, h3] at hb) :
    ∀ b blk, memL.blocks b = some blk → blk.isObject = true → blk.shared = false) b blk hb ho
  rw [this] at hsh; cases hsh

/-- `memL`'s shared bytes hold no fragment: no object block of it is
shared. -/
theorem memL_resolved : memL.SharedResolved := by
  rintro _ ⟨_, b, blk, _, _, ⟨hb, _, ho, hs, _⟩, _⟩
  have h : blk.isObject = true → blk.shared = false := by
    by_cases h0 : b = 0
    · subst h0; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
    · by_cases h1 : b = 1
      · subst h1; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
      · by_cases h2 : b = 2
        · subst h2; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
        · by_cases h3 : b = 3
          · subst h3; simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; decide
          · simp [memL, allocDyn, memS, shareAt, memGH, Mem.alloc, Mem.update, Mem.empty, h0, h1, h2, h3] at hb
  rw [h ho] at hs; cases hs

/-- The activation of `g` the call in starts, and that of `k`. -/
def actG0 : Act := Act.start 0 loopG (fun _ => none) [] []
def actK0 : Act := Act.start 0 kFn (fun _ => none) [] []

/-- `h`'s pending call, from `g`'s activation `a`, with the history `hist`. -/
def pendH (a : Act) (hist : List Event) : Frame := .pending "h" [] hist none none [.free [3]] (.jump ⟨0, []⟩) a

/-- `k`'s return, as `h`'s history records it. -/
noncomputable def retKRec : Event := .retOut none (C.Snapshot.restrict (fun _ => none) memL.sharedMask)

/-- The steps of the execution below, each at the trace so far. -/
theorem callback_steps :
    ∃ a₁ a₂ m₂ a₃ a₄ m₄,
      Step R [unitLoopK] EnvSpec.any [] (.wait [] memS) (some cinG) (.run loopBody (.jump ⟨0, []⟩) actG0 [] memS) ∧
      Step R [unitLoopK] EnvSpec.any [cinG] (.run loopBody (.jump ⟨0, []⟩) actG0 [] memS) none
        (.run (loopBody.drop 1) (.jump ⟨0, []⟩) a₁ [] memL) ∧
      Step R [unitLoopK] EnvSpec.any [cinG] (.run (loopBody.drop 1) (.jump ⟨0, []⟩) a₁ [] memL) (some callH)
        (.wait [pendH a₁ []] memL.pushView) ∧
      Step R [unitLoopK] EnvSpec.any [cinG, callH] (.wait [pendH a₁ []] memL.pushView) (some cinK)
        (.run [] (.ret none) actK0 [pendH a₁ [cinK]] memL.pushView) ∧
      Step R [unitLoopK] EnvSpec.any [cinG, callH, cinK] (.run [] (.ret none) actK0 [pendH a₁ [cinK]] memL.pushView)
        (some retK) (.wait [pendH a₁ [cinK, retKRec]] memL.pushView.recordRet) ∧
      Step R [unitLoopK] EnvSpec.any [cinG, callH, cinK, retK] (.wait [pendH a₁ [cinK, retKRec]] memL.pushView.recordRet)
        (some retH) (.run [.free [3]] (.jump ⟨0, []⟩) a₁ [] memL.pushView.recordRet.popView) ∧
      Step R [unitLoopK] EnvSpec.any [cinG, callH, cinK, retK, retH] (.run [.free [3]] (.jump ⟨0, []⟩) a₁ [] memL.pushView.recordRet.popView)
        none (.run [] (.jump ⟨0, []⟩) a₂ [] m₂) ∧
      Step R [unitLoopK] EnvSpec.any [cinG, callH, cinK, retK, retH] (.run [] (.jump ⟨0, []⟩) a₂ [] m₂) none
        (.run loopBody (.jump ⟨0, []⟩) a₃ [] m₂) ∧
      Step R [unitLoopK] EnvSpec.any [cinG, callH, cinK, retK, retH] (.run loopBody (.jump ⟨0, []⟩) a₃ [] m₂) none
        (.run (loopBody.drop 1) (.jump ⟨0, []⟩) a₄ [] m₄) ∧
      a₁.slots 3 = some 3 ∧ a₁.live = [3] ∧ a₃.slots 3 = some 3 ∧ a₃.instances [3] = [] ∧ m₂.aliveB 3 = false ∧
      a₄.slots 3 = some 4 ∧ a₄.live = [4] := by
  have hL : SpreadA memL := memS_spread.allocDyn (by decide) _
  refine ⟨_, _, _, _, _, _,
    .callIn (u := 0) (fn := loopG) (m₁ := memS) (m₂ := memS) (vs := []) (σ := fun _ => none) (bs := []) (by trivial)
      ⟨1, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil .nil .nil rfl (not_meets_empty _),
    .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl ⟨_, consistent_spreadA hL⟩,
    .call (.external (p := .blk 0 0 .whole) (b := 0) (vs := []) ?_ rfl ⟨_, rfl⟩ rfl rfl rfl
      (by intro ds hds d hd; simp [unitLoopK, unitG] at hds; subst hds; simp at hd; subst hd; intro; rfl) .nil rfl
      (memL_closed [] (by simp)) (.done memL_resolved)),
    .callIn (u := 0) (fn := kFn) (m₁ := memL.pushView) (m₂ := memL.pushView) (vs := []) (σ := fun _ => none) (bs := []) (by trivial)
      ⟨2, _, "k", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil .nil .nil rfl (not_meets_empty _),
    .retOut (m₃ := memL.pushView) (m₄ := memL.pushView) (fun _ _ _ _ _ h => by cases h) rfl (.plain .void) (memL_closed_pushView [.void] (by simp [Mem.ValReach])) (by exact .done memL_resolved)
      (by exact memL_snap),
    .extRet .nil .void ?_, .free, .jump (blk := loopBlk) ⟨rfl, [], rfl, rfl, rfl⟩,
    .dynAlloc (sz := 4) (d := { id := 3 }) rfl rfl rfl rfl
      ⟨_, consistent_spreadA (((show SpreadA memL.pushView.recordRet.popView from hL.recordRet).freeAll _).allocDyn
        (by decide) _)⟩, ?_⟩
  · decide
  · simp only [C.RetBreach, C.activeCalls, List.foldl, C.ActiveCall.next, cinG, cinK, callH, retK, List.tail]
    exact not_meets_empty _
  · exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩

/-- **A callback while the VLA is live, through `ltsWith`'s trace**: the
environment calls `g`; `dynAlloc 3` binds slot 3 to block 3; `g` calls
`h`, and during that call the environment calls back `k` (the pending
call's history records the call in and `k`'s return), which returns; `h`
returns, and `g` resumes: `free [3]` ends the VLA and the jump reaches
its allocation site again. The trace is the five events, in order.
There the old binding (block 3) has no live instance (`FreshDynAllocs`'s
conclusion), and the next allocation binds slot 3 to a new block, 4. -/
theorem dynAlloc_fresh_across_callback :
    ∃ tr a m log a' m', Star (ltsWith R [unitLoopK] EnvSpec.any) (.wait [] memS, []) tr
        (.run loopBody (.jump ⟨0, []⟩) a [] m, log) ∧
      Step R [unitLoopK] EnvSpec.any log (.run loopBody (.jump ⟨0, []⟩) a [] m) none
        (.run (loopBody.drop 1) (.jump ⟨0, []⟩) a' [] m') ∧
      tr = [cinG, callH, cinK, retK, retH] ∧ log = tr ∧
      a.slots 3 = some 3 ∧ a.instances [3] = [] ∧ m.aliveB 3 = false ∧ a'.slots 3 = some 4 ∧ a'.live = [4] := by
  obtain ⟨a₁, a₂, m₂, a₃, a₄, m₄, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -, -, ha⟩ := callback_steps
  exact ⟨_, _, _, _, _, _, .step (lstep h₀) (.step (lstep h₁) (.step (lstep h₂) (.step (lstep h₃) (.step (lstep h₄)
    (.step (lstep h₅) (.step (lstep h₆) (.step (lstep h₇) (.refl _)))))))), h₈, rfl, rfl, ha⟩

/-! ### A variadic function's offsets are its parameters' (`Bridge.ProgOk.vaFix`) -/

/-- `void g(...)` records the offsets of no parameter, `(0, vaGpEnd, 0)`:
it meets `vaFix`. -/
example : ∀ v, gVa.va = some v → v = fvaFixed gVa.params := by
  intro v h
  simp only [gVa, Option.some.injEq] at h
  subst h; decide

/-- `void g(int, ...)` with the offsets of its `int`, `(8, vaGpEnd, 0)`,
meets it. -/
example : ∀ v, ({ gVaI with va := some (8, C.vaGpEnd, 0) } : Func).va = some v → v = fvaFixed gVaI.params := by
  intro v h
  simp only [Option.some.injEq] at h
  subst h; decide

/-- A hand-built function whose SSE offset is below the INTEGER
registers' bytes (`fp = 32 < vaGpEnd`), so that a vector slot would meet
an INTEGER one, fails `vaFix`; emission's check of the same offsets
refuses the unit (`Backend.X64.EmitTests.unitChecks_vaFixed`). -/
def gVaBad : Func := { gVaI with va := some (8, 32, 0) }

example : ¬ ∀ v, gVaBad.va = some v → v = fvaFixed gVaBad.params :=
  fun h => absurd (h _ rfl) (by decide)

/-- So does every such function: no parameters' offsets have an SSE
offset below `vaGpEnd` (`IR.fvaFixed_fp`). -/
example (fn : Func) (gp fp o : Nat) (hv : fn.va = some (gp, fp, o)) (hfp : fp < C.vaGpEnd) :
    ¬ ∀ v, fn.va = some v → v = fvaFixed fn.params := fun h => by
  have := fvaFixed_fp fn.params
  rw [← h _ hv] at this
  exact absurd this (Nat.not_le.2 hfp)

end VerifiedCC.IR.Cfg.SemTests
