# Atomics: the compiler slice (milestone 9)

Status: **design note for milestone 9's atomics slice** (PLAN.md,
*Milestones* 9: "atomics under the sequential semantics"), written on
2026-12-20 against `main` at `cd3ad8e84`. It fixes the intermediate
forms, the PR sequence and the interim refusals. The C semantics is
merged (#165, `VerifiedCCSpec/C/Atomic.lean`); this note does not change
it. docs/design/CONCURRENCY.md is the design of the whole: its 4.1–4.2
(the sequential rules and their labels), 1.4 (the restrictions and the
intake's refusals), 7.1 (the mapping of each operation to x86-64) and 9
(the concurrency PRs, of which this slice's lowering is a prerequisite
of C7b). This note does not restate them.

## 1. The layering

- **Sequential first.** Every theorem of this slice is the sequential
  one: an atomic operation is one silent step (`Step.atomic`), its order
  changes nothing (`Mem.ALoad`, `Mem.AStore`, `Mem.ARmw` are the
  ordinary read and store, `Mem.LoadV` and `Mem.Store`: an indeterminate
  byte is picked as an ordinary read picks it, and an operation with no
  step for some pick is undefined, `AtomicUBSome.pickedRMW` and the
  others, PR A5-1b).
- **The concurrent mapping anyway.** The lowering emits CONCURRENCY.md
  7.1's instructions (the asm library's `X86Asm.Atomic` building blocks:
  `xchg` for a `seq_cst` store and for an exchange, `lock xadd` for a
  fetch, `mfence` for a `seq_cst` fence), not the cheaper sequential
  code: this is the planned mechanism by which the admitted lock-free
  accesses will interoperate with GCC-compiled code and with other
  threads. That is a claim of milestone 10's theorem, under its premises
  on foreign operations; the sequential theorem does not see the
  difference and makes no such claim.
- **The intake admits only what is lowered** (CONCURRENCY.md 9, C6):
  every other atomic node and type stays refused (`slice.atomic`,
  `slice.type`), and 1.4's refusals hold.

## 2. The intermediate forms

`IR.Instr` has four atomic instructions, shared by `Lc` and `Cfg`:

| instruction | C rule | x86-64 (7.1) |
|---|---|---|
| `aload x p al o k` | `AtomicStep.load`, read as an ordinary `load` of kind `k` reads (`LoadAt`; the lowering's `readKind`, in this order): `fnPtr` (`Chunk.fnPtr`) for a pointer to a function, `char` (`Mem.LoadV`, picking) for another object whose chunk picks, `plain` (`Mem.Load`) for a `_Bool`, whose chunk does not pick | `mov` |
| `astore p v al o` | `AtomicStep.store` | `mov`, or `xchg` for `seq_cst` |
| `armw op x p v al o k` | `AtomicStep.exchange` (`op = xchg`; the old value read as `aload` reads it), `AtomicStep.rmw` (`add`, `sub`, `and`, `or`, `xor`) | `xchg`; `lock xadd` (negated operand for `sub`); `lock and`/`or`/`xor` with the result unused, else the `cmpxchg` loop |
| `afence o` | `AtomicStep.fence` (`atomic_thread_fence`) | nothing, or `mfence` for `seq_cst` |

`AtomicStep.signalFence` (`atomic_signal_fence`) has no form: A5 lowers
it to nothing, at every order (7.1).

Each keeps its order: the sequential rules ignore it, and selection
uses it to choose the machine code. `armw` yields the old
value; the lowering reconstructs a compound assignment's or a GNU
new-value form's result from it (7.1), and the C operation's own
undefined cases (a signed overflow of `+=`, 6.5p5) are the source's,
which the lowering's proof meets there: `ARmwOp.apply` wraps at the
object's width, as the locked instructions do. An atomic access is
undefined on a volatile byte (`NoVolHit`), as an ordinary access governed by
that predicate is (every ordinary access but an entry read, `LoadKind.entry`,
which asks `LoadOk`'s slot condition instead); 1.4's
N1 keeps volatile atomics out of the intake.

Not in these forms, and refused at intake until a later PR of the
sequence adds them: compare-exchange, the read-modify-writes with no
locked instruction (`*=`, `/=`, shifts, a `_Bool` object, a floating
computation type: the `cmpxchg` loop of 7.1), pointer read-modify-writes
other than exchange (scaled `+=`, `++`; deferred beyond this sequence),
and GCC's buffer forms (no source rule yet,
docs/C-SEMANTICS.md, *Buffer and write-back forms*).

## 3. The PRs

Each PR refuses downstream what it does not yet carry, so no compiled
program changes behaviour before A6. On the fragment the intake admits,
nothing is less defined than C17 at any point (decision 72); every
deferred construct (section 2's list, `atomic_flag`, atomic aggregates)
stays outside it through `slice.atomic` or `slice.type`.

A bitwise read-modify-write whose result is used needs 7.1's `cmpxchg`
loop, which A7 supplies: until then selection (A4) takes the locked
instruction only for a dead result and refuses the rest.

| PR | Scope | Trusted | Proof obligations |
|---|---|---|---|
| A1 | the forms of section 2 and their `Lc` and `Cfg` semantics (`InstrStep`), every pass's structural cases; the flat semantics refuses them (`FAct.instr`, so `.wrong`), `Bridge.ProgOk.static` excludes them (`StaticInst`, `OpsStatic`), selection refuses them (`scaleOkB`, the `dyn` fixed rule); this note | no | the cases of the existing pass proofs (linearisation, SSA, the model-only list, the slot and liveness facts) |
| A2 | the flat semantics of the four forms and the bridge's simulation of them; `StaticInst` no longer excludes them | no | `Bridge.instr_sim`'s four cases |
| A3 | `Mx` atomic operations through emission, over `X86Asm.Atomic`'s building blocks | no | the emission simulation, from the blocks' contracts; register allocation and destruction |
| A4 | selection by 7.1's table, but for a used bitwise result (above); `scaleOkB` no longer refuses them | no | the selection simulation |
| A5-1 | lowering, C to `Lc`, of the value-form nodes on scalar `_Atomic` integers and pointers (load, store, exchange, fetch and compound add, sub, and, or, xor, fences), and of `_Atomic` objects (globals, locals, arrays, scalar members, static initialisers); `LowRAt`'s atomic constructors and their inversion; the instruction-level simulation (`AtomSim.lean`) | no | `AtomSim`: each lowered atomic instruction (`aload`, `astore`, `armw`, `afence`) is C's `AtomicStep`, or C's step is undefined (`AtomNoStep`, the memory part of `Step.atomicUB`'s premises); the pure `set`s around an `armw` are the operand's conversion and, for a new-value result, its recomputation (`armwNew_sets`); the typing consumers dismiss the atomic cases (section 4) |
| A5-2 | `Typed`'s `atom` flag: the typing of A5-1's nodes, `Typed.check` kept at `atom := false` | `Typed.lean` | the `atom := false` instances unchanged |
| A5-3 | `NodeOK` and `GR` admit A5-1's nodes (an lvalue object, a value operand); progress through `Step.atomic` and `Step.atomicUB` (`PlugRet`, sequenced like a call), and preservation | no | progress and preservation at `atom := true` |
| A5-4 | the runtime match, heads, decomposition and catch-up of the atomic nodes, from `AtomSim`; totality at `atom := true`; section 4's pins made real; the lowered-code checks (`IOkAt`) once A4 lands; possibly two PRs | no | `Lower.correct` at `atom := true`, with section 4's obligations |
| A6 | the intake's admission of A5's subset, with 1.4's refusals (conversions between `T *` and `_Atomic T *` stay refused: 6.2.5p27 lets the representations differ); the driver profile (`frontendProfile` without `.atomics`); the exit tests, as subsets of the frontend's `atomic_ops.c` within A5's forms (its compare-exchange, buffer-form, aggregate and `atomic_flag` cases wait for A7, A8 and C17-PROFILE.md's PRs; `threads_tls.c` for milestone 10); the tracker's `refcount` demo rewritten to A5's value forms (GCC's `atomic_load` and `atomic_init` macros expand to buffer forms, A8) | `Slice.lean`, `Typed.check` at `atom := true` (`Typed.lean`), the driver | the intake tests |
| A7 | compare-exchange, and the `cmpxchg`-loop read-modify-writes | `Slice.lean` | the loop's simulation (one source step, at the successful `cmpxchg`) |
| A8 | GCC's buffer forms: their source rules, lowering and admission | `Atomic.lean`, `Expr.lean` (`kidsOf`: a buffer node's operands), `Slice.lean` | the new rules' tests, then the lowering |

Status: A1 landed in #1010. A2 gives the flat machine the four forms
(`Cfg.FAct.instr`: an atomic load and store as a load and a store, a
read-modify-write as both in one step, its new word by `ARmwOp.bits`, a
fence as nothing) and proves `Bridge.instr_sim`'s four cases;
`StaticInst` no longer excludes them, and `OpsStatic` is gone.
Selection still refuses them (`scaleOkB`, and `Rules.Legal` until A4).
Where the block IR's rule has no step because `IR.ARmwOp.apply` gives
no new value (an operation other than an exchange at a pointer or
floating IR type, or an old value or operand that is not an integer),
the flat machine still computes its word from the bytes and the operand
it holds: more defined only where the block IR is undefined.

Atomic structures and unions are not in this slice
(docs/design/C17-PROFILE.md section 7, PRs 5 and 5b).

The lowering simulation covers only what `Typed` types, so A5's
simulation needs the trusted `Typed` change of A5-2, as volatile's
needed its `vol` flag (docs/design/VOLATILE.md): A6 is not the only
trusted PR of the sequence.

## 4. A5's pins and obligations

A5-1 lowers the atomic nodes, but `Typed` has no rule for them (before
A5-2). The proofs below need typing facts that atomic nodes do not have,
so they dismiss those cases by a typing contradiction
(`AtomPins.typed_atomic`, or the slice's refusal of an `_Atomic`
subobject). Proofs that establish an atomic case directly (the store's
and fences' cases of `lowR_void`, the signal fence's of `lowR_good` and
`lowR_ok`) are not listed. Each dismissal is labelled
`-- atom: generalised by A5-4`:

| file | theorem | what A5-4 proves there |
|---|---|---|
| `LowRTy.lean` | `lowR_valOkAt`, `lowR_valOkTAt` | the lowered result's type and range |
| `SimVoid.lean` | `lowR_void` | a load's, exchange's and read-modify-write's result is a value (a store's and the fences' are handled) |
| `CatchUp.lean` | `LowRAt.catchUp` | `atomic_signal_fence` (below) |
| `ExprDecomp.lean` | `LowRAt.decomp` | the decomposition of the atomic nodes |
| `EmitFacts.lean` | `lowR_good` | the emitted instructions' facts |
| `LinChecks.lean` | `lowR_ok` | the lowered-code checks, which also need A4's `scaleOkB` |
| `SimStmtInit.lean` | `initStore_init` | the initialisation of an `_Atomic` subobject, at its non-atomic type (`Lower.initStep`) |
| `Stmt.lean` | `succ_initStoreT`, `succ_initStep` | the same initialisation's lowering succeeds (no volatile atomic subobject) |
| `RvalueAt.lean` | `rvalue_ok` (its `node_ok` cases) | the atomic value nodes' lowering succeeds |

The obligations beyond them:

- **An `_Atomic` lvalue never designates a volatile byte** (A5-4). The
  lowered `aload`, `astore` and `armw` are undefined on a volatile byte
  (`NoVolHit`), but C's `AtomicStep` does not judge an object defined
  `volatile` through an `_Atomic` lvalue that is not (`AtomicUBSome`,
  its object operand). So the simulation needs the invariant, from
  1.4's refusals (no volatile atomic, no conversion between `T *` and
  `_Atomic T *`) and the designation invariant. If it needs a trusted
  refusal or premise, that is a coordinator decision before A5-4.
- **Enumerated atomic objects** (A5-4's prerequisite): `Typed.atomTyOf`
  refuses an `_Atomic` enumerated object, and the read-modify-write arm
  an enumerated computation type, at `atom := true` (A5-2,
  `atom_enum_refused`). `C.chunkOf` has no chunk for an `_Atomic`
  enumerated type either, so C has no atomic access of one. Admitting
  them, with tests, comes before A5-4 lifts the intake refusal.
- **Register-like atomic locals** (#1554): `Expr.addrTaken` does not
  mark the destination of a direct atomic assignment, so an `_Atomic`
  local can stay register-like and its reads not pick; fixed before
  A5-4 lifts the intake refusal.
- **`atomic_signal_fence`** emits no code (`LowRAt.asfence`), so C's
  `Step.atomic` of it is a step with no lowered counterpart: A5-4's
  catch-up takes it, as a silent C-only step.
- **The typing facts of a read-modify-write** (A5-2's rule, for A5-3 and
  A5-4): `AtomSim.armw_rmw_sim` takes as premises that the conversions
  into and out of the computation type are integer conversions
  (`IntConv`) and that the computation type is no `_Bool`, as
  `Typed.compoundConv` gives a compound assignment's. The lowering
  itself checks the rest: the object no `_Bool`, the computation type at
  least as wide as the object's (`Lower.rvalueNode`, which makes the
  wrapped locked operation C's, `AtomSim.armw_apply`).
