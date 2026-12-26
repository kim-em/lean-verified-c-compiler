# Atomics: the compiler slice (milestone 9)

Status: **design note for milestone 9's atomics slice** (PLAN.md,
*Milestones* 9: "atomics under the sequential semantics"), written on
2026-12-20 against `main` at `cd3ad8e84`. It fixes the intermediate
forms, the PR sequence and the interim refusals. The C semantics is
merged (#165, `VerifiedCCSpec/C/Atomic.lean`); this note did not change
it when written (A5-1b and A5-1c-i, below, have since changed its rules). docs/design/CONCURRENCY.md is the design of the whole: its 4.1–4.2
(the sequential rules and their labels), 1.4 (the restrictions and the
intake's refusals), 7.1 (the mapping of each operation to x86-64) and 9
(the concurrency PRs, of which this slice's lowering is a prerequisite
of C7b). This note does not restate them.

## 1. The layering

- **Sequential first.** Every theorem of this slice is the sequential
  one: an atomic operation is one step, silent (`Step.atomic`) unless
  its access is volatile (`Step.atomicVol`: through a volatile lvalue,
  or hitting a volatile bit, A5-1c), its order
  changes nothing (`Mem.ALoad`, `Mem.AStore`, `Mem.ARmw` are the
  ordinary read and store, `Mem.LoadV` and `Mem.Store`: an indeterminate
  byte is picked as an ordinary read picks it, and an operation with no
  step for some pick is undefined, `AtomicUBSome.pickedRMW` and the
  others, PR A5-1b).
- **The concurrent mapping anyway.** The lowering emits CONCURRENCY.md
  7.1's instructions (the asm library's `X86Asm.Atomic` building blocks:
  `xchg` for a `seq_cst` store and for an exchange, `lock xadd` for an
  add or sub fetch, `lock and`/`or`/`xor` for a bitwise one whose result
  is discarded (A4d), `mfence` for a `seq_cst` fence), not the cheaper sequential
  code: this is the planned mechanism by which the admitted lock-free
  accesses will interoperate with GCC-compiled code and with other
  threads. That is a claim of milestone 10's theorem, under its premises
  on foreign operations; the sequential theorem does not see the
  difference and makes no such claim.
- **The intake admits only what is lowered** (CONCURRENCY.md 9, C6):
  every other atomic node and type stays refused (`slice.atomic`,
  `slice.type`), and 1.4's refusals hold.

## 2. The intermediate forms

`IR.Instr` has five atomic instructions, shared by `Lc` and `Cfg`:

| instruction | C rule | x86-64 (7.1) |
|---|---|---|
| `aload x p al o k` | `AtomicStep.load`, read as an ordinary `load` of kind `k` reads (`LoadAt`; the lowering's `readKind`, in this order): `fnPtr` (`Chunk.fnPtr`) for a pointer to a function, `char` (`Mem.LoadV`, picking) for another object whose chunk picks, `plain` (`Mem.Load`) for a `_Bool`, whose chunk does not pick | `mov` |
| `astore p v al o` | `AtomicStep.store` | `mov`, or `xchg` for `seq_cst` |
| `armw op x p v al o k` | `AtomicStep.exchange` (`op = xchg`; the old value read as `aload` reads it), `AtomicStep.rmw` (`add`, `sub`, `and`, `or`, `xor`) | `xchg`; `lock xadd` (negated operand for `sub`); `lock and`/`or`/`xor` with the result unused, else the `cmpxchg` loop |
| `afence o` | `AtomicStep.fence` (`atomic_thread_fence`) | nothing, or `mfence` for `seq_cst` |
| `asfence o` | `AtomicStep.signalFence` (`atomic_signal_fence`) | nothing: selection drops it |

`atomic_signal_fence` is lowered to an `Lc` no-op fence, `asfence`, at
every order, which selection drops: no machine instruction (7.1), and
its flat step is matched by no `Mx` step, as a weak `afence`'s
(`Proof.Select.stut_asfence`). It is an atomic operation
(`Instr.isAtomic`), which selection's premise accepts since A4. It has code so that the simulation can
take C's `Step.atomic` of it at a decomposition head, as for the other
atomic operations, rather than inside a catch-up: A5-4a gives the
instruction and its step (`AtomSim.asfence_sim`), A5-4b the head's case
of the decomposition.

Each keeps its order: the sequential rules ignore it, and selection
uses a store's and a fence's to choose the machine code (a
read-modify-write is locked at every order). `armw` yields the old
value; the lowering reconstructs a compound assignment's or a GNU
new-value form's result from it (7.1), and the C operation's own
undefined cases (a signed overflow of `+=`, 6.5p5) are the source's,
which the lowering's proof meets there: `ARmwOp.apply` wraps at the
object's width, as the locked instructions do. An atomic access is
undefined on a volatile byte (`NoVolHit`), as an ordinary access governed by
that predicate is (every ordinary access but an entry read, `LoadKind.entry`,
which asks `LoadOk`'s slot condition instead), until A5-1c-ii gives
it C's volatile event (`AtomicAcc.VolHit`, section 5); 1.4's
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
loop, which A7 supplies. A4 refused every bitwise read-modify-write
(`and`, `or`, `xor`), whether or not its old value is used: its
simulation relation asked the destination's register to hold the flat
old value (`RegsOn`), which the locked instruction, with no destination,
does not write. Since A4d a bitwise one whose destination is write-only
in its function (`Select.wonlyB`: nothing reads it, and only such
read-modify-writes write it; the lowering's fresh destination of a
discarded fetch, such as `atomic_fetch_or(p, 1);`) is selected as
`alock`, and the relation leaves that destination out (`selTemps`,
A4d-1); `Select.scaleOkB` refuses the others, whose typed destination
is read, bound as a block parameter or written by another instruction,
until the loop is selected. Discarding a C result is not always enough:
a discarded fetch's destination is write-only, but a discarded compound
assignment or new-value builtin (`x &= 3;`, `__atomic_and_fetch`) still
reads the old value in the instructions that compute the new one, so it
stays refused. An add or sub is always `axadd`, used or
not. This is a completeness limit with no change to any guarantee (the
intake refuses atomics until A6). Totality and the pass contracts carry
the strict per-instruction form of the check (`Select.ShapeExtraI`,
refusing every bitwise one) until totality admits atomic programs, when
proofs that the passes keep `wonlyB` replace it.

| PR | Scope | Trusted | Proof obligations |
|---|---|---|---|
| A1 | the forms of section 2 and their `Lc` and `Cfg` semantics (`InstrStep`), every pass's structural cases; the flat semantics refuses them (`FAct.instr`, so `.wrong`), `Bridge.ProgOk.static` excludes them (`StaticInst`, `OpsStatic`), selection refuses them (`scaleOkB`, the `dyn` fixed rule); this note | no | the cases of the existing pass proofs (linearisation, SSA, the model-only list, the slot and liveness facts) |
| A2 | the flat semantics of the four forms and the bridge's simulation of them; `StaticInst` no longer excludes them | no | `Bridge.instr_sim`'s four cases |
| A3-i | the `Mx` atomic forms (section 4) and their semantics (`exec`), their registers (`uses`, `defs`, renaming), allocation and destruction, slots and symbols; `emit` refuses them (`Emit.NoAtomForms`) and no rule's code contains one (`Mx.Instr.straight`) | no | the cases of allocation's and selection's generic proofs; the interim condition through allocation, destruction and selection |
| A3-ii | `Mx` atomic operations through emission: `mov`'s sequence for `aload`, `X86Asm.Atomic`'s directives, emitted literally, for the others; removes A3-i's interim refusals (section 4) | no | the emission simulation, by Proof/Emit's own stepping lemmas (Proof/Emit/SeqAtomic.lean; `simAt_atomMem` and the forms' cases in Proof/Emit/SimMem.lean); encodability |
| A4 | selection by 7.1's table, with two deviations: a bitwise read-modify-write, used or dead, is refused (above), and an add or sub whose result is unused is `axadd`, not 7.1's `lock add`/`sub` (no `alock`); `scaleOkB` no longer refuses the others (A5-1c-iii-a must have lifted the bridge's interim `StaticInst` refusal first, and A5-1c-iii-b given `Mx` the hit's event: until then a selected atomic load of a marked byte checks `ordReserved` and goes wrong where the flat machine makes the event); by fixed rules, as the volatile accesses, since A5-1c-iii-b made the atomic accesses non-`straight` (`Rules.aloadRule`, `astoreRule`, `armwRule`, `afenceRule`; a fence weaker than `seq_cst` has no code); and, as the third volatile flip's F3 did for the flat machine (`Cfg.volAllB`), `Mx`'s hit bytes gain the live frames' volatile slot bytes: `Mx.volByte` is `FlatLayout.volB` with `Act.volSlotB` and `stkVolB` (`Bridge.slotVolB`, from the slot type tables `Mx.Func.tables`, which selection keeps), while `Mx.ordReserved` keeps the static bytes only, so that the entry read of a volatile parameter stays defined; `volByte_ord` and `exec_wrong_of_atomHit` go, and `Step.exec` asks no hit instead (for stuttering, entry and non-atomic instruction code `Select.NoAtom` supplies it; for the atomic instruction itself the flat and `Mx` hits agree, `Select.volByte_eq`) | no | the selection simulation (`Select.item_atom`, Proof/Select/Atom.lean: the ordinary access by `exec`, a hit by `aexec` with its event, at the same bytes as the flat machine's, `Select.volByte_eq`; the weak fence's erasure in `itemOK`); `SemTestsAtomics.frame_slot_hit_only_step` |
| A5-1 | lowering, C to `Lc`, of the value-form nodes on scalar `_Atomic` integers and pointers (load, store, exchange, fetch and compound add, sub, and, or, xor, fences), and of `_Atomic` objects (globals, locals, arrays, scalar members, static initialisers); `LowRAt`'s atomic constructors and their inversion; the instruction-level simulation (`AtomSim.lean`) | no | `AtomSim`: each lowered atomic instruction (`aload`, `astore`, `armw`, `afence`) is C's `AtomicStep`, or C's step is undefined (`AtomNoStep`, the memory part of `Step.atomicUB`'s premises); the pure `set`s around an `armw` are the operand's conversion and, for a new-value result, its recomputation (`armwNew_sets`); the typing consumers dismiss the atomic cases (section 5) |
| A5-1c-i | C: an atomic access through a non-volatile lvalue whose bytes hit a volatile bit (`AtomicAcc.VolHit`, the raw `Block.VolBits`) is a volatile atomic access with one event (`AtomicVolStep`'s `hit` rules, with `HitEv`'s event: a load `vol false`, a store `vol true`, an exchange, read-modify-write and successful compare-exchange `volRMW old new`, a failed one `volRMW old old`); `Step.atomic` excludes a hit; a hit outcome with no event is undefined, judged per outcome (`Step.atomicHitUB`); the target matches `volRMW` to one instruction's read and write of one span (`Abi.AccsMatch.rmw`; a `cmpxchg` loop is A7's); a more-defined row (docs/C-SEMANTICS.md, *Atomics*, *Hits*) | `Step.lean`, `Atomic.lean`, `Abi.lean`, C-SEMANTICS, TARGET-SEMANTICS, TRUST | the cases of the existing proofs; `SemTestsAtomicHit`, `AbiTests`' `rmw` cases |
| A5-1c-ii | `Lc` and `Cfg`: `aload`, `astore` and `armw` on a volatile bit (`¬ NoVolHit`) are judged by a separate `AtomVolInstrStep` (`Reveal` and `VolVal` as `vload`/`vstore`; `Cfg.Step.atomVol`, `Lc.Step.atomVol`), which makes the event when the access, reveal and values succeed: a hit alone is no longer undefined (`opUB` and `instrUB` ask that neither the ordinary nor the event rule steps); interim, the bridge's `StaticInst` refuses `aload`, `astore` and `armw` (as it refuses `dynAlloc` and `alloca`), since the flat machine does not yet make the event: a completeness limit only, while selection refuses every atomic operation (`scaleOkB`, until A4) | no | the `atomVol` cases of the IR invariants and of each pass's simulation (Linearise, Opt, Ssa, Prune, Lower; Lower's own-code facts ask `isAtomic = false`, which its non-atomic heads meet); the C-to-`Lc` hit correspondence is A5-4's |
| A5-1c-iii-a | (As landed, with the static volatile bytes only; historical since the third volatile flip's F3, see the end of this cell.) `Flat` and the bridge: an `aload`, `astore` or `armw` whose access touches a byte of `FlatLayout.volB` (`FAct.atomHit`; the static objects' volatile ranges only) makes the event (`FStep.atomVol`, `FAct.avinstr`, under `accReserved`, as `vexec`), or goes wrong (`atomVolWrong`); the bridge matches `Cfg`'s hit both ways under `MemInv`, for an access resolved to a live object and in bounds of it: an ordinary `Cfg` step of it has no flat hit, by `VolAt` (`instr_atomHit`), and a `Cfg` hit step has one, by the new `VolCover` (`FrameInv.cover`: every volatile bit of a live object is at a byte of `volB`; `atomVol_atomHit`), kept by every step: a static object's by `StartBlock.cover` (`Main.vols_cover`), the environment's new blocks have no declared type, and no slot has a volatile bit (`ProgOk.slotNoVol`, a proof about the pipeline, `Main.slotNoVol_of_pipeline`, not a check the compiler runs); **exit criterion**: lifts A5-1c-ii's interim `StaticInst` refusal of `aload`, `astore` and `armw`, with `Proof/Select/OkTests`' atomic pins (`aloadOnly`, `astoreOnly`, `armwOnly`) back to accepted, so A4 does not meet it; the frames' volatile slot bytes were left to the third volatile flip (docs/design/VOLATILE.md). Since its F3, `FlatLayout.volB` stays static and the live frames' exact volatile slot bytes (`Bridge.slotVolB`, `Cfg.frameVolB`) join it in `Cfg.volAllB`, which `FAct.atomHit` and `Cfg.ordReserved` use; the `.entry` read is checked against `Cfg.entryReserved` (`accReserved` and `volB`); `FrameInv.cover` is `VolCoverStk`, from which `Bridge/FrameVol.lean` derives `VolCover` and `VolAt` at `volAllB`, so the bridge no longer uses `ProgOk.slotNoVol`, which F4 deletes with its proof (`Main.slotNoVol_of_pipeline`) and `OkTests.volSlot_not_progOk`, as it admits volatile automatic objects; A5-1c-iii-b gave `Mx` the static hit, and A4 the frames' bytes (`Mx.volByte`) | no | the bridge's atomic cases, both directions (`avol_instr_sim`; as landed a flat hit was `touches volB`, `NoVolHit` its negation; since F3 it is at `Cfg.volAllB`); `vols_cover`; `FlatTests`' atomic hit, no-hit and wrong pins; `FrameVolTests` |
| A5-1c-iii-b | `Mx` and emission: an atomic `Mx` form (all but `afence`) whose access touches a byte of `Mx.volByte` (`Mx.atomHit`; at iii-b `FlatLayout.volB`, the static objects' ranges, as `Flat` then had it; A4 adds the frames' slot bytes) makes the event (`Mx.Step.atomVol`, `Mx.aexec`, under `accReserved`, as `vexec`), or goes wrong (`atomVolWrong`); `Step.execWrong` excludes a hit, whose ordinary `exec` went wrong at iii-b (`exec_wrong_of_atomHit`; since A4 a frame-only hit's `exec` may succeed, `Step.exec` asks no hit, and that lemma is gone); so the atomic accesses are no longer `Mx.Instr.straight` (no rule's code, run by `exec`, may contain one); emission matches the access instruction's step, `loadAt`'s `movzx` or `mov` (a load), `mov` (a relaxed or release store), `xchg` (a store of any other order, of C's store orders `seq_cst`; an exchange), `lock xadd` or `lock op`, to the event through `AccsMatch.vol`, `xchg` and `rmw`, and an access with a result continues immediately after its access, as a volatile load (`ContAcc`); the third volatile flip's frame bytes reach `Mx.volByte` at A4 (only it: `Mx.ordReserved` stays static-only, and `volByte_ord` is gone) | no | the hit cases of allocation, destruction and selection's generic proofs; the emission simulation (Proof/Emit/SimAtomHit.lean, `simAt_instr_bodyM`); `SemTestsAtomics`' hit, miss, last-byte and wrong pins |
| A5-2 | `Typed`'s `atom` flag: the typing of A5-1's nodes, `Typed.check` kept at `atom := false` | `Typed.lean` | the `atom := false` instances unchanged |
| A5-3 | `NodeOK` and `GR` admit A5-1's nodes (`AtomKids`: a load's lvalue object; a store's, exchange's and read-modify-write's lvalue object and value operand; a fence's none); progress through `Step.atomic` and `Step.atomicVol` (an access through a volatile lvalue or one that hits a volatile bit; `PlugRet`, sequenced like a call), `Step.atomicUB`, `Step.atomicVolUB`, and `Step.atomicHitUB` for a hit outcome with no event, and preservation | `Scoped.lean` (`scN` checks the atomic operations' operands; the slice refuses them, so no accepted program changes) | progress and preservation at `atom := true` (the invariant's flag `Flags.am`; at `vla := true` `Typed.func` types a body at `atom := false`, `UnitsAt.vlaVo`) |
| A5-4 | the runtime match, heads, decomposition and catch-up of the atomic nodes, from `AtomSim`; totality at `atom := true`; section 5's pins made real; the lowered-code checks (`IOkAt`) once A4 lands, at `atom := true` for every lowered node, under A6's intake premise that no bitwise read-modify-write reaches lowering (`scaleOkI`, the strict form totality carries, refuses `armw and`/`or`/`xor`); four PRs (A5-4a, A5-4b-i, A5-4b-ii-a, A5-4b-ii-b; section 5) | no | the internal simulation (`correctAt`) and totality at any `am`, with section 5's obligations; the public `Lower.correct` stays at `atom := false` until A6 |
| A6 | the intake's admission of A5's subset, with 1.4's refusals (conversions between `T *` and `_Atomic T *` stay refused: 6.2.5p27 lets the representations differ); the driver profile (`frontendProfile` without `.atomics`); the public `Lower.correct` at `atom := true`; the exit tests, as subsets of the frontend's `atomic_ops.c` within A5's forms (its compare-exchange, buffer-form, aggregate and `atomic_flag` cases wait for A7, A8 and C17-PROFILE.md's PRs; `threads_tls.c` for milestone 10); separately constructed end-to-end regressions, deferred from A5-4b, each asserting its source constructor or event: an atomic hit during a callback (its event once in the trace and the innermost history), the atomic failure routes (a store to read-only storage, a hit with no encodable event value, signed read-modify-write overflow), conflict and catch-up precedence (`i++` in both operands against two reads), a fence inside an enclosing expression, and an atomic argument of a call; the tracker's `refcount` demo rewritten to A5's value forms (GCC's `atomic_load` and `atomic_init` macros expand to buffer forms, A8); the intake refuses the atomic bitwise read-modify-writes, dead or used (`&=`, `\|=`, `^=` on an `_Atomic` object and the `atomic_fetch_and`/`or`/`xor` calls, and any other frontend spelling of the normalized bitwise read-modify-write, e.g. GNU `__atomic_and_fetch`), so they are outside A6's admitted subset and its exit tests (the frontend's `atomic_ops.c` has all three fetches), which is A5-4's premise for `lowR_ok`; a docs/COMPLETENESS.md row for that refusal, until A7 lifts it | `Slice.lean`, `Typed.check` at `atom := true` (`Typed.lean`), the driver | the intake tests |
| A7 | compare-exchange, and the `cmpxchg`-loop read-modify-writes, which include the bitwise ones whose destination is not write-only (A4d selects the write-only ones as `alock`) | `Slice.lean` | the loop's simulation (one source step, at the successful `cmpxchg`); the loop's code also reads the object first (its load), and how a volatile hit of that first read matches the source is open (ledger 233), so until then emission refuses `Mx.Instr.aloop` (`Emit.NoDynForms`) and only the access that touches no volatile byte is simulated (`Proof.Emit.simAt_aloop`) |
| A8 | GCC's buffer forms: their source rules, lowering and admission | `Atomic.lean`, `Expr.lean` (`kidsOf`: a buffer node's operands), `Slice.lean` | the new rules' tests, then the lowering |

A5-1c-i and A5-1c-ii land before A5-4, whose simulation then takes a hit
on both sides instead of the obligation that an `_Atomic` lvalue never
designates a volatile byte; A5-1c-iii (both parts) lands before A6.

Status: A1 landed in #1010. A2 gives the flat machine the four forms
(`Cfg.FAct.instr`: an atomic load and store as a load and a store, a
read-modify-write as both in one step, its new word by `ARmwOp.bits`, a
fence as nothing) and proves `Bridge.instr_sim`'s four cases;
`StaticInst` no longer excludes them, and `OpsStatic` is gone.
Selection refused them (`scaleOkB`) until A4, which selects them by fixed
rules (no table rule, `Rules.Legal`, takes one), but for the bitwise
read-modify-writes, which A4d selects where their destination is
write-only (`Select.wonlyB`).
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

## 4. The `Mx` forms (PRs A3-i and A3-ii)

`Mx` has six atomic instructions. Each but `afence` reads its operands
(every register, the address's included) and makes one access of exactly
`w.bytes` bytes of its object; `aload`, `axchg` and `axadd` then write
their destination (`astore` and `alock` have none, `afence` neither
access nor destination). Under the sequential semantics each is an
ordinary access, silent, run by `exec`, unless its access touches a
volatile byte (`Mx.atomHit`, A5-1c-iii-b): then it is a volatile access,
with one event when its access succeeds (`Mx.Step.atomVol`), silently
wrong when it fails (`Mx.Step.atomVolWrong`). The source operand is a
register (`xchg` and `xadd` need one).

| `Mx` | meaning | A4 selects it for | code (A3-ii; `X86Asm.Atomic`) |
|---|---|---|---|
| `aload w dst a` | `mov`'s from memory | `aload` | `mov`'s sequence (`loadAt`: `movzx` at 8 and 16 bits, `mov` at 32 and 64) |
| `astore w o a src` | `store`'s; `o` chooses only the code | `astore` | `storeProg`: `mov` for relaxed and release, else `xchg` |
| `axchg w dst a src` | with `src`'s value and the old word read first: `*a := src`, then `dst :=` the old word, zero-extended | `armw xchg` | `exchangeProg` (`xchg`) |
| `axadd sub w dst a src` | with `src`'s value `y` and the old word `old` read first: `*a := old ± y`, wrapping, then `dst := old`, zero-extended | `armw add`/`sub`, the old value used or not | `fetchAddProg` (`lock xadd`) / `fetchSubProg` (`neg`, then `lock xadd`) |
| `alock op w a src` | `*a := *a op src`, wrapping, no result | `armw and`/`or`/`xor` whose destination is write-only (`Select.wonlyB`; A4d) | `rmwProg` (`lock op`) |
| `afence` | nothing | `afence seq_cst` | `fenceProg .seqCst` (`mfence`) |

- **A bitwise read-modify-write only with a write-only destination.**
  `armw and`/`or`/`xor` whose destination is write-only (`Select.wonlyB`)
  is `alock` since A4d; one whose old value may be read needs 7.1's
  `cmpxchg` loop and is refused until A7, which adds the loop
  (section 3).
- **Weaker fences have no code.** A fence of order consume (an acquire
  fence, C17 7.17.4.1p2), acquire, release or acq_rel (or relaxed) needs no instruction on x86-64: under x86-TSO
  plain loads are acquire loads and plain stores release stores, and only
  a store followed by a load needs a barrier, which a `seq_cst` fence's
  `mfence` gives (7.1; `X86Asm.Atomic.fenceProg`). So A4 selects no `Mx`
  code for one, and `afence` is always `mfence` (which also keeps every
  `Mx` instruction's code nonempty, as the body-step lemmas need).
- **`aload` is `mov`'s sequence**, not `X86Asm.Atomic.loadIns` (a
  merging 8- or 16-bit `mov`): both are one load of exactly `w` bytes,
  which is what the sequential theorem needs, and the proved path is
  reused. The threads milestone (10) must recheck that an atomic load is
  one access of its width at its alignment, as it must for every atomic
  access.
- **The proof is a port, not the blocks' contracts.** `X86Asm.Atomic`'s
  contracts (`X86Asm.Atomic.Spec`) are `FragmentSpec`s over the asm
  library's own step relation, on a standalone executable with
  separation-logic cells; emission's simulation is over
  `VerifiedCCSpec/Target/X64` (the image's permissions, faults and data
  accesses), and nothing bridges them. As for the floats' unsigned
  conversions (docs/design/FLOATS.md, section 9), A3-ii emits the blocks'
  directives it uses (all but `aload`'s, above) literally and proves them
  with Proof/Emit's own stepping lemmas. The contracts stay in the asm library, unused by this proof.
- **Selection's choice.** A3-ii made the forms `straight`, so rules
  could produce them, through `exec`; A5-1c-iii-b made the accesses
  non-`straight` again (a hit has an event, which `exec` does not make),
  so A4 selects them by fixed rules, as the volatile accesses: a load's
  address (`Rules.aloadRule`), or a store's or read-modify-write's
  address and then its value in a register (`astoreRule`, `armwRule`),
  then the one `Mx` instruction. `afence` stays
  `straight`; its fixed rule (`Rules.afenceRule`) emits it at `seq_cst`
  only.

**A3-i's interim refusals, which A3-ii removed** (each was marked
`-- atom: removed by A3-ii` in the code):
- `Emit.NoAtomForms`, `Emit.noAtomForms`, `Emit.noAtomForms_iff` and its
  `Decidable` instance, and `emit`'s branch on it (Backend/X64/Emit.lean),
  with the extra case split in the proofs that unfold `emit`
  (`emit_passes`, `emit_ok_iff`, `emit_ok_eq`, `emit_tag`, `emit_writable`, `emit_vols_eq`, the text sections' stack
  probes in StackClash.lean, `emit_fields` in Main/Links.lean);
- the theorem `emit_noAtomForms` (Proof/Emit/Total.lean), which projects
  `emit_ok_iff`'s conjunct;
- the completeness census's row 5d (docs/COMPLETENESS.md; VLA's
  `Emit.NoDynForms` is row 5c) and the
  census check's `noAtomForms` guard (tests/run.sh);
- the `Emit.NoAtomForms` premise of `Emit.total_of_spec`, `Emit.total`
  and `Emit.total'`, and its discharge in `Main.total_intake`
  (`noAtomForms_of_lower`, `noAtomForms_prepare`);
- `Placed.noAtom` and its proof in `placed_link`, which
  `simAt_instr_bodyM` uses to dismiss the atomic cases;
- the atomic cases of `NotCall` and `MCall` (TotalSource.lean) and
  `MCall.not_atomic`, and `vaArgCode_notAtomic`, which dismisses the
  atomic cases of `va_arg`'s selected code;
- `Mx.Instr.straight`'s atomic case (false);
- the empty code of the atomic forms in `SCtx.instr` and the
  corresponding cases of `allI_instr`, `instr_ok` (TotalText),
  `enc_instr` and `instr_probed`;
- the interim section of `Backend/X64/Mx/SemTestsAtomics.lean`, now
  tests of the code.

## 5. A5's pins and obligations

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
| `CatchUp.lean` | `LowRAt.catchUp` | none left: every atomic node the slice lowers has code (`atomic_signal_fence` its `asfence`, below; compare-exchange is not lowered), and a catch-up covers only operands whose remaining lowered code is empty |
| `ExprDecomp.lean` | `LowRAt.decomp` | the decomposition of the atomic nodes |
| `EmitFacts.lean` | `lowR_good` | the emitted instructions' facts |
| `LinChecks.lean` | `lowR_ok` | the lowered-code checks (`scaleOkI`, the strict form of `scaleOkB` that totality carries, accepts the atomic operations since A4, but for a bitwise `armw`, which an atomic `x &= 3` lowers to): they hold at `atom := true` for every lowered node under A6's intake refusal of the bitwise read-modify-writes, a premise of the proof; A7 lifts both |
| `Stmt.lean` | `succ_initStoreT`, `succ_initStep` | the lowering of an explicit initialisation of an `_Atomic` subobject succeeds (no volatile atomic destination) |
| `RvalueAt.lean` | `rvalue_ok` (its `node_ok` cases) | the atomic value nodes' lowering succeeds |

A5-4 lands as four PRs: A5-4a, A5-4b-i, A5-4b-ii-a and A5-4b-ii-b. A5-4a threads the flags `F` (with `am`) through the
decomposition (`DecompAt`, `DRAt`, `DLAt`, `DCAt`), the catch-up and the
source invariants (`TInvAt`, `ObjPos`, `FunBlocks`, `ExpAddr`, the
designations), and lowers `atomic_signal_fence` to `asfence` (below).
A5-4b-i takes the atomic decomposition heads
(`LowRAt.decomp`'s atomic cases; `OwnAt.aload` .. `OwnAt.asfence`, and
a read-modify-write's mid-states `armwOldArm`, `armwNewArm` and
`MRAt.valSets`) and their steps (`AtomStep.exprCode_atomStep`, from
`AtomSim` and `AtomHitSim`). That drops `am = false` from the
decomposition (`ExprDecomp`, `InvAt.decomp`, `exprCode_step`) and from
the expression facts built on it (`exprMatch_step_of`, `exprMatch_step`,
`exprMatch_step_all`, `callSearch`, `exprMatch_call`, the record
`exprFactsAt`, and the parts `StepPartsAt`, `MidStepAt`, `MidEnterAt`).
A5-4b-ii-a takes the initialisation of an `_Atomic` subobject
(`initStore_init`): its initialiser is matched at the subobject's
non-atomic view (`Typed.atomBase`; `StartAt.init`, `FullRAt.init`), and
C's `initV` writes at the atomic type's chunk, its base's, at the atomic
type's alignment (`ExprInit.accessOf_initTyA`); `Typed.atomVolInit` and
`Lower.initStep` exclude a volatile atomic destination, volatility
inherited from an enclosing object included (C itself initialises one
by `initVol`). That
drops `am = false` from the statement assembly (`init_case`,
`stmt_reach`, `stmtFacts_stmt`, `stmtFacts_stmt_of_call`) and from
`stmtAt_reach`, `msAt_reach`, `bsimAt`, `refinesAt` and `correctAt`,
which now hold at any `am`. The abstract interfaces (`ExprFactsAt fl am`, `CallSearchAt fl am`,
`exprMatch_call_of`) and the postlude's decomposition (`sePost_decomp`)
hold at any `am` too. The intake still refuses atomics, so the top-level
`am` stays `false` and the tracked top-level statements are unchanged.
A5-4b-ii-b takes totality at `am`: the lowering succeeds on the typed
atomic nodes and initialisations (`Stmt.lean`'s `succ_initStoreT`,
`succ_initStep` and the statement and function lemmas above them), and
the lowered-code checks (`lowR_ok`) at `am`, under the intake's refusal
of the bitwise read-modify-writes (A6's row of section 3).

At an atomic head the target's step is matched by C's atomic
transition, not a redex step (`C.Step.atomic` fills its result in by
`PlugRet`): silently where the access hits no volatile bit, or with the
event where it hits one (`Step.atomicVol`). Or C's operation is
undefined (`Step.atomicUB`, `atomicHitUB`, `atomicUBSome`), and that can
follow the target's success as well as its failure: a `_Bool` object
holding byte 2, a signed compound assignment that overflows (the
target's `armw` wraps), or a hit whose volatile
value is indeterminate (`VolVal.indet`). In the catch-up before the
operation, or around it, C may also go wrong silently on conflicting
accesses. A read-modify-write converts its operand to
the object's type (a `set`) before its `armw`: that step is a stutter
of C, whose operands are caught up (`armwOldArm`, `armwNewArm`), or,
where the conversion has no step (an operand that is no integer), C's
operation has no step either (`Step.atomicUB`). An operate-then-fetch
read-modify-write computes its new value after the `armw`, by `set`s
(`MRAt.valSets`, `SetsTo`). C obtains that new value in its atomic
transition, and the target's later `set`s reconstruct it.

The obligations beyond them:

- **An atomic access that hits a volatile bit** (A5-1c, ruled option
  a3). C makes it a volatile atomic access with one event
  (`AtomicAcc.VolHit`, A5-1c-i), and the lowered `aload`, `astore` and
  `armw` make the same event there (A5-1c-ii), so A5-4's simulation
  splits on the hit, the raw `Block.VolBits` of the accessed bytes on
  both sides, and needs no designation invariant. The event's operands
  must agree too: the address, the revealed base plus the offset on both
  sides, and the values read and written, as ABI values (`VolAbi` in C,
  `VolVal` in `Lc`), from the same bytes; an outcome with no event is
  `Step.atomicHitUB` in C and undefined in `Lc` alike. Order: A5-1c-i and
  A5-1c-ii before A5-4, A5-1c-iii (`Flat` and `Mx`; each frame's
  volatile slot ranges with the third volatile flip) before A6.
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
- **`atomic_signal_fence`** is lowered to an `Lc` no-op fence,
  `asfence` (`LowRAt.asfence`), which selection drops: no machine
  instruction. So C's `Step.atomic` of it is to be matched by
  `asfence`'s step (`AtomSim.asfence_sim`, A5-4a) at a decomposition
  head as for the other atomic operations (A5-4b), and no catch-up takes
  an atomic step. (A silent C-only catch-up step was the earlier plan;
  but the catch-up's `RStar` is made of `RStep`s, through `Plug` and
  `Red`, each lifted to C's `Step.exprStep` where the surrounding
  expression allows it, or else to a conflict failure; `Step.atomic` is a
  separate transition, through `PlugRet`, with no `Red` rule.)
- **The typing facts of a read-modify-write** (A5-2's rule, for A5-3 and
  A5-4): `AtomSim.armw_rmw_sim` takes as premises that the conversions
  into and out of the computation type are integer conversions
  (`IntConv`) and that the computation type is no `_Bool`, as
  `Typed.compoundConv` gives a compound assignment's. The lowering
  itself checks the rest: the object no `_Bool`, the computation type at
  least as wide as the object's (`Lower.rvalueNode`, which makes the
  wrapped locked operation C's, `AtomSim.armw_apply`).
