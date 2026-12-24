# One trusted ABI relation at the boundary (decision 50:b)

Status: design note, approved by the coordinator; PRs A, B, C1, C1′,
C2a and C2b have landed, and PR C2c switches the open semantics to it
(§10). Where this note says "today" or "now" of the target, it means the
semantics before C2c's switch, unless it says otherwise. Decision: `.decisions/resolved/50-target-machine-only.md`
(50:b). Background: `.decisions/design-audit-2026-12-17.md`, sections P3 and P6.

## 1. Goal

Before PR C2c, three things the compiler emits or the source declares
decided what a target run means:

- the volatile table (`Object.vols`, `Link.Linked.vols`, `Open.Image.vol`);
- the per-feature boundary exclusions computed from source signatures
  (`Open.extOf`, `Open.entriesOf`, `AbiSig.fitsRegs`, `Boundary.arity`,
  `Boundary.entryArity`);
- the System V `va_list` layout inside the C semantics (`Varargs.lean`,
  `Mem.vaSlots`, `Mem.vaLive`).

After this work:

1. `Open.lts` is labelled by **machine events** (`X64Event`). A call leaving
   our code carries the target address, the argument registers, `%al`, `rsp`
   and the memory. A return (`extRet`, `retOut`) carries `rax`, `rdx`,
   `xmm0`, `xmm1` and the data memory; only for `retOut` does the relation
   compare that memory, with the source's snapshot (#36; IMAGE-CHECK.md,
   PR 1). Every data
   access by our code carries its address and width, and its bytes when they
   are determined (not, for example, after a fault following a granted write,
   or when a step writes a byte twice).
2. **One trusted relation**, `Abi.EvMatch`, built on `Abi.AbiMatch : C.Event →
   X64Event → Prop`, says how C events appear on the machine: the psABI
   classification (the shared classifier `X86Asm.Call.classify`), the `%al`
   rule, stack argument layout, return registers and volatile accesses.
   `Beh.ImprovesBy` and `RefinesBy` compare traces through it. `EvMatch`
   is the extension point: a new ABI feature is a new case of it, in one
   file, through `AbiMatch` for a boundary event or `AccsMatch` for an
   instruction's data accesses.
3. `va_list` is an abstract cursor at the C level. Passing `ap` to the
   environment is a case of `AbiMatch`. (Historical: superseded
   2026-12-20 by the layout semantics, §8's note; the C semantics keeps
   the psABI's concrete `va_list`.)
4. The volatile table stays, but becomes untrusted: the compiler emits it, the
   linked-image check verifies it, and the spec does not mention it. That
   move is PR E (§7, §10). After C2c no step reads the table, but
   `Object.vols`, `Component.vols` and `Linked.vols` are still in the
   trusted link text, and the image check has no table to verify yet.
5. No per-call-site variadic table. A `printf` call is an ordinary `extCall`
   event, which `AbiMatch` relates to the machine.

## 2. Machine events (`VerifiedCCSpec/Target/X64/Event.lean`, new, trusted)

```lean
/-- The argument state at a transfer of control across the boundary. -/
structure ArgState where
  gpr  : List (BitVec 64)   -- rdi, rsi, rdx, rcx, r8, r9, in order (6)
  xmm  : List (BitVec 128)  -- xmm0 … xmm7, low 128 bits (8)
  al   : BitVec 8
  rsp  : BitVec 64          -- at the callee's first instruction (return slot)
  df   : Bool
  mem  : DataMem            -- the data memory at the transfer (see Q3)

structure RetState where
  rax rdx : BitVec 64
  xmm0 xmm1 : BitVec 128
  dmem : DataMem            -- the data memory at the return (the snapshot, #36; IMAGE-CHECK.md, PR 1)

inductive Access where
  | read  (addr width : Nat) (bytes : Option (List (BitVec 8)))   -- the bytes this access read, when it was made
  | write (addr width : Nat) (bytes : Option (List (BitVec 8)))   -- the bytes this access wrote

inductive X64Event where
  | callOut (pc : Nat) (a : ArgState) (top : Nat)  -- our code reaches pc outside our .text; top: the stack's end
  | extRet  (r : RetState) (ops : List EnvOp)      -- the environment returns
  | callIn  (pc : Nat) (a : ArgState) (lo top : Nat) (ops : List EnvOp)  -- lo: the stack's bottom; top: Open.bound (the return slot's limit; unlisted changes use Open.envBound)
  | retOut  (r : RetState)                         -- control reaches the innermost call in's ra
  | mem     (xchg : Bool) (accs : List Access)     -- the data accesses of one instruction of ours, in order;
                                                   -- xchg: the instruction is an xchg with a memory operand (§7)
  | envStep (ops : List EnvOp)
  | exit (status : BitVec 32) (ops : List EnvOp)
  | abort (ops : List EnvOp)
  | mainExit (status : BitVec 32)                  -- the closed model's return from main (§3)
```

Each access's bytes are those of that access when it is made, not the
memory before or after the whole instruction (§3, `exec`). The same holds
for accesses made before a fault. (The implementation carries
`MachineData`, registers and data memory, in place of `ArgState`/`RetState`.)

**When an access's bytes are not determined (coordinator's ruling, PR C).**
The lifting reconstructs each access's bytes from the step's memories
before and after, so they are an `Option`. Some access of a step can be
`none` only when (1) the step has no successor machine memory after a
granted write (it faults, `Step.hwFault`, or its instruction is not
implemented, `Step.unimpl`, which `liftAccesses` handles explicitly), so
no after-memory records what was written, (2) the step writes some byte
twice (a `rep` string operation wrapping the address space), so the
after-memory holds only the last write, or (3) a byte it accesses is
unmapped in the memory its bytes are taken from. Which of the step's
accesses are then `none` is decided byte by byte (below): in a step
that faults, a read of bytes no earlier access of the step wrote still
has its bytes. The reconstruction is a small trusted function with its
own mutants, and a lemma shows it is `some` for every `.next` step that
writes no byte twice and accesses only mapped bytes. As built in PR C2a
it is `Abi.liftAccesses`, in `Target/X64/Event.lean` beside `Access`
(Lift.lean is below the machine and cannot name it). It decides each
byte on its own, and an access's bytes are `none` if any of its bytes
is (`mapM` over the span):
- a byte a write stores is determined only when the step ends in a
  successor state and writes that byte exactly once, and is then the
  memory's after the step; every write to a byte written twice is
  `none`;
- a byte a read sees is the memory's before the step when no earlier
  access of the step wrote it, even when the step later faults or
  writes it twice; otherwise it is determined only as that write's byte
  is;
- a byte unmapped in the memory the rules above select (before the
  step for such a read, after it otherwise) is `none`.

`liftAccesses_isSome` (`VerifiedCC/Target/AccessBytes.lean`) is the
lemma: a step that ends in a successor state, writes no byte twice and
has every accessed byte mapped before and after it has every access's
bytes. PR C2c obtains the mapping hypothesis for the compiled code's
accesses from the image's permissions, which grant only mapped bytes,
and from the step's preservation of the mapping. `AccsMatch.vol` requires
`some` (§4), with `width` bytes; `skip` requires only that the access
touches no range of `Ctx.volRanges` (the static volatile ranges
`Open.volRangesOf` selects, §7), which its address and width decide,
so the width is kept apart from the bytes. Recording the bytes
in the instruction semantics itself (Kraken) would make them always
determined; that change is deferred and filed nowhere for now (Kraken's
repository takes no issues and its parent is third-party), and its
draft is kept outside the tree.

The memory snapshot `ArgState.mem` is a machine fact. It is what lets
`AbiMatch` read stack arguments and a `va_list` that is not on the stack
(the `va_list` reading was PR F's, superseded by §8's note of 2026-12-20:
historical).
The audit's "bounded stack window" is the restriction of this snapshot to
`[rsp, top)` (Q3), which holds the return address at `rsp`. The stack
arguments are read from a narrower window, the part above the return
address, `[rsp + 8, top)` (`InWindow`, §4): at `rsp = top - 8` the first
holds the return address and the second is empty.

## 3. `Open.lean` after the change

**Steps** (the machine, the guard and fault rules, and `Ops`/`EnvMem`/`Scribble` stay as they were at decision 50's switch; `Scribble` has since kept the live recorded allocations, `Open.FreeStack`, #645 PR C1):

- `exec`: an instruction of ours (`pc` in our `.text`, `ourText I`, from the
  link's pieces). The label is `none` if the step makes no data access, and
  `some (.mem xchg accs)` otherwise, with `xchg` set for an `xchg` with a
  memory operand (`Open.xchgAt`, §7). Each access's bytes are taken when
  the access is made, not from the memory before or after the whole
  instruction. A forward `rep movsb` (the direction flag clear) of two
  bytes or more from `a` to `a + 1` reads at `a + 1` the byte its first
  iteration wrote. So the label (`Open.memLabel`, through
  `Abi.liftAccesses` in `Target/X64/Event.lean`, from the spans
  `Target.OutA` lists) records, with each granted access, its address
  and width and, when they are determined (§2), the bytes it read or
  wrote, including the accesses made before a later fault (Codex's first
  review of PR #230). `Ordinary`, `NoVolTouch`, `FaultOk`,
  `VolMatch`, `Image.vol` and `Step.vol` are deleted.
- The fault rules (`guard`, `trap`, `hwFault`, `unimpl`) carry the accesses
  made before the fault in the same way. This removes the special cases of
  PR #142.
- `callOut`: in a `run` state, `pc ∉ ourText`, and `pc` is not the innermost
  call in's `ra`. `load64 rsp = some ra` and the stack bounds hold (needed for
  the pending frame). The label is `.callOut pc s.data top`, the machine
  data and `top`, the end of the stack region. The pending
  `Ctl.ext sv ra dest` has no signature slot. It keeps the call's
  destination `dest` (`.at pc`, a machine fact; `.noReturn` for the closed
  model's frame after `main`, below), so the closed model's `CStep` can
  still refuse a return from `exit`. After an `atexit` callback, the wait
  state's `pc` is the callback's return address, so it is no substitute
  (Codex's ninth review of PR #230). Alignment and `df = false` move into
  `AbiMatch`.
- `extRet`: the innermost pending call out returns, with today's
  guards (the saved return address, the callee-saved registers and
  `rsp` restored, `df` clear, `EnvMem`). It is labelled `.extRet d' ops`,
  the machine data at the return and the environment's operations,
  which `AbiMatch` matches to `C.Event.extRet v ops` with `RetAt v d'`,
  as it matches `retOut` (below).
- `callIn`: the environment transfers to any `pc ∈ ourText`, with a return
  address satisfying `ForeignRet`. It is labelled `.callIn pc d' I.base.stackLo (bound I ctl) ops`.
  `bound I ctl` is the end of the geometric stack window (not checked
  against the live recorded allocations), where a callback's return
  slot must lie: our pending frames, if any, lie above it. The event
  carries it so that `ArgsInAt` reads a callback's stack arguments only
  from the geometric window below it. The stack memory the environment
  may change (`EnvMem`, outside the live recorded allocations,
  `Open.FreeStack`) ends higher, at `envBound I ctl`, the end of a pending call
  out's argument window (section 4).
  Only the guards that depend on the callee's signature go, with the entry
  list (`e ∈ I.entries`, `e.sig.fitsRegs`). The signature-independent
  guards of today's rule stay as they are (`Open.lean`, `Step.callIn`):
  `EnvMem`, `rsp + 8` 16-aligned, `stackLo ≤ rsp`, `rsp + 8 ≤ bound`,
  `load64 m' rsp = some ra`, `d'.dmem = m'` and `df = false`. These remain
  the environment's contract on how it calls us. They restrict its moves,
  so they are not `envBad` states, and they keep `retOut` (which needs a
  clear flag) reachable (Codex's fourth review of PR #230).
  A call in at an address that is no function's is already the environment's
  violation in the C semantics (`EnvViolation`: `¬ CallInTarget`), so the
  target needs no entry list. When `CallInTarget` fails, no signature
  gives the call shapes. That happens for an address that is no
  definition's (the middle of a function, say). It also happens for a
  definition that is not callable from outside: unshared, unrevealed or
  variadic, such as a private `static int f(int)`. So the design gave
  every such call one canonical payload, `callIn fa [] ops`, with the
  environment's `ops` checked as now, a violation that matches the
  machine call uniquely (Codex's sixth and seventh reviews of PR #230).
  *As built (C1, C2c):* `C.CallInShape` admits any argument list there
  (its first disjunct, `¬ CallInTarget`), so every such call in whose
  operations are admissible is the environment's violation, whatever
  arguments it carries (a read that disagrees with memory before any
  violation makes it impossible instead: §4, *Open for PR C*, *Call-ins
  at non-exported entries*), and the emission proof
  uses the canonical `callIn fa [] ops stackLo (Abi.inWitness d)` (`ArgsInAt []` holds of every
  machine call). The match is then not unique: another argument list
  whose layout the machine data satisfies matches too. Narrowing it to
  the canonical payload is follow-up #518. The three cases are disjoint:
  - `¬ CallInTarget`: `callIn fa vs ops lo top`, with any `vs`, canonically
    `[]`;
  - `CallInTarget` but not `DefCovered` (its result and variadicity from
    its type, its parameters from its body, with or without a prototype;
    Codex's seventh, ninth and tenth reviews of PR #260):
    `callInUncovered fa ops`;
  - otherwise, `callIn fa vs ops lo top` with the callee's shapes.
- `retOut`: labelled `.retOut s.data`, the machine data, the data
  memory included, which `AbiMatch` matches to `C.Event.retOut v mem`
  with `RetAt v` and `mem = X64.byte d.dmem` (the snapshot, #36;
  IMAGE-CHECK.md, PR 1).
- `exit`, `abort`, `envStep`, `envIdle`: unchanged, apart from the label type.

**Removed from the trusted base:** `AbiSlot`, `AbiSig`, `AbiSig.fitsRegs`, `Entry`,
`Iface.ext`, `Iface.entries`, `Image.ext`, `Image.entries`, `Image.vol`,
`abiOf`, `sseOf`, `xmmArgs`, `argValsIn`, `argVals`, `retVal`, `abiSlot`,
`abiSig`, `extOf`, `entriesOf`, `Open.Boundary`'s `arity`, `entryArity` and
`entryFetch`, `Ordinary`, `NoVolTouch`, `FaultOk` and `VolMatch`.
PR C2c deleted `VerifiedCC/Target/ClassifyAgree.lean` and
`VerifiedCC/Target/OpenIface.lean`, because `AbiMatch` uses the
classifier directly; the interface lemmas the emission proof still needs
are in `Proof/Iface/Mx.lean`, over `Iface.extNames`.

**Kept:**
- `Iface.objs`, `Iface.objAligns`, `objsFit` and `declsFit`: loader facts
  about foreign objects.
- `Iface.vols`, `volsOf`, `volRangesOf` and `volsFit`: the static volatile
  ranges, which are taken from the source and the link, not the compiler.
  They feed `Abi.Ctx.volRanges`, not `Open.lts`.
- `ForeignRet`, with its *exclusions* stated against the link alone,
  instead of `Iface.ext`. The two address domains are explicit. An address
  *outside every piece of the linked image* stays in the domain as today,
  through `EnvCode` (which consults `Image.visible`). The branch requires
  the address to lie outside all pieces, so an unlabelled byte of an
  unshared foreign `.data` piece is not admitted (Codex's twenty-seventh
  review of PR #230). That covers dynamic startup's return from `main` and a
  `qsort` calling a compiled comparator (Codex's twenty-sixth review of PR
  #230). Within the image, a return address is in foreign code, and is
  neither a link-marked
  foreign function symbol nor the address of a label our placed pieces
  mention (`ourRefs`, from `ourMentionsOf`: instruction operands and
  branch targets, plain or with a modifier, and data words), whatever
  the label's kind. These exclusions are linked-image
  facts, so they depend on the machine and the link only (Codex's
  fifteenth review of PR #230). Other foreign labels may be return
  addresses. That keeps the driver's checked freestanding startup in the
  domain: it puts `__vcc_env_ret` at the return address of `call main`,
  and no piece of ours refers to that label (Codex's seventeenth review of
  PR #230). One source-derived input to `Open.lts`
  remains, and it is not ABI matching. `Image.visible`, from `ifaceOf`'s
  objects, decides which foreign bytes the environment may change without
  a listed write (`Private`, `Scribble`), as today. It is the loader's
  record of which objects our units share. 50:b moved the ABI out of
  `Open.lts`, not the visibility of shared objects (Codex's sixteenth
  review of PR #230). A source-declared callee is no return address. A
  direct call's target is a label our pieces mention (`ourRefs`). An indirect call's need not be, since the pointer may come
  from the environment, so `declsFit` (c) asks that every declared
  foreign function have an address, a link symbol marked as a function,
  and a definition in the foreign `.text` piece it lies in
  (`foreignFuns`; PR C2c). That covers direct calls too, and the
  emission proof uses it for both. `declsFit` (e) asks, too, that every
  label our placed pieces mention have an address. A
  call in's return address can equal the start of a function when a
  `noreturn` call ends the previous function. Otherwise a callback
  returning there, which then calls `f`, would have `callOut` disabled
  (its `pc` is the return address) and `retOut` unable to fire (Codex's
  eleventh review of PR #230).
- `Boundary` reduced to `foreignInCode`, `guard`, `extInj`, and a new
  `extOutside`: every foreign function symbol lies outside `ourText`.
  `extInj` (distinct addresses) stays, independent of arity and metadata,
  for the names of `Iface.extNames` (as built: the design named the
  source-relevant names, those in `C.Linked.syms` that resolve to foreign
  code, whatever the kind of their link symbol; Codex's fourteenth review
  of PR #230). Foreign-only aliases at one address, which no unit names,
  are allowed by `Open.Boundary`; until #552 the legacy
  `X64.Boundary.extInj` (§4) still refuses two such names that carry
  arity metadata. `C.InitMem.blocks` and
  `LayoutGaps.disjoint` concern only the source's symbols (Codex's
  fifteenth review of PR #230). `C.InitMem` gives each symbol its own block, and
  `ImageMem` pins each to its link address, so two labels at one byte
  would leave no `ImageStart` witness. `LayoutGaps.disjoint` relies on it
  (Codex's eighth review of PR #230).
- The foreign-code placement check (`declsFit`'s foreign `.text` check)
  takes the link's foreign function symbols *regardless of arity*. Until
  PR C3 it reads `Link.link`'s `externs`, which keeps only symbols with an
  arity, and PR C3 lets arity be missing. Until then `noArity` requires
  an arity of each foreign function a compiled unit mentions
  (`Component.mentions` of the non-foreign components, at its winning
  foreign definition); a foreign function only foreign code refers to
  may have none, and is then absent from `externs` already. PR C3 makes
  the check cover every foreign function symbol. Such a symbol without
  an arity can escape the `externs` half of the check when placed in
  `.data`; before C2c the external-entry guard gave a jump there no
  call-out event, but C2c's address-based rule makes it a `callOut`
  (when its other conditions hold: not the innermost call in's return
  address, the return slot mapped, the stack bounds), not a failed
  fetch, so the check must cover it from C3 on (Codex's eighth review
  of PR #230).
  The check also keeps its source-derived half, without arity: every
  function our units declare and call externally must be placed in
  foreign `.text`. PR C2c shrank `Iface.ext` to `Iface.extNames`, the
  names of those declarations, which `ifaceOf` takes from the source. It
  carries no signatures. A unit that declares `f` a function while the foreign side
  defines `f` as an object in `.data` is still caught. Otherwise a jump
  there would be a `callOut` that `AbiMatch` matches to `extCall "f"` by
  address alone (Codex's tenth review of PR #230).

**The closed model and environment violations** (Codex's eighteenth
review of PR #230). The target's `callIn` now admits a transfer anywhere
in `ourText` during a pending call. The open theorem accounts for a bad one
through the source's `envBad`, but the closed C model (`C.CStep`) has no
`.envWrong` transitions. So the closed refinement, a derived theorem in
`Main/Compose` and not statement text, keeps the open theorem's exception.
A closed target behaviour is improved by a closed source behaviour, or
there is a witness of a violation. The witness is a closed source
execution, followed by one open step from its last state that goes
`envBad`, whose trace *including that step's event* is
`HasPrefixBy`-matched by the target's, as in `Beh.ImprovesBy`. The
violation must be something the target did. A hypothetical step the
target never made, such as a `threadStart`, excuses nothing (Codex's
twentieth review of PR #230). This means the environment (libc, for a
closed program) broke its contract. The step is usually an environment
step. It can also be a program step that the C semantics makes `envBad`
because of something the environment handed over earlier, such as a
`va_arg` on a list the environment started (§8; historical, PR F's: the
layout semantics, §8's note, reads such a list's selected area without the
record checks when that area is the environment's (`VaEnvArea`; a
units' area keeps them, whoever started the list) instead, and a callback with a `va_list` parameter is judged at the
call in). That excuses the target
only from that step on: everything before it, the handoff included, is
matched (Codex's twenty-second review of PR #230). The witness
is anchored to a *closed* source prefix, so it covers a bad callback
during implicit exit processing too. There the target has already made
`mainExit`, matched only by the closed model's `extCall "exit"`, and the
open source would have made `retOut` (Codex's nineteenth review of PR
#230). For transfers to non-entry addresses this is no weaker than the
semantics before C2c, whose closed target excluded them by the entry
list's guards. Other bad
callbacks, ABI-valid calls to listed entries that a contract forbids, were
already admitted by today's target, and the closed C model already
rejected them (Codex's twenty-first review of PR #230).

**Aliases of `exit`.** The design had `extInj` cover `exit` for a closed
image. As built, `NoReturn`'s `.at pc` case asks that our units call
`exit` (`"exit" ∈ extNames`) as well as `pc = L.addr "exit"`; then
`Open.Boundary.extInj` makes that address distinct from every other
foreign function our units call. So `dest = .at (L.addr "exit")`
identifies actual calls to `exit`, and a label `exit` no unit names
(a foreign-only alias, or a foreign unit's own `static int exit(void)`
at the address of a returning `f`) cannot suppress the return of a call
to `f` (Codex's eighteenth review of PR #230; PR #558's first review).

The closed LTS (`CStep`) boots at `L.addr "main"`. The `int main(void)`
restriction, which `Open.CStep.boot` checked before C2c through
`mainEntry`'s signature, moves to the planned applicability condition of the closed
corollary, which is not proved yet (`Main/Compose` proves the open theorem, and
the freestanding driver has its own source restriction; until then a `main`
label with parameters passes `CStep.boot` when the machine guards hold). That is
`C.MainDef` together with an empty parameter list. `C.MainDef` alone also
accepts `int main(int argc, char *argv[])` (`ArgvParams`), and the target's
startup does not set up `argc` and `argv`. So until it does, the planned closed
theorem is to require `main` to take no parameters, rather than booting
`main(int x)` or `main(argc, argv)` with arbitrary argument registers
(Codex's eleventh and twelfth reviews of PR #230). The frame `exitCtl`
pushes for the return from `main` has an explicit no-return marker in
place of a destination (`Ctl.ext`'s `dest` is `.noReturn` or `.at pc`).
So an image with no `exit` symbol, such as `int main(void) { return 0; }`,
still enters exit processing (Codex's tenth review of PR #230). An
explicit call to `exit` has `dest = .at pc` with `pc = L.addr "exit"`
(and `exit` among the interface's names, since a unit calls it), from
which `CStep` refuses a return as now. On return from `main` (C17 5.1.2.2.3p1), the C
side makes the event `extCall "exit" [status] sp` (`C.CStep.mainRet`,
at any layout witness `sp`), without executing a call. The closed
target's return from `main` (`Open.CStep.mainRet`) emits the dedicated machine label
`X64Event.mainExit (status : BitVec 32)`, the status from `%eax`,
and `AbiMatch` has the one case
`.extCall f vs _, .mainExit s => f = "exit" ∧ vs = [.mk 32 s]`, which
leaves the witness free. It is not a
`callOut`, which would read the status from `%rdi` and check the call
entry's state (Codex's seventh review of PR #230).

## 4. `AbiMatch` (`VerifiedCCSpec/Target/X64/Abi.lean`, new, trusted)

It imports `X86Asm.Call.Classify` (lean-verified-asm, already a declared
dependency, so `scripts/spec-imports.sh` accepts it). The classifier joins the
trusted base, which docs/TRUST.md records from PR C2c on (its entry
*The boundary relation*, in section 2, *Semantics*).

The sketch below is abbreviated, with `ArgState`/`RetState` for the
implementation's `MachineData`; `Abi.lean` is authoritative.

```lean
structure Ctx where
  addr      : String → Option Nat      -- Open.addrNat L: the link's symbol addresses
  volRanges : List (Nat × Nat)         -- Open.volRangesOf L st (ifaceOf units)

/-- The classifier's type of one C-level argument value. Scalars only for now;
`agg` (and PR F's `vaList`) have no case (excluded). An argument the
environment did not pass, `unread sse w`, has the type of its class at
the same widths, so a call in's list is classified with its own shapes. -/
def abiTy : AbiVal → Option Call.CType
  | .mk w _ | .unread false w => -- w = 8, 16, 32, 64, 128: the INTEGER scalar of that size
  | .sse w _ | .unread true w  => -- w = 32: float; w = 64: double
  | _ => none

/-- The bytes an argument occupies under its `ArgInfo`: register pieces read
from `a.gpr`/`a.xmm` (`Piece`: register, offset, size), or `size` bytes of
`a.mem` at `rsp + 8 + offset` for a stack slot. The classifier's offsets
are from the caller's `%rsp` just before the `call`, which is the
callee's `%rsp + 8`. -/
def argBytes (a : ArgState) (i : Call.ArgInfo) : Option (List (BitVec 8))

/-- The arguments `vs` are where the psABI puts them. A stack argument
lies wholly in the stack-argument window `[rsp + 8, top)` (`InWindow`;
not §2's snapshot window `[rsp, top)`, which also holds the return
address). The full snapshot is
kept for a `va_list`'s pointee (§8; PR F's, superseded, historical), but outbound stack arguments are read
only from the window, so a seventh `long` cannot match bytes of a region
mapped above the stack (Codex's fourteenth review of PR #230). -/
def ArgsAt (vs : List AbiVal) (a : ArgState) (top : Nat) : Prop :=
  ∃ tys, vs.mapM abiTy = some tys ∧
    let l := Call.classify ⟨none, tys, false⟩
    l.args.length = vs.length ∧
    ∀ i v info, vs[i]? = some v → l.args[i]? = some info →
      InWindow a top info ∧ argBytes a info = some (valBytes v)

/-- `%al` for a call that may reach a variadic function (psABI §3.5.7):
an upper bound on the vector registers used, at most 8 (Q2). -/
def AlOk (vs : List AbiVal) (a : ArgState) : Prop :=
  ∃ tys, vs.mapM abiTy = some tys ∧ (Call.classify ⟨none, tys, false⟩).sseUsed ≤ a.al.toNat ∧ a.al.toNat ≤ 8

/-- The result is in the registers the classifier's `retLocOf` names:
`%rax`, then `%rdx` for an `__int128` (low half in `%rax`), or `%xmm0`.
Aggregates have no case yet. -/
def RetAt : Option AbiVal → RetState → Prop
  | none, _ => True
  | some v, r => ∃ ty, abiTy v = some ty ∧
      match Call.retLocOf (some ty) with
      | .regs ps => piecesBytes r ps = some (valBytes v)
      | _ => False

/-- `ArgsAt` for a call in, with `top` the end of the free stack: an
ordinary value is in a readable slot holding its bytes, an `unread` one
in a slot that is not readable (below). -/
def ArgsInAt (vs : List AbiVal) (a : ArgState) (top : Nat) : Prop

def AbiMatch (X : Ctx) : C.Event → X64Event → Prop
  | .extCall f vs sp,  .callOut pc a top => X.addr f = some pc ∧ ArgsAt vs a top ∧ AlOk vs a ∧
                                            a.df = false ∧ (a.rsp.toNat + 8) % 16 = 0 ∧
                                            sp = outWitness a top  -- the layout witness (#645, PR B)
  | .callIn fa vs ops lo w, .callIn pc a lo' top ops' => fa = pc ∧ ops = ops' ∧ ArgsInAt vs a top ∧
                                            lo = lo' ∧ w = inWitness a  -- the layout witness (#645, PRs B, C1)
  | .callInUncovered fa ops, .callIn pc _ _ _ ops' => fa = pc ∧ ops = ops'
  | .extRet v ops,     .extRet r ops'    => ops = ops' ∧ RetAt v r
  | .retOut v mem,     .retOut r         => RetAt v r ∧ mem = X64.byte r.dmem
                                            -- the snapshot (#36; IMAGE-CHECK.md, PR 1)
  | .envStep ops,      .envStep ops'     => ops = ops'
  | .exit s ops,       .exit s' ops'     => s = s' ∧ ops = ops'
  | .abort ops,        .abort ops'       => ops = ops'
  | .extCall f vs _,   .mainExit s       => f = "exit" ∧ vs = [.mk 32 s]   -- the closed model's return from main (§3)
  | _, _                                 => False

/-- One machine event against a block of C events. A `mem` event is matched
to the volatile events it performs, in order. An access that is matched to no
event must touch no static volatile range, or ends the block with `forbidden`. -/
inductive EvMatch (X : Ctx) : X64Event → List C.Event → Prop
  | one {c t} : AbiMatch X c t → EvMatch X t [c]
  | mem {x accs vs} : AccsMatch X x accs vs → EvMatch X (.mem x accs) vs

inductive AccsMatch (X : Ctx) (xchg : Bool) : List Access → List C.Event → Prop
  | nil : AccsMatch X xchg [] []
  | skip {a as vs} : ¬ Touches X.volRanges a → AccsMatch X xchg as vs → AccsMatch X xchg (a :: as) vs
  | vol {a as vs v} : AccsMatch X xchg as vs → v.isUnread = false → a.width * 8 = valWidth v →
      a.bytes = some (valBytes v) → AccsMatch X xchg (a :: as) (.vol a.isWrite a.addr v :: vs)
  | xchg {addr w r bs as vs v} : xchg = true → AccsMatch X xchg as vs → v.isUnread = false →
      w * 8 = valWidth v → bs = valBytes v →
      AccsMatch X xchg (.read addr w r :: .write addr w (some bs) :: as) (.vol true addr v :: vs)
  | forbidden {a as} : Touches X.volRanges a → AccsMatch X xchg (a :: as) [.forbidden]
```

**Forbidden accesses keep the prefix before them** (Codex's fifteenth
review of PR #230). An instruction can make a matched volatile access and
then a forbidden one: an unmatched access to a static volatile range, or
(PR F, superseded 2026-12-20 by §8's note, so historical) our write into
a lent `va_list`'s footprint. If the source goes
wrong between the two, the event must still chop to a block that extends
the source's trace, because `HasPrefixBy` stops only inside a matched
block. Without a block, the theorem would fail for that undefined
program. So a forbidden access matches one block entry, `C.Event.forbidden`,
which ends the block. It is a new `C.Event` constructor that **no C step
on a trace from startup emits** (for one step, from a state whose pending
events are the units', `EmitsOK`), and PR C1 proves that
(`openLTS_abiEvents`, `Step.abiEvents`), with the theorem that only a
call in's arguments, which the environment chooses, carry `unread`. A
defined source
execution can never match it (`SameBy`, and the fault clause, need the
source to make it). A source that goes wrong before it is matched up to
the access before (`HasPrefixBy`'s `ts <+: ts'`). `Match.lean` needs no
change.

Notes:
- Calls are matched by address through the link (`Ctx.addr`). That is where
  PIE/PLT plugs in: in a PIE, the address our code calls for `f` is its PLT
  entry.
- **The callee owns its stack arguments** (psABI §3.2.3; Codex's
  fifteenth review of PR #230). A conforming callee may overwrite its
  stack-argument area `[rsp + 8, rsp + 8 + stackSize)`, by the call's
  layout, and nothing else of our frame. So our code must not rely on
  that area after the call. *Settled with stack arguments (issue #687's
  next step, branch `call-stack-args`):* the target has no signatures,
  and no exact bound is possible. A target that chose the area per call
  would have traces with too large an area, in which the environment
  overwrites live bytes of our frame, and no source trace matches them.
  So the target lets the environment change a fixed **argument window**
  of `Open.argWindow` = 128 bytes above a pending call out's return slot
  (`Open.envBound`, `min (sv.rsp + 8 + argWindow) top`, which is
  `sv.rsp + 8 + argWindow` for every compiled call, whose frame holds the
  window below the top, `envBound_pend`; the bound of `Scribble` in
  `extRet`, `envStep`, and in `callIn`, `exit` and `abort` while a call
  out is pending; outside the live recorded allocations, `Open.FreeStack`).
  `Open.bound`, the geometric limit below which a call in's return slot
  may lie and the `bound` its event carries, is unchanged. The window gives the environment more freedom than the
  psABI does, which only strengthens the theorem, provided our code keeps
  nothing there across a call. A function that may call out
  (`Frame.callsOut`: an indirect call, or a direct call of an
  external-linkage symbol other than itself), or that makes a direct call
  of more than six arguments of any function (since stack parameters,
  D3), has its outgoing argument
  area, `Frame.outArea` = 128 bytes, at the bottom of its frame,
  `[rsp, rsp + 128)` during the body, below the edge buffer. Those bytes
  are emission's own (`Mx.Act.reserved`) while the function runs. While
  its call out is pending they are the environment's argument window:
  the suspended frames read nothing there, so rebuilding them asks
  nothing of those bytes (`Proof/Emit/ArgWindow.lean`:
  `reserved_of_window`, `Pend.congr_window`; `SimEnv`'s
  `envBound_window`, `SimMem`'s `Pend.congrW`). A stack buffer the
  environment announces there that `Mx` still records is a live
  allocation, whose bytes the relation keeps equal (`Mx.accReserved`,
  `MemAgree` while the program runs, `WaitAgree` outside `E.O.free`
  while the environment has control, the snapshot `SnapAt`); one the
  source forgot at a return to the chain or a call in
  (`Bridge.Flat.heapDrop`) is no longer an allocation: its bytes are
  what the current reservations make them (in every running state from
  the return on, equal wherever `Mx.accReserved` is false, as below the
  resumed frame or in a later frame's ordinary slots, while the bytes
  the resumed frame reserves, such as the returning call's own outgoing
  area, may differ; in a later wait, outside `Mx.envReserved`, agreeing
  in the mapping on `E.O.free` and byte for byte elsewhere). The compiler's bound follows: at
  most 6 INTEGER arguments in registers and 16 on the stack, 22 in all
  (`Slice.maxCallArgs`, `Typed.callArity`; `Bounds` bounds the
  parameters of definitions, used declarations and called function types
  by the same 22 since D3, and a foreign callee's fixed parameters stay
  at most 6, the link's arity gate, until C3).
- Stack arguments are covered as soon as the classifier places one on the
  stack. More than 6 INTEGER or 8 SSE arguments stop being a boundary
  exclusion and become a compiler limit (`Bounds`) only. For that, PR C also
  drops the legacy arity gates from the open link path (Codex's fifth
  review of PR #230); the first two are PR C3's, after C2c, since
  Theorem 1's `ForeignFor.arity` and `hasArity` mirror them, and the
  last two were planned for C2c and are deferred to a follow-up (#552;
  §10):
  - `Link.link`'s `noArity` rejection of a referenced foreign function with
    no arity metadata (C3);
  - `Linked.wfErrors`' rejection of recorded arities above six (C3);
  - `Link.LinkLoaded`'s requirement of `X64.Boundary.arity` through
    `X64.Loaded` (deferred, #552);
  - `Link.LinkLoaded`'s requirement of the legacy `X64.Boundary.extInj`
    (deferred, #552), which checks every name in `L.externs`. On the open
    path §3's `extInj` over source-relevant names is to replace it, so
    that foreign-only aliases are admitted even when they carry arity
    metadata (Codex's twenty-fourth review of PR #230).

  Until that follow-up the open path still carries all of `X64.Boundary`
  through `Open.LinkLoaded.link`'s `X64.Loaded`: its arity ≤ 6 and legacy
  `extInj` premises over the link's externs. The image check gates them
  by two separate checks: `Linked.wfErrors` refuses a recorded arity
  above six (a lone, correctly placed `get:7` gets its error there), and
  `boundaryProblems` checks the addresses and aliases (the legacy
  `extInj`). The emission proof reads only its
  `stub` (`OInstrAt`'s `¬ X64.Intercepted`).

  Those that the closed Spike path still uses stay on that path only, and
  the arity metadata goes once nothing reads it.
- `__int128` results are covered. The classifier returns them in
  `%rdx:%rax` (the low half in `%rax`, the high half in `%rdx`), and
  `RetAt` reads the pieces `retLocOf` names. PR B tests this case.
- **The source must not be able to choose an ill-shaped response**
  (Codex's first review of PR #230). `ArgsAt` and `RetAt` read the values'
  shapes (count, class, width) from the C event. A source `callIn fa []`
  for a one-parameter function, or an `extRet none` for a non-`void` one,
  would match any machine state. Today `EnvViolation` makes such a
  response an environment violation, which would excuse everything after
  it. So PR C makes a response whose values do not have the shapes of the
  callee's incoming list (`C.inShapes`) or the pending call's result *impossible* rather
  than a violation, with the same `AbiShape` the ABI conversions use. This
  follows the precedent of a read that disagrees with memory
  (`EnvBadOps`). A value of the right shape that is no value of the type
  (a `_Bool` of 2) stays a violation. Then, given the machine event, a
  fixed covered callee and its incoming shape (or a fixed outcome of the
  call's operations, which determines them), and the pending call (which
  gives the result's shape), the matching C event of a call in to a
  target, or of a return, is unique. The source state before the
  operations alone need not fix the callee: operations that read a
  function pointer's representation a byte at a time (C17 6.2.6.1p4,
  6.5p7; the #487 fragmented-pointer fixture) can leave two placements of
  unrevealed static functions, `f(int)` or `g(long)` at the called
  address, and so a covered 32-bit and a covered 64-bit response to one
  machine call from the same state. A call in where
  `CallInTarget` fails is not (§3, follow-up #518), and it has a match
  only if its operations are admissible (the precedence rule below,
  *Open for PR C*, *Call-ins at non-exported entries*).
- A call in through a signature `AbiMatch` does not cover (an aggregate
  parameter) must not make the theorem false. So the C semantics gets
  `SigCovered : Dir → Target → composites → enums → FunType → Bool`
  (`Dir := inbound | outbound`, §8), the check of a type, and `DefCovered`, the
  check of a definition a call in reaches (its result and variadicity
  from its type, its parameters from its body), in a
  small shared module `VerifiedCCSpec/C/AbiDomain.lean` that `AbiMatch`'s file
  also cites. A call in to an uncovered definition is an `EnvViolation`.
  The violating call is in the source trace (`C.Step.envBad`), so the
  machine call has to match it. `AbiMatch` cannot tell from the call's
  argument shapes whether the definition is covered. A covered
  `void f(long)` and an uncovered function taking a `long` and returning
  a 16-byte union returned in registers, `union { long x[2]; }`, look the same (a structure result `C.retInMem` puts in memory is
  covered since Quake Q5 PR C1a-i, its address an argument of its own). `Ctx` has no signatures, and keeps none
  (decision 50:b). So the C semantics emits a distinct event for this
  call, `C.Event.callInUncovered fa ops`, only when the definition at `fa`
  is not covered (`DefCovered`: its result and variadicity from its
  type, and the parameters its body binds, which can differ from
  an earlier compatible declaration's), and then goes `envBad`. A covered definition's call
  in emits `callIn`, never this event. `AbiMatch` matches a machine
  `callIn` at `fa` with the same `ops` to it. It says nothing about the
  arguments, and the source goes wrong right after it. So it gives
  uncovered calls no guarantee and lets no covered call take an ill-shaped
  event (Codex's second and fifth reviews of PR #230).
- **An argument slot the environment leaves unmapped must be matchable**
  (Codex's third review of PR #230). A covered callback with seven `long`
  parameters, called with `rsp = top - 8`, has its seventh argument at
  `top`, which need not be mapped. `ArgsAt` then holds for no argument
  list. The source cannot match the call at all, not even with an `envBad`
  trace. PR C gives the C side a matchable violation for this. `AbiVal`
  gains one constructor, `unread (sse : Bool) (w : Nat)`: "the environment
  passed no readable value of class INTEGER (or SSE) and width `w`". It
  carries the class as well as the width. The shape rule compares the
  shapes, classes included, with the callee's incoming list (`C.inShapes`),
  so the shapes of the `vs` in a `callIn` determine the callee's incoming ABI layout. `ArgsAt` classifies
  them, `unread` included, and so gets the callee's layout. An `unread`
  argument cannot pretend to be an INTEGER where the callee takes a
  `double` read from `%xmm0`, or push later arguments onto the stack
  (Codex's fourth review of PR #230). `ArgsInAt vs a top` is `ArgsAt`
  for a call in, with a stack slot *readable* when its value bytes (the
  type's size, not the slot's padding to eight bytes) are all mapped in
  the snapshot and end at or below `top` (`Readable`). A slot extending
  past `top` would reach into our suspended caller's frame, which is
  mapped but not the environment's to pass (Codex's fifth review of PR
  #230). The two branches are complementary (Codex's sixth review of PR
  #230):
  - an ordinary value matches a stack slot only if the slot is readable;
  - `unread sse w` matches exactly when the slot is not readable.

  Register slots are always readable. So, for a fixed callee and
  incoming shape (above), the matching C event stays unique.
  Approved by the coordinator, with three conditions for PR C:
  - **Never produced by the units.** A theorem in PR C shows that no
    conversion produces an `unread` value, and that no event of a C step
    on a trace from startup carries one but a call in's arguments: none
    is ever an argument of an `extCall`, a result of `retOut`, or stored.
    So it can only come from the target's snapshot, through a call in,
    whose label is then an environment violation's (`Step.envBad`).
  - **A violation, not UB.** `EnvViolation` makes a `callIn` with an
    `unread` argument an environment violation (`envBad`), never C
    undefined behaviour. The guarantee is vacuous after it only for an
    environment that broke the ABI's contract.
  - **TRUST.md.** TRUST.md gets a line for it, since it extends the trusted
    `AbiMatch` text. PR C's "Statement change (needs Kim)" section
    describes it.
  Met in PR C1: `Step.abiEvents` (one step, under its `EmitsOK`
  premise) and `openLTS_abiEvents` (every trace from startup, the form
  for an execution; `Proof/CStep/AbiEvents.lean`) show that no reachable C step's label is
  `forbidden` or carries an `unread` value (only a call in's arguments,
  which the environment chooses, may) in an `extCall`'s arguments, a
  `retOut`'s result, a volatile access or an `asm` input (a C value,
  `Val`, has no `unread` at all, so none is stored); an `unread`
  argument fails `OfAbiList` (or `InArgs.mem`'s `OfAbi`), which decodes every incoming argument
  before the callee's body starts, whether or not the body reads it
  (the parameter's conversion from its incoming type, a K&R `float`
  from a `double`, then binds it, C17 6.9.1p10), so for a covered call in
  of the required shape (`CallInShape`) it is `EnvViolation.callIn`, unless a read among
  the bundled operations disagrees with memory before any violation,
  which makes the response impossible; TRUST.md's *Calls in* list has the line.
  `extCall`s of uncovered types are outside the domain, through the
  compiler, not the C semantics. The C semantics can emit an `extCall`
  with a fixed aggregate argument or result. `noAbiTy` only checks
  floating types and `VarAggs` only variadic arguments, so neither stops
  it. PR C therefore makes the gate explicit: the compiler refuses a call
  to an external whose type is not `SigCovered .outbound`. The theorems are about compiled units,
  so such a unit is outside them by the compiler's refusal (Codex's sixth
  review of PR #230). `SigCovered .outbound` (calls out) and `DefCovered`
  (calls in) are the one place the domain is narrowed. Each new case of
  `AbiMatch` widens them in the same PR.

**Open for PR C** (settled against the code in PR C's review):

- **Call-ins at non-exported entries (blocking follow-up on #248).**
  *Ruled by the coordinator during PR C2's planning (option a): closed
  as by design.* A machine call in at an address that is no function's
  entry (the middle of a function), or at a static function's entry
  that the environment has not obtained when the call's eligibility is
  checked (its block unshared in that memory), is the environment's
  violation, matched by the canonical `callIn fa [] ops stackLo (Abi.inWitness d)` (`CallInTarget`
  fails). `AbiMatch` compares the address and the ordered operation
  lists of the canonical event; eligibility, and whether the
  source has the event, are `C.EnvViolation`'s, which checks the
  operations in order (`C.Mem.EnvOps`, `C.Mem.EnvBadOps`), as for every call in
  of an admissible shape (`CallInShape`, which a call in to no target
  always meets; a wrong-shaped response to a covered target is
  impossible whatever its operations): a read reporting the wrong value
  of a live shared byte before any operation that is the environment's
  violation makes the response impossible (no C response matches); an
  operation that is the violation (`EnvBadOps`) before such a read
  leaves the call the violation, matched by the same event. The environment cannot have obtained such an address from our
  units by name (C17 6.2.2p2–3: an identifier with internal linkage
  names the same object or function only within its unit). A static function whose block is shared (its
  address escaped to the environment, a comparator passed to `qsort`)
  and whose definition is not variadic is `CallInTarget`, so a call in
  to it is related to its definition: covered (`DefCovered`), it keeps
  the guarantee, subject to the environment's contract; uncovered, it is
  `callInUncovered`. A shared variadic definition stays the no-target
  violation, as every variadic call in is (§8, the domain). PR C2c
  documents this in TRUST.md. The rest of this item is the earlier
  analysis, superseded by this ruling.
  Until C2 the target's labels are C events compared with `Eq`, and the
  trusted `Open.entriesOf` lists static functions as entries, so the
  machine may call in at a static function's address with register
  arguments. The C semantics has no callee there unless the environment
  saw the address (`CallInTarget` fails), so §3's canonical payload
  would leave such a call no source event. PR C1 therefore keeps main's
  rule: where `CallInTarget` fails, a call in with any arguments is the
  environment's violation (`CallInShape`'s no-target arm, named in
  `EnvViolation`'s docstring "call-in at a non-exported entry; removed
  by C2 via AbiMatch"). It is excused, but explicit in the violation
  list. The lower languages do the same where no function is, and call
  in at any function of the units. C2 must turn this violation back
  into a real guarantee. §3's canonical `callIn fa [] ops stackLo (Abi.inWitness d)` does not do
  that by itself: it is still the environment's violation, which excuses
  the rest of the trace. So C2's design must say how a machine call in at
  a static function's address is matched, for example by the target
  model offering no entry there. This item stays open until it does.
  Narrowing `Open.entriesOf` to exported functions instead was
  ruled out: it shrinks the trusted target model, so the theorem would
  quantify over fewer environments without the statement showing it.

- how the target lets the callee change its stack-argument area, and only
  that, without signatures (above);
- `C.Event.forbidden`'s exact form, and the theorem that no C step emits
  it. *Settled in PR C1 and C2a:* a constructor with no fields, proved
  never emitted on a trace from startup (`openLTS_abiEvents`; for one
  step, `Step.abiEvents` from a state whose pending events are the
  units', `EmitsOK`) (C1); `AccsMatch.forbidden` matches
  an access that touches a range of `volRanges` to the one-event
  suffix `[.forbidden]` of the instruction's block, after the events
  of the accesses before it (C2a).
- an instruction-kind tag on `X64Event.mem`, checked by `EvMatch.mem`, so
  that after the switch only an `xchg` may collapse a machine read and
  write of the same span of a static volatile object (in `volRanges`)
  into one source volatile write; an instruction that makes only the
  matching write needs no exception, and outside `volRanges` the read is
  an extra access §7 already allows (#149 §4, its Codex round 85).
  *Settled in PR C2a:* `X64Event.mem (xchg : Bool) accs`, and
  `AccsMatch X xchg`'s case `xchg` takes a read and then a write of one
  span, of the value's width, to one volatile write of the bytes
  written, only when the tag is set. Which instructions set it is the
  target's: since PR C2c, an `xchg` with a memory operand
  (`Open.xchgAt`). A volatile
  atomic exchange (`C.Event.volRMW`) had no case until A5-1c-i
  (docs/design/ATOMICS.md), which adds `AccsMatch.rmw`: an instruction's
  read and then write of one span to one `volRMW`; the intake still
  refuses every atomic operation;
- the TLS base of a spawned thread (`fsBase`): *concurrency work, not
  PR C's.* The planned form is carried by the operation itself on both
  sides, `EnvOp.spawn t base`: the source picks the base and the
  target's must match, through the ordinary comparison of operations
  (#149 §4, its Codex round 86, which replaces round 85's machine-only
  `tls` field on `envStep`). Today the operation is the fieldless
  `EnvOp.threadStart`, which is always the environment's violation in
  the C semantics (`EnvBadOps.threadStart`: one thread, whose
  thread-local instances a new thread cannot get), and has no rule in
  the target's `Open.Ops`.

## 5. Traces through the relation (`VerifiedCCSpec/Sem/Match.lean`, trusted defs; proofs in `VerifiedCCSpec/Sem/MatchSim.lean`)

Generic over `EM : τ → List σ → Prop`, where a target event matches a block
of source events, possibly empty:

```lean
/-- `Chop EM tt ts`: ts is the concatenation of blocks, each matched by one event of tt. -/
inductive Chop (EM) : List τ → List σ → Prop
  | nil : Chop EM [] []
  | cons {t b tt ts} : EM t b → Chop EM tt ts → Chop EM (t :: tt) (b ++ ts)

/-- A prefix of bt is chopped to an extension of ts: a bad prefix may end inside the last block. -/
def Beh.HasPrefixBy (EM) (bt : Beh τ) (ts : List σ) : Prop :=
  ∃ tt ts', bt.HasPrefix tt ∧ Chop EM tt ts' ∧ ts <+: ts'

def Beh.SameBy (EM) : Beh τ → Beh σ → Prop
  | .term tt, .term ts | .trap tt, .trap ts | .diverge tt, .diverge ts
  | .stuck tt, .stuck ts | .ub tt, .ub ts | .envBad tt, .envBad ts | .fault tt, .fault ts => Chop EM tt ts
  -- one block assignment b for the whole infinite trace (not a chopping per prefix)
  | .react tt, .react ts => ∃ b, (∀ i, EM (tt i) (b i)) ∧
      (∀ k, concatUpTo b k = streamTake ts (concatUpTo b k).length) ∧ ∀ n, ∃ k, n ≤ (concatUpTo b k).length
  | .react tt, .diverge ts => ∃ b, (∀ i, EM (tt i) (b i)) ∧ ∃ k, concatUpTo b k = ts ∧ ∀ i, k ≤ i → b i = []
  | _, _ => False

def Beh.ImprovesBy (EM) (bt : Beh τ) (bs : Beh σ) : Prop :=
  Beh.SameBy EM bt bs ∨ (∃ ts, (bs = .ub ts ∨ bs = .envBad ts) ∧ bt.HasPrefixBy EM ts) ∨
  (∃ tt ts, bt = .fault tt ∧ Chop EM tt ts ∧ bs.HasPrefix ts)

def RefinesBy (EM) (T : LTS τ ε₁) t (S : LTS σ ε₂) s : Prop :=
  ∀ bt, Behaves T t bt → ∃ bs, Behaves S s bs ∧ bt.ImprovesBy EM bs
```

A source that goes wrong after `ts` permits a target whose event made `ts`
and more in one block: one instruction making two volatile accesses, the
first of which is the source's last event before undefined behaviour
(`HasPrefixBy` asks only for an extension of `ts`). An infinite trace is
matched by one assignment of blocks to all its events. Matching each prefix
on its own is not enough: different prefixes could be chopped
incompatibly, matching a source trace that no single assignment makes
(Codex's first review of PR #230).

The `react`/`diverge` case is for a target loop whose events are all erasable
accesses (a loop that spills), against a silent source divergence. With
`EM t b := b = [t]`, the definitions reduce to today's: `Beh.improvesBy_single_iff` (`VerifiedCC/Sem/MatchTests.lean`)
(`Improves ↔ ImprovesBy (· = [·])`) is proved. The untrusted part is
`BSimBy`, a backward simulation whose step clause matches a label `some t` by
a source `Star`/`Plus` over a block `b` with `EM t b`, or by a source
that goes wrong after a prefix of such a block. A simulation needs that
second case for a step whose block the source only starts before
undefined behaviour (Codex's second review of PR #230). It also includes
`BSimBy.refines` (the generalisation of `BSim.refines`) and
`RefinesBy.trans_refines` (target `RefinesBy`, then source `Refines`, gives
`RefinesBy`) for the composition in `Main/Compose.lean`.

## 6. The statement change (Correctness.lean)

```lean
/-- The boundary's ABI context: the link's symbol addresses and the static volatile ranges. -/
def abiCtx (units) (L) (st) : Abi.Ctx :=
  { addr := Open.addrNat L, volRanges := Open.volRangesOf L st (ifaceOf units) }
-- RefinesStatement:
-      Refines (Open.lts (Open.image L st (ifaceOf units))) (Open.init s₀) (C.openLTS (srcOf units) E) c₀
+      RefinesBy (Abi.EvMatch (abiCtx units L st)) (Open.lts (Open.image L st (ifaceOf units))) (Open.init s₀)
+        (C.openLTS (srcOf units) E) c₀
-- NoStuckStatement:
-        ∃ bs, Behaves (C.openLTS (srcOf units) E) c₀ bs ∧ bt.Improves bs ∧ ∀ tr, bs ≠ .stuck tr
+        ∃ bs, Behaves (C.openLTS (srcOf units) E) c₀ bs ∧ bt.ImprovesBy (Abi.EvMatch (abiCtx units L st)) bs ∧
+          ∀ tr, bs ≠ .stuck tr
-- SafeStatement:
-          (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix tr) ∨ ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)
+          (bt.SameBy EM bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy EM tr) ∨
+            ∃ tt tr, bt = .fault tt ∧ Chop EM tt tr ∧ bs.HasPrefix tr)   -- EM := Abi.EvMatch (abiCtx units L st)
```

`ifaceOf`'s docstring loses the function signatures and entries. What
remains is the objects, the volatile objects, and `extNames`: the names of
external functions our units declare and call. The loader's placement check
needs those names to catch a C function declaration that resolves to a
foreign data symbol (§3; Codex's eighteenth review of PR #230). The module docstring's sentence "their conformance to the
calling convention is the target lifting's (trusted)" becomes "… is
`Abi.AbiMatch`'s (trusted)". Every PR that touches this text puts the full
diff at the top of its body under "Statement change (needs Kim)".

## 7. Volatile accesses

### Design

The table is untrusted (PR E; until it lands, the table's fields stay in
the trusted link text, unread by any step):
- `Link.VolAcc`, `Component.vols`, `ownVols`, `Linked.vols` and
  `Object.vols` leave the spec.
- The compiler's `Backend.X64.Obj` keeps its table, as a compiler-side field
  that `toObject` forgets.
- `Target.ImageCheck` verifies each entry against the linked bytes. An
  entry names an instruction at a label and the index of the access within
  it, and that access has the listed kind and width. So one `add [m], 1`
  realises both events of `v += 1`, as entries 0 (the read) and 1 (the
  write) (Codex's fifteenth review of PR #230).
- The emission proof uses the table to know which instruction realises which
  source `vol` event.

The trusted guarantee is in `AccsMatch`:
- **Missing or reordered accesses:** every source `vol` event (static,
  automatic, or `*(volatile T*)&x` on a plain `x`, which the C semantics keeps
  volatile as GCC does, decision 50) must be matched in order by a target
  access with the same kind, address and bytes, and every source `volRMW`
  event by one instruction's read and then write of one span, at its
  address, with its old and new bytes (`AccsMatch.rmw`).
- **Extra accesses:** a target access that matches no source event must not
  touch a static volatile range (`volRanges`, from the source and the
  link); one that does ends its block with `C.Event.forbidden`
  (`AccsMatch.forbidden`, §4).
- **The `xchg` exception (PR C; #149 §4, its Codex round 85).** One
  `xchg`'s read and write of the same span of a static volatile object
  may match one source volatile write, through the instruction-kind tag
  `EvMatch.mem` checks (`AccsMatch.xchg`, PR C2a; the tag set by
  `Open.xchgAt`, PR C2c). No other instruction may, and a plain matching
  write needs no exception. Outside `volRanges` (an automatic volatile
  object) the exception is not needed: the read is an extra access, which
  `AccsMatch.skip` already allows.

- **Objects, not just addresses** (Codex's twenty-eighth review of PR
  #230). A `vol` event names an address. `ImageMem` fixed the
  addresses of revealed blocks only, so the source could reveal one
  unshared `static volatile int` at another's linked address, and a
  target reading the wrong object still matched. *Ruled during PR C2's
  planning (option a): the remedy is #29's*, which pins the block of
  every static object whose label the link places, revealed or not, to
  that address with recorded
  placement facts (`Main.pins`). #29 is done (ledger decision 49:d):
  `ImageStart`'s memory carries the pins (`Main.pin`). The set of
  volatile objects is the one `volRangesOf` already takes from the
  source and the link, and the guarantee for an unshared static volatile
  object is per object over the bytes of its range inside its pinned
  block (for an object of no C size the range is the symbol's extent,
  `volsFit`, which need not be the size of the block
  `C.InitBlock.objEnv` gives it, and the bytes past the block are
  matched by address only; before #29 it was per address, a TRUST.md
  Known restriction from PR C2c on); the slice refuses `volatile`, so no
  compiled unit has one.

So the guarantee is exact for the static volatile objects
`Open.volRangesOf` selects (those our units define, or declare and use;
a foreign unit's own `static volatile int`, which no compiled unit
declares, gets no range, so extra accesses to it are not excluded), per
object since #29 on the bytes where a selected range and its object's
pinned block overlap (above; a target access outside every selected
range is not excluded), with the `xchg`
rule:
no extra, missing or reordered accesses, *on the part of the trace that is
matched*. Two exceptions from §5 apply as they do to every event. A target
that faults, as permitted, makes none of the source's later accesses. If
the source goes wrong after the first access of a multi-access
instruction, the rest of that instruction's block is unconstrained
(`HasPrefixBy`). For automatic volatile objects, and
for volatile accesses to non-volatile objects, the target may make extra
accesses. That is the model's chosen guarantee, not something C17
grants: an access to an automatic volatile object is a volatile access
too (C17 5.1.2.3p6), and an extra one is a further observable access,
even when the object's address never escapes. C17 6.7.3p7 leaves what
constitutes an access to the implementation; this model's guarantee
covers, against extra accesses, exactly the static ranges `volRangesOf`
selects. Its limits are those of that selection: an automatic volatile
object, a volatile access to an object not defined volatile
(`*(volatile int *)&x`), a foreign unit's own static volatile object no
unit declares (before #29, also an unshared static volatile object as
an object rather than an address, above). This is the P3 audit's "(a)
without a table". It compares
target accesses only with the static ranges, never with source-volatile
addresses tracked along the trace, which is the cost 50:b wanted to avoid.

A volatile read-modify-write (`v += 1`, in decision 26's order) may match
one `add [m], 1`, whose `OutA` lists a read and then a write.
The source's step for it (`Step.volRMW`) makes a volatile read event
and then a volatile write event (`SemTestsVolRMW.vol_add_step_trace`),
and `Abi.AccsMatch` matches the two accesses to them, one `vol` case
each (`AbiTests.evMatch_rmw`, on a given list of accesses); before C2c,
the target's `Step.vol` refused such an instruction. The two halves are
tested apart: no test yet takes the accesses of an actual `add [m], 1`
step through `Open.memLabel` into `Abi.EvMatch` (#840).

Before C2c, while the compiler had no volatile objects (`NoVol`), an
ordinary instruction's step was silent. From C2c an instruction's
accesses form one `mem` label. The ranges are the link's, not one
unit's: `Correctness.abiCtx` takes them from every unit of the
statement (`Open.volRangesOf`), so a unit with no volatile object still
runs beside the volatile objects another unit defines, and an unmatched
access of its own to one of them ends its block with `forbidden`, not
`skip`. Only when the context's `volRanges` is empty does `AccsMatch`
erase every access that performs no source volatile event (`skip`), so
that matching such an instruction against an empty block of source
events asks only that the label be a `mem` event (or that there be
none). A volatile access the source does make, such as
`*(volatile int *)&g` to an ordinary `int g`, is still a source event,
matched by `vol` whatever the ranges.

From PR C2c, `Open.lts` makes one `.mem xchg accs` event per instruction
of ours that makes data accesses (`Open.memLabel`), holding all of that
instruction's accesses in order; an instruction with none is silent.

### Draft replacement for PLAN.md *Volatile accesses* (Kim's text, not edited by me)

> - **Volatile accesses.** Each volatile access is an event with its address,
>   width and value. The target semantics depends on the machine, the link,
>   and the loader's record of which objects the units share. It does not
>   depend on the source's signatures or on matching events to the ABI.
>   On calls *in* it keeps the ABI's signature-independent entry guards
>   (stack alignment, a clear direction flag). On calls out, `AbiMatch`
>   checks them, so a misaligned call out is an unmatched machine event. Each
>   instruction of the compiled code that makes data accesses is one target
>   event, holding those accesses in order, each with its address, width and,
>   when determined, its bytes. The one trusted ABI relation (`Abi.EvMatch`,
>   through `Abi.AccsMatch` for such an event) requires every source
>   volatile access to be matched, in order, by a target access with the same
>   kind, address and bytes. A target access matched by no source event must
>   not touch an object defined volatile with static storage duration, whose
>   ranges come from the source and the link. The compiler still emits a table
>   from each volatile access to the instruction that performs it, and the
>   linked-image check verifies it. The table is a proof aid and is not part
>   of the trusted base: ordinary and volatile accesses can use identical
>   instructions, so the table is how the proof knows which is which.
>   Accesses to automatic volatile objects, and volatile accesses to objects
>   not defined volatile (`*(volatile int *)&x`, which stays volatile as in
>   GCC), are matched in order, but the target may make further ordinary
>   accesses to them.

## 8. `va_list` as an abstract cursor (C semantics)

**Superseded (2026-12-20).** PR F's abstract cursor is superseded by the
layout semantics (coordinator ruling 2026-12-20, Quake Q4): the C
semantics keeps the psABI's concrete `va_list` and argument areas
(`Varargs.lean`, docs/C-SEMANTICS.md, *Variadic functions*), extended to
the SSE class by Q4-1, and the rest of this section is history. #489's
requirements are re-homed to docs/C-SEMANTICS.md, *Variadic functions*:
the byte read of a live `va_list` stays defined (the bytes are ordinary
memory; row `c17-166`), the saved-bound check is `VaShape` (unchanged),
and the return without `va_end`, the `va_end` in another function, the
`va_start`/`va_copy` reinitialisation and the list after a call that was
given it are the model choices there (rows `c17-49` to `c17-51` and
`c17-54`). Nothing below
binds the C semantics; its matching requirements, if any survive the
layout semantics, belong to the boundary work that passes a `va_list` to
the environment.

This section records the decisions and the requirements PR F must meet.
The detailed matching rules are settled against real code in PR F's own
review ("Open for PR F", below; coordinator's ruling during PR #230's
review).

**Decisions.**

This section's items are filed as #489, a decision-72 constraint on PR F.

- **Activation.** A variadic activation records its abstract arguments,
  `List VaArg` (unit, promoted type, value), which already exists. The
  `internalVa` rule loses `vaLayout`, `vaFixed`, the 176-byte register save
  area and the overflow-area blocks.
- **Cursors.** One own Mem field replaces `vaSlots` and `vaLive`. It holds
  a cursor table keyed by the location of the `va_list` object. Each
  cursor has a token, the remaining arguments, and a state: *live*,
  *spent*, *expired* or *ended*. **Records are never removed**, only
  moved between states. So "no record at this location" always means our
  code never started or copied a list there (Codex's twenty-third review
  of PR #230). *Ended* is final until a new `va_start` or `va_copy` at the
  location. Activation exit takes live and spent cursors to expired. A
  write over the bytes takes a live cursor to spent. Neither changes an
  ended record, so no second `va_end` is ever allowed without a new start
  (Codex's twenty-fifth review of PR #230).
  c17-profile adds no ghost component, so the field is ours.
- **`va_start`** writes a fresh token as the object's bytes and records a
  live cursor with the activation's arguments. **`va_arg`** needs a live
  cursor whose token the bytes still hold. It pops and type-checks the head
  (`VaArgOK`, unchanged), and keeps today's saved-bound check (`VaShape`):
  where both the recorded type and the retrieval type have a known array
  bound at a dimension, the two must be equal (a retrieval type with no
  bound there, `int (*)[]`, compares nothing and stays defined, C17
  6.7.6.2p6), so `&row` for an `int row[3]` passed through
  `...` and retrieved as `int (*)[n]` with `n == 2` stays undefined (C17
  6.7.6.2p6, 7.16.1.1p2), and its regression test carries forward
  (#489). **`va_copy(d, s)`** needs a live cursor at `s`
  and installs a cursor and a fresh token at `d` together. **`va_end`**
  needs a record that is not *ended* (live, spent or expired) and makes it
  ended. Whether `va_end` is still owed is independent of whether the
  cursor can supply arguments: an expired cursor in a global can still be
  ended, as the current `Mem.vaLive` allows, while `va_arg` on it stays UB
  (Codex's twenty-fourth review of PR #230). A stale token, a
  cursor that is not live, or no argument left is UB for `va_arg`
  (C17 7.16.1.1p2). So is a missing record on an object of our own. A
  missing record on an object in environment memory is `envBad` (below).
- **Lifetime.** A cursor belongs to the variadic activation whose
  arguments it holds. When that activation ends, its live and spent
  cursors become *expired*, the original and every `va_copy` alike, and
  ended ones stay ended: `va_arg` on an
  expired cursor is UB, wherever its object lives,
  as today, where the backing blocks are in the activation's cleanup scope
  (`CallStep.internalVa`, `Red.vaArgReg`/`vaArgOvf`). This holds whether
  or not `va_end` is still owed, for a `va_list` kept in a global, say
  (Codex's thirteenth review of PR #230).
- **Two separate facts.** Whether a list can supply another argument and
  whether it still needs `va_end` are tracked separately. A write over the
  bytes, the environment's included, invalidates the token. It takes a
  *live* record to spent and leaves any other state as it is, so the
  `va_end` that C17 requires still works (7.16.1p1 and 7.16.1.3p2: each
  `va_start` and `va_copy` is matched by a `va_end` in the same function,
  whatever happens to the bytes; 7.16p3 is the narrower case of a list
  passed to a function that applied `va_arg`) and an ended record stays
  ended.
  Copying bytes never creates a record at a new location.
- **Restriction: outbound calls consume.** A cursor passed to the
  environment is spent when the call returns, whether or not the callee
  applied `va_arg`. This is the model's consumption policy. For
  `vprintf` it is C17's own rule: the library function invokes `va_arg`,
  so the list's value is indeterminate after it returns and a portable
  caller cannot rely on it (7.21.6.10p2 and its footnote). For an
  ordinary foreign callee it is "less defined than C17", which makes the
  list indeterminate only if the callee invokes `va_arg` (7.16p3): a
  foreign `void ignore(va_list)` that never does, followed by `va_arg`
  on the list in the caller, is defined C17 and UB in the model (the
  decision-72 example for this restriction). Neither is a claim about the
  callee's physical argument fetches: as an implementation observation,
  glibc's `vprintf("hello", ap)` fetches none, and the list is still
  spent in the model.
- **Restriction: a lent cursor is unusable.** While a call that received
  the list is pending, our code may not touch the object at all. `va_arg`,
  `va_copy` and `va_end` on its cursor are UB in the source, and so is any
  write to its bytes through any lvalue. Reads of them are UB anyway (the
  representation is opaque, below). That includes a callback that reaches
  `ap` through a global (Codex's twelfth and thirteenth reviews of PR #230).
  The environment owns the list until it returns. So requirement 3 below,
  that our writes into a pending footprint are forbidden accesses
  (`C.Event.forbidden`, §4, which keeps the prefix before them), never
  makes a defined source operation unmatchable.
- **The environment never sees an unlent `va_list`.** A live cursor's
  object is not shared with the environment unless it is passed to the
  pending call (lent, above). The C side's `EnvBadOps` makes any
  environment read or write of a `va_list` object's bytes, outside a
  call that received it, a violation (`readBad`/`writeBad`), whatever the
  bytes. This covers an exported global `va_list` read by a foreign
  function that was not given it. So the machine's real ABI bytes, which
  differ from the token, are matched by that violation and never need
  projecting (Codex's nineteenth review of PR #230).
- **Restriction: the representation is opaque.** Reading a `va_list`
  object's bytes through anything but the `va_list` lvalue is UB in the
  model. C17 7.16 gives the representation no meaning, and on the machine
  it changes as `gp_offset` advances while the token does not. GCC
  tolerates `memcpy` of a `va_list`; here it leaves no live cursor, a
  documented "less defined than GCC" point. Two operations must be told
  apart here (decision 72's classification). Copying an initialized
  `va_list`'s representation into an `unsigned char` buffer is defined
  C17 (6.2.6.1p4, 6.5p7, 7.24.2.1p2), and making that read UB is *less
  defined than C17*; using the copy as a cursor is not (7.16 gives the
  bytes no meaning). PR F must either keep the byte read defined (the
  token's bytes) or refuse it at the intake with a named refusal; this
  is tracked, with the `VaShape` requirement below, in #489.
- **Passing `ap` to our own function** (`void f(va_list ap)`) shares the
  cursor, so the caller sees it advanced. That is more defined than C
  (7.16p3), and it forbids no optimisation the compiler plans.
- **Passing `ap` to the environment** gives a new
  `AbiVal.vaList (p : BitVec 64) (rest : List AbiVal)`: the pointer, and
  the remaining arguments as ABI values. It is a pointer for the
  classifier (INTEGER, 64 bits). The `VaListAt` case of `AbiMatch` checks
  `p` in its slot, then the pointee by psABI §3.5.7's algorithm over
  `rest`. `vaNext` and `roundUp16` move there from Varargs.lean.
- **Restriction: inbound `va_list`s (Q4 a).** A call in to a callable
  definition (`CallInTarget` holds) with a `va_list` parameter is
  `callInUncovered`. If `CallInTarget` fails, it is §3's canonical
  `callIn fa [] ops stackLo (Abi.inWitness d)` instead, so the three cases stay disjoint (Codex's
  twentieth review of PR #230). The restriction also covers *indirect*
  handoffs, which no signature reveals. The environment can pass `&ap` as
  a `void *` to a covered callback that casts it back. So `va_arg`,
  `va_copy` and `va_end` on a `va_list` object *with no cursor record*
  that is no object of our units go `envBad` in the C semantics: the
  environment handed us a list it started. The `envBad` step must be
  observable, so that the target's match of it shows the target really
  attempted the operation. Otherwise a target stuck right after the
  callback would match a silent violation (Codex's twenty-sixth review of
  PR #230). Its encoding (an event, or the operation's machine access) is
  PR F's. The object lies in environment memory, which the C memory model
  tells apart from our own blocks. A
  missing cursor on an object of our own is program UB (Codex's
  twenty-first review of PR #230). Where its object lives does not make a
  recorded cursor an inbound handoff: a cursor our code creates, in a
  foreign-defined object too, is subject to the ordinary cursor-state
  checks above (it can still be spent, expired or ended), and no
  more. `va_start` into a writable
  `extern va_list` defined by foreign code, or a `va_copy` there, records
  a cursor, and that record makes our later `va_arg` and `va_end` on it
  ordinary (Codex's twenty-second review of PR #230). Either way the direct case goes `envBad`
  at the boundary and the body never runs, so this is not program UB.
  Coverage has a direction (`SigCovered : Dir → …`, `Dir := inbound |
  outbound`; a call in is gated by `DefCovered`, over the definition's
  body). `.inbound` excludes `va_list` parameters, and `.outbound` admits them through
  `vaList`, so a call out to `vprintf` is covered while an exported
  `myvprintf` of the same type is not. A later `AbiMatch` case can lift
  this, with a queued follow-up.
- **Removed:** from Varargs.lean, `vaRegSaveSize`, `vaGpEnd`, `VaFrame`,
  `vaWords`, `VaPlace`, `vaNext`, `vaFixed`, `VaSlot`, `vaLayout`,
  `Mem.setAt`, `Mem.vaInstall`, `vaListBytes`, `VaCursor`, `VaRegOK`,
  `vaOvfOff`, `VaPtrField`, `VaStarted`, `VaListGet` and `VaEnvArea`. Also
  the `Target.vaList` gating and `VaCallOut`'s layout clause.

**Requirements on PR F's matching rules.**

1. A correct `vprintf` is matchable. Every one of its reads and writes of
   the `va_list` and of the save and overflow areas, in any event reported
   while the call is pending, matches the C side. That includes nested
   pending calls and callbacks.
2. Nothing is excused that should not be. A source response cannot invent
   or hide an operation to reach `envBad` against a conforming machine
   response. Only the machine side is ever projected.
3. The footprint cannot be changed under the projection. Our code's
   writes into a pending call's footprint are `AccsMatch.forbidden`
   accesses (§4), so a miscompiled backing pointer is the compiler's
   failure. The prefix before such a write still matches, for a source
   that goes wrong there.
4. The backing areas are disjoint from C storage the environment may
   access, so no contract-required read is hidden.
5. TRUST.md documents what is projected and the restrictions above
   (coordinator).

**Open for PR F** (from Codex's sixth to twelfth reviews of PR #230;
settled against the code there):

- the projection's exact form: which machine reads are dropped, on which
  events (`envStep`, `callIn`, `exit`, `abort`, `extRet`), and whether
  bytes the environment has written stop being projected;
- how events carry the pending calls' data (C: their arguments; machine:
  the data at each call from the `Ctl.ext` frames), for nested calls too;
- where the backing areas must lie (our pending frames, at or above
  `rsp + 8` at the call), and how disjointness from exposed C storage is
  stated;
- the `AccsMatch` clause that rejects our writes into a pending footprint;
- writes to the save and overflow areas: matched as `writeBad`, or
  rejected.

## 9. Varargs calls (`printf`): the first consumer of `AbiMatch`

The C semantics already makes `extCall "printf" [fmt, promoted args…]`. With
§4, a compiled call is correct if it satisfies the whole `callOut` case of
`AbiMatch`: it reaches the address the link gives `printf`, the registers
and the stack are where `ArgsAt` says, `%al` is as `AlOk` says, the
direction flag is clear and `rsp + 8` is a multiple of 16 (psABI
§§3.2.1–3.2.3, 3.5.7). That needs no table, no variadic metadata and no
interface signature entry; a unit's foreign `printf` declaration still
puts the name in `Iface.extNames`, for the foreign `.text` placement
check (§3). The PR
takes over the varargs-calls WIP (branch `intake-varargs-calls`, `ec65c9bab`,
`/var/tmp/varargs-handoff.md`):

- **Intake.** `Slice.callType`, `Lc.FuncDecl.variadic`, `DeclSigOK`, the
  prefix-aware `declFits`, and at most 6 arguments at first (the
  emitter had no stack arguments; since `call-stack-args`, 22, §4's
  argument window). As built (issue #687), the bound is
  the intake's (`Slice.checkVaArgs`, `slice.call`) and `Typed`'s
  (`Typed.callArity`), not `Bounds`', since the emission proof reads it
  through `Typed`; the trailing arguments are the slice's integer and
  pointer types (since #868, 2026-12-20, also `double`, counted with the
  named floating ones against the eight SSE ones, `Slice.checkVaArgTy`); variadic definitions were refused with their own message
  (issue #335) until varargs-defs PR 1a admitted them (below); and the linked-image check gives a variadic prototype
  its fixed-parameter arity (`ImageCheck.protosOf`, `CUnit.foreignOf`).
- **Emitter.** Nothing new: PR C already sets `%al` before every call
  (`xor %eax, %eax` while there are no SSE arguments; the floats PRs
  replace it with `mov $n, %al`).
- **Proofs.**
  - Rebase the WIP's proof repairs.
  - The remaining WellTyped/Expr `res_call` generalisation and the
    TotalSource `callDeclared` fix.
  - A `printf` call discharges the `callOut` obligations SimCall has had
    since the switch (C2c, `AlOk` included), with C2b's lemmas.
  - The failures the WIP had at `Iface/Mx.lean` and `Assemble.lean` went
    away with C2c, which removed `extOf`.
- **Tests.**
  - The `variadic.c` reject test becomes a definition (since
    varargs-defs PR 1a it is refused for its `va_start`, `va_arg` and
    `va_end`, `slice.expr`).
  - A reject test for more than 6 arguments (`variadic-seven.c`, `slice.call`; since stack arguments, `variadic-many.c`, 23 arguments).
  - Accept fixtures, difftests against GCC, and the `tests/abi` interop
    calling GCC variadic code.
  - Hello world with `printf`.

**Variadic definitions (varargs-defs PR 1a).** The intake admits a
prototyped variadic definition, typed at its named-parameter type
(`Slice.namedType`); the varargs builtins stay refused (`slice.expr`).
A call of one of our variadic definitions is internal: the C semantics
enters it by `C.CallStep.internalVa`, which lays the trailing arguments
out in the psABI's register save area R and overflow area O (psABI
§3.5.7; `C.vaLayout`), and no event crosses the ABI. A call in by the
environment to a variadic definition stays the no-target violation
(§4). The chain keeps the layout:

- The block and flat IRs record the named parameters' offsets,
  `fn.va = some (fvaFixed fn.params)` (`ProgOk.vaFix`); the flat entry
  `FVaEntry` writes the trailing arguments where `fvaLayout` places them,
  before `bindParams`.
- `Mx` does the same over `C.AbiVal` (`Cfg.AVaEntry`, `avaLayout`,
  `avaSize`; `aVaEntry_abi`, `avaLayout_abi`). The call rule records O's
  size in the caller's activation (`vaOut`), and the reservations leave R
  and O out of the bytes they keep the environment off (`FAct.reserved`
  in the flat semantics, `Act.reserved` in Mx; `inVa`, `inOut`): the
  exceptions remove the reservation check on those bytes, so an
  environment access there is no violation of it (`FlatTests`:
  `va_ovf_env_read_unreserved` for the flag, `va_ovf_env_read_run` for a
  read of a mapped O byte with the value the event reports); whether the C semantics allows it is a separate
  matter (`Mem.ReadOK` asks `SharedAt`, and in PR 1a nothing, no
  `va_start`, publishes R or O); `callVaBad` lets a direct call (`.call`) of a
  variadic callee go wrong from a caller without a direct call through a
  variadic prototype (`callsVa`), an added outcome (`callInt` keeps its
  premises; selection rules the case out). An indirect call (`.callInd`) needs no
  such rule: it gives the caller an outgoing area by itself
  (`Frame.callsOut`).
- Emission: R is 176 bytes at a 16-aligned offset of the callee's frame
  (`Frame.vaEnd`), and the prologue spills `%rdi`..`%r9` and
  `%xmm0`..`%xmm7` there, the vector registers by `movaps`
  (`Frame.vaSpill`), after the frame grows and the callee-saved registers
  are saved. O spans the stack-argument area from the caller's aligned
  stack pointer (`fvaSize` bytes, at least one even with no stack
  arguments, as for `vone(x)` in the fixture), in its 128-byte outgoing
  area (§4's argument window): `callsVa` implies
  `callsOut` (by the definitions of `Cfg.Func.callsOut` and
  `Frame.callsOut`), and `callArgsOk`'s caps (22
  INTEGER and 8 SSE arguments) bound O by 16 eightbytes (`va_osz_le`).
  In the emission proof the source call completes after the callee's
  prologue, with R's bytes the spilled registers and O's the caller's
  stack arguments; `vaFixedOk` checks each function's recorded offsets.

Tests: `va_overflow_layout`, `va_overflow_after_named_stack`,
`va_overflow_caps`, `va_entry_example`, `va_entry_every`,
`va_ovf_env_read_unreserved`, `va_ovf_env_read_run`,
`va_call_window_fault`, `va_call_window_fits` and
`retInternal_restores_reserved` (Bridge/FlatTests.lean),
`callInt_window_fault` (Backend/X64/Mx/SemTests.lean),
`callArgsOk_int_caps`, `unitChecks_vaFixed` and
`unitChecks_vaFixed_cursors` (Backend/X64/EmitTests.lean), and
`tests/intake/accept/va-overflow.c`, compared with GCC: a callee with
named `int`, `double`, `int` parameters, called with twelve more INTEGER
arguments, eight of them in O, and seven more `double`s.

## 10. Migration order and PR split

| PR | Content | Trusted? | Statement text |
|---|---|---|---|
| A | `Sem/Match.lean`: the trusted definitions that state refinement (`Chop`, `SameBy`, `HasPrefixBy`, `ImprovesBy`, `RefinesBy`), and the untrusted proof machinery `LblBy` and `BSimBy`, which the guarantee does not assume (sound by `BSimBy.refines`). `Sem/MatchSim.lean`: `BSimBy.refines` and the composition lemmas; direct tests in `Sem/MatchTests.lean` (with `Beh.improvesBy_single_iff`). Nothing uses them yet. | defs yes | no |
| B | `Target/X64/Event.lean` (`X64Event` with `top` and `mainExit`), `Target/X64/Abi.lean` (`AbiMatch`, `EvMatch`, `AccsMatch`, `ArgsAt` with its `top` bound, `AlOk`, `RetAt`), `C/AbiDomain.lean` (`SigCovered` with its direction, `DefCovered`), with only the cases that today's `C.Event` and `AbiVal` can state. Tests of `AbiMatch` against classifier examples (6+ args on the stack, `%al`, `__int128`, SSE), and mutants. Not used yet. The `callInUncovered` case, the canonical non-entry payload and `unread` need C's new constructors, so they come in C (Codex's eighth review of PR #230). So does `ArgsInAt`: without `unread` a call in's arguments are `ArgsAt`'s, a stack slot lying wholly below `top`, and the readable/unreadable split arrives with `unread`. | yes | no |
| C1 | **The C side.** `AbiVal.unread`, `C.Event.callInUncovered` and `C.Event.forbidden`; the shape rule (`AbiShape`, `AbiVal.shape`, `tyShape`, `CallInShape`, `RetShape`), under which a response of the wrong shape is impossible rather than the environment's violation; `DefCovered` as the call-in gate (`EnvViolation.callInUncovered`, and a premise of `Step.callIn`, `callInVol` and `callInUB`, which loses its aggregate and enum premises, now vacuous). `ArgsReadable` is gone: the shape rule takes the argument count and `OfAbiList` the values. `Proof/CStep/AbiEvents` proves that no C step on a trace from startup produces `forbidden`, that none carries an `unread` value but in a call in's arguments (which the environment chooses: such a call in is a violation), and that a `callInUncovered` step goes to `envWrong`. Tests in `C/SemTestsAbiShape` and the slices' tests, with mutants. Done (this section's first PR). | yes | no |
| C1′ | The inner chain's environment rules (Lc, Cfg, Mx) and their preservation proofs (`Proof/Lower/SimEnv` and its counterparts, §11). C1 alone breaks them; C1 and C1′ land together. | no | no |
| C2b | **`%al` before calls out, done early** (coordinator's split (ii)): `alZero` (`xor eax, eax`) before every `call`, direct or indirect, ours or foreign (`Backend/X64/Frame.lean`), proved against the current semantics (`CallState.al` at the call instruction, with `Proof.Emit.al_zero_of_rax` for its low byte; `CallState.al_pushed` at the linked call target, which for an import can be a PLT entry), and the classifier's layout of the slice's INTEGER arguments (`Target/AbiClassify.lean`: `classify_ints`, `argsAt_of_regs`, `alOk_of_al_zero`, for `callOut`'s `ArgsAt` and `AlOk`) and result (`retAt_of_rax`, for `RetAt` at `extRet` and `retOut`). Done (PR #484). | no | no |
| C2 | **The switch**, as first planned; it landed as C2a, C2b and C2c (the rows below), and this row is kept as the plan. Kim reviews its Correctness.lean diff, so the statement text is kept to the trusted text: the event constructors, the canonical `callIn`, `SigCovered`'s direction, `top`. Its "Statement change (needs Kim)" section lists each with a one-line justification. `Open.lean` to machine events, the `Option` bytes (§2; `Abi.liftAccesses`, not `Lift.lean`), the cuts of §3, the boundary, the `xchg` tag on `.mem xchg accs` (§7), the `AbiMatch` cases for `callInUncovered`, `unread` (`ArgsInAt`) and `AccsMatch.forbidden`, Correctness via `RefinesBy`, the closed model, the compiler refusing calls out that are not `SigCovered .outbound`, test migration, TS/TRUST docs. Volatile per §7 with the table still emitted but unused by the spec. It must compose with CHOICE-ORACLE.md §6, which threads the choice oracle through the same statements; whichever lands second rebases. | yes | **yes** |
| C2a | How C2 and C2′ land (coordinator's ruling during their planning), part 1: `Access` with its width and `Option` bytes, `liftAccesses` and its lemma, the `xchg` tag on `X64Event.mem` and its matching rule `AccsMatch.xchg`, `ArgsInAt` with `unread`, `AbiMatch`'s `callInUncovered` case and `AccsMatch.forbidden`. Unused by the statements. Setting the tag on a decoded `xchg` with a memory operand is C2c's. | yes | no |
| C2c | Part 3: the rest of C2 and C2′, `Open.lean` switched in place, with the Correctness.lean diff (ledger 88, approved) as its last commit. Done in this PR, except the removal of `X64.Boundary.arity` and the legacy `extInj` from the open path's `LinkLoaded` (§4), which is deferred to a follow-up (#552); the separate link-time arity gates are C3's. | yes | **yes** |
| C3 | After C2c: `Link.link`'s `noArity` and `Linked.wfErrors`' arity gates, the placement check's reading of `externs`, and the Theorem 1 fields that mirror them (`ForeignFor.arity`, `hasArity`), with their own statement diff. | yes | **yes** |
| C2′ | The rest of the emitter's part: the emission-proof migration (`callOut`'s `ArgsAt` and `AlOk` from C2b's lemmas, with its address, alignment and `df` obligations as today's `extCall`'s; `AlOk` is checked on every call out from the switch on, Codex's fifth review of PR #230) and the Compose/Start migration. C2 and C2′ land together (Codex's ninth review of PR #230), as C2c in the coordinator's split. | no | no |
| D | `printf` calls (§9). Depends on C only. Done (issue #687). | intake text | no |
| D2 | Stack arguments for calls out (`call-stack-args`): §4's argument window (`Open.argWindow`, `Open.envBound`), the outgoing argument area at the frame's bottom, the stores of arguments 7 to 22, `Slice.maxCallArgs` = 22. A callee's fixed parameters stay at most 6 (`Bounds`, the link's arity gate, `ForeignFor.arity`); more than 6 fixed parameters in the intake, definitions taking stack parameters and internal calls passing them (#724) are a later PR (D3); a foreign callee with more than 6 fixed parameters waits for the link's arity gate to be lifted (C3). | yes | no |
| D3 | Stack parameters (`bounds-params`, issue #755): `Bounds.maxParams` = `Slice.maxCallArgs` = 22. A definition's prologue loads parameter `7 + j` (`0 ≤ j < 16`, so parameters 7 to 22) at its width from `[rsp + 8 + 8 j]` at entry (`Frame.stackParamMove`), and an internal call with more than six arguments passes the rest in the caller's outgoing area (`callsOut`). At a call in the event's stack arguments are `ArgsInAt`'s: a readable slot's value bytes, else `unread`, which the arguments of no definition fit, so such a call in is the environment's violation (`Mx.EnvWrong`). A foreign callee's fixed parameters stay at most 6 (the link's arity gate, `ForeignFor.arity`, C3). | yes (the bound) | no |
| E | Volatile table out of the spec into `Backend.X64.Obj` and checked by `ImageCheck` (§7). Depends on C. | yes (removal) | no |
| F | Superseded 2026-12-20 (§8's note): not to be done. Was: abstract `va_list` (§8): Varargs.lean, the Mem field, `internalVa`/`va*` rules, `AbiVal.vaList`, the `VaListAt` case of `AbiMatch`, C-SEMANTICS *Variadic functions*. The intake keeps refusing `va_start`. TRUST.md documents the reads projected out of the environment's operations and the consumption restriction. Depends on C, which switches `Open.lts` to the machine events whose pending `Ctl.ext` frames F's projection reads (Codex's eighth review of PR #230), and on coordination with c17-profile for the Mem field. | yes | no |

A and B can be reviewed while C is in progress. D, E and F are independent
of each other after C (F is superseded, §8's note). Hello world with `printf` needs A, B, C and D. PR C is
L, and lands as C1 and C1′ (the C side, with the inner chain), C2b (`%al`
before calls and the classifier lemmas, early), C2a (the trusted
vocabulary of the switch), then C2c (C2 and C2′: the switch, with the
emission proofs); the others are S or M. The joint landing of C2 and C2′
described in their rows is historical: the coordinator's split made it
C2a, C2b and C2c.

## 11. Proofs that break (PR C)

These sizes are lines in the file, not lines to change. This is the plan
as made before C2c; C2c's commits record what it changed (it kept
`Proof/Emit/IfaceFacts.lean`, for one).

- **`Proof/Emit`, the boundary cases:**
  - `SimCall` (1158): the `extCall` step becomes `callOut`, with obligations
    `ArgsAt`, `AlOk`, alignment and `df`. It is restated through `argBytes`
    and the classifier's layout of scalars: for INTEGER arguments, C2b's
    `Target/AbiClassify.lean` (`classify_ints`, `argsAt_of_regs`,
    `alOk_of_al_zero`) with `CallState.al_pushed` for `%al` in the pushed
    state; C2c deleted `ClassifyAgree`, as `AbiMatch` uses the classifier
    directly. The
    return cases take `RetAt` for a present INTEGER result from
    `retAt_of_rax` (`RetAt none` is `True`, immediate): a foreign result at
    `extRet` in `SimEnv` (`emitSim_extRet`), ours at `retOut` in `SimRet`.
  - `SimRet` (490), `SimCallIn` (541), `SimEnv` (235), `SimEntry` (866) and
    `SimTerm` (612): labels and `retState`/`argState`. The callIn rule no
    longer has `e ∈ entries`. The source side covers a call in at a non-entry
    address by `EnvViolation` (envBad), with a new small lemma in the Mx/Lc
    semantics, whose callIn mirrors `CallInTarget`.
- **`Proof/Emit/OpenRun` (262), `Exec`, `Wp`, `SimBr`:**
  - `OReach` changes from "every step silent" to "every label `none` or an
    erasable `mem`".
  - `hk.noVol.ordinary` goes away. With `volRanges = []`, erasability is
    trivial.
  - About 5 call sites use `.exec … (hk.noVol.ordinary s)`.
- **`Proof/Emit/Correct` (893), `WfSim` (204):** `BSim` becomes `BSimBy
  (EvMatch X)`. Other changes:
  - `fitsRegs` and `ifaceOf` facts are dropped.
  - `IfaceFacts` (98) and most of `Proof/Iface/Mx` (615) are deleted, because
    extOf, entriesOf and their lookup lemmas go.
  - `Assemble` (454), `Gaps` (165), `LinkFacts` (461) and `PlacedLink` (1223)
    lose the `vols`/`extOf` uses (a handful each).
- **`Main/Compose` (601), `Start` (188), `StartMem` (848):** the composition
  becomes `RefinesBy`, then `Refines`, through `RefinesBy.trans_refines`.
  `mainEntry` becomes `L.addr "main"`.
- **The inner chain (Lower, Select, Alloc, Destruct, Linearise, Bridge):**
  its labels stay `C.Event`, compared with `Eq`. But the response-shape
  rule of §4 must hold at every level (Codex's sixth review of PR #230).
  Today `Lc.EnvViolation` can emit `.extRet none []` for a pending `int`
  call and go `envBad`, and the lowering proof (`Proof/Lower/SimEnv`) maps
  it to the identical C event, which PR C's C semantics no longer has. So
  PR C makes the same responses impossible in each intermediate
  language's environment rules, with the same `AbiShape`, and adapts the
  preservation proofs (`SimEnv` and its counterparts down the chain). The
  same holds for `callInUncovered` and the canonical non-entry payload.
- **Untouched:**
  - the Spike, which uses `Machine.lean`'s own LTS.
- **Tests:**
  - `OpenTests` (610), `OpenFloatTests` (371) and `OpenVolTests` (923):
    rewritten against machine events; they check machine steps, or parts
    of the relation (`AbiMatch` for the boundary events, `AccsMatch` for
    the memory events), separately. The composition is
    `OpenLoadedTests`': `id_call_return_chop` chops a concrete loaded
    call/return trace through `Abi.EvMatch` in the statements' context
    (the call in, the `ret`'s stack read matching no C event, and the
    return with its memory snapshot), and `id_retOut_snapshot` refuses
    another snapshot.
  - `Target/OpenIface.lean` and `Target/ClassifyAgree.lean`: deleted in
    C2c (their checks are `AbiTests`', B's, and `Proof/Iface/Mx.lean`'s).
  - `OpenLoadedTests`, `CompiledLoadedTests`, `Foreign{Private,Static}Tests`,
    `DriverTests`, `LinkPipelineTests` and `ImageCheck`: label and
    `ifaceOf` adjustments.

The proof work is more than mechanical. Most of it is in the emission
layer and Compose. The inner chain changes only in its environment rules:
the response-shape rule, `callInUncovered` and the canonical non-entry
payload, with their preservation proofs (`Proof/Lower/SimEnv` and its
counterparts; see the bullet above).

## 12. Coordination with in-flight agents

- **stmt-links** (Theorem 1 link clause, `ForeignFor`). After C,
  `fitsRegs`/arity-≤-6 and `Iface.ext` (gone in C2c) are not boundary facts. The clause
  should not mirror them; its arity fields go in PR C3 (§10). `envRet`
  stays a `Link.link` parameter. Ask them to
  state `ForeignFor` without `AbiSig`, or to land before C so that C rewrites
  it.
- **M6 PIE (#169, #187).** `Ctx.addr` is the one place a symbol's call address
  is resolved. A PLT stub's address is `addr f` in a PIE, so no `Open.lean`
  change is needed for PLT calls. `Boundary.extOutside` must hold for PLT
  stubs, which are foreign (linker-made) pieces.
- **Floats selection.** `AbiSlot`, `abiSlot`, `argVals`, `retVal` and
  `ClassifyAgree` are gone since C2c, and SSE arguments are `AbiMatch` cases via
  the classifier. Float call emission should target `ArgsAt` and set `%al` to
  the SSE count.
- **c17-profile (decision 51, AByte redesign).** (Historical: PR F is
  superseded, §8's note, and `vaSlots`/`vaLive` stay.) F replaces `vaSlots`/`vaLive`
  with one own `Mem` field (c17-profile adds no ghost component, §8).
  Whoever lands second resolves the textual conflicts with c17-profile's
  `undefNext` and `Block` changes. The token in a `va_list`'s
  bytes needs only `.int` bytes, with no AByte change.
- **varargs-calls:** stopped, and I own D.

## 13. Questions (options, recommendation)

- **Q1. Volatile observability.**
  - (a) §7: all accesses are events, one `.mem` event per instruction that
    makes data accesses, holding its accesses in order; extra accesses are
    forbidden only on static volatile ranges.
  - (b) Only accesses touching static ranges are target events, and source
    `vol` events outside them are dropped. This is weaker: accesses to
    automatic objects and `*(volatile T*)&x` could be removed.
  - (c) Track source-volatile addresses along the trace (50:a's cost).
  - **Recommend (a).**
- **Q2. `%al`.**
  - (a) Apply `AlOk` to every external call. The compiler sets `%al` on every
    call (the WIP already does), and `C.Event.extCall` is unchanged.
  - (b) Add `variadic : Bool` to `C.Event.extCall` (about 100 lines in 38
    files) and require `AlOk` only then.
  - **Recommend (a).** It is stricter than the psABI requires, which is
    sound, and it can be relaxed to (b) later.
- **Q3. Memory at a transfer.**
  - (a) The whole data memory snapshot.
  - (b) The stack window `[rsp, top)` only. Then `vprintf` with a `va_list`
    outside the stack needs a C-level restriction.
  - **Recommend (a).**
- **Q4. An environment-started `va_list` passed in.** (Historical:
  settled by the layout semantics, §8's note of 2026-12-20. A callback
  declared with a `va_list` parameter is still outside the ABI domain,
  `DefCovered`; a covered callback given a pointer to the list, through
  `void *`, reads the environment-owned areas under the layout rules,
  `VaEnvArea`.)
  - (a) Restriction for now (envBad via `DefCovered`, which takes
    `SigCovered .in`'s `va_list` exclusion to the body's parameters).
  - (b) Keep `VaEnvArea`-style reading of the environment's bytes, which
    reintroduces layout in C.
  - **Recommend (a).** A later `AbiMatch` case can lift it.
- **Q5.** `ArgState.xmm` keeps the low 128 bits: AVX arguments are outside
  scope. **Recommend:** yes, keep 128.
