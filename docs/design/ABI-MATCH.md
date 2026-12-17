# One trusted ABI relation at the boundary (decision 50:b)

Status: design note, for the coordinator's approval before any shared or
trusted definition changes. Decision: `.decisions/resolved/50-target-machine-only.md`
(50:b). Background: `.decisions/design-audit-2026-12-17.md`, sections P3 and P6.

## 1. Goal

Today, three things the compiler emits or the source declares decide what a
target run means:

- the volatile table (`Object.vols`, `Link.Linked.vols`, `Open.Image.vol`);
- the per-feature boundary exclusions computed from source signatures
  (`Open.extOf`, `Open.entriesOf`, `AbiSig.fitsRegs`, `Boundary.arity`,
  `Boundary.entryArity`);
- the System V `va_list` layout inside the C semantics (`Varargs.lean`,
  `Mem.vaSlots`, `Mem.vaLive`).

After this work:

1. `Open.lts` is labelled by **machine events** (`X64Event`). A call leaving
   our code carries the target address, the argument registers, `%al`, `rsp`
   and the memory. A return carries `rax`, `rdx`, `xmm0` and `xmm1`. Every data
   access by our code carries its address and bytes.
2. **One trusted relation**, `Abi.EvMatch`, built on `Abi.AbiMatch : C.Event →
   X64Event → Prop`, says how C events appear on the machine: the psABI
   classification (the shared classifier `X86Asm.Call.classify`), the `%al`
   rule, stack argument layout, return registers and volatile accesses.
   `Beh.ImprovesBy` and `RefinesBy` compare traces through it. A new ABI
   feature is a new case of `AbiMatch` in one file.
3. `va_list` is an abstract cursor at the C level. Passing `ap` to the
   environment is a case of `AbiMatch`.
4. The volatile table stays, but it is untrusted: the compiler emits it, the
   linked-image check verifies it, and the spec does not mention it.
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

inductive Access where
  | read  (addr : Nat) (bytes : List (BitVec 8))   -- the bytes this access read, when it was made
  | write (addr : Nat) (bytes : List (BitVec 8))   -- the bytes this access wrote

inductive X64Event where
  | callOut (pc : Nat) (a : ArgState)              -- our code reaches pc outside our .text
  | extRet  (r : RetState) (ops : List EnvOp)      -- the environment returns
  | callIn  (pc : Nat) (a : ArgState) (top : Nat) (ops : List EnvOp)  -- top: the free stack's end
  | retOut  (r : RetState)                         -- control reaches the innermost call in's ra
  | mem     (accs : List Access)                   -- the data accesses of one instruction of ours
  | envStep (ops : List EnvOp)
  | exit (status : BitVec 32) (ops : List EnvOp)
  | abort (ops : List EnvOp)
```

Each access's bytes are those of that access when it is made, not the
memory before or after the whole instruction (§3, `exec`). The same holds
for accesses made before a fault. (The implementation carries
`MachineData`, registers and data memory, in place of `ArgState`/`RetState`.)

The memory snapshot `ArgState.mem` is a machine fact. It is what lets
`AbiMatch` read stack arguments and a `va_list` that is not on the stack.
The audit's "bounded stack window" is the restriction of this snapshot to
`[rsp, top)` (Q3).

## 3. `Open.lean` after the change

**Steps** (the machine, the guard and fault rules, and `Ops`/`EnvMem`/`Scribble` stay as they are):

- `exec`: an instruction of ours (`pc` in our `.text`, `ourText I`, from the
  link's pieces). The label is `none` if the step makes no data access, and
  `some (.mem accs)` otherwise. Each access's bytes are taken when the
  access is made, not from the memory before or after the whole
  instruction. A `rep movsb` from `a` to `a + 1` reads at `a + 1` the byte
  its first iteration wrote. So the lifting (`Lift.lean`) records, with
  each granted access, the bytes it read or wrote, including the accesses
  made before a later fault (Codex's first review of PR #230). `Ordinary`, `NoVolTouch`, `FaultOk`,
  `VolMatch`, `Image.vol` and `Step.vol` are deleted.
- The fault rules (`guard`, `trap`, `hwFault`, `unimpl`) carry the accesses
  made before the fault in the same way. This removes the special cases of
  PR #142.
- `callOut`: in a `run` state, `pc ∉ ourText`, and `pc` is not the innermost
  call in's `ra`. `load64 rsp = some ra` and the stack bounds hold (needed for
  the pending frame). The label is `.callOut pc (argState s)`. The pending
  `Ctl.ext sv ra dest` has no signature slot. It keeps the call's
  destination `dest` (`.at pc`, a machine fact; `.noReturn` for the closed
  model's frame after `main`, below), so the closed model's `CStep` can
  still refuse a return from `exit`. After an `atexit` callback, the wait
  state's `pc` is the callback's return address, so it is no substitute
  (Codex's ninth review of PR #230). Alignment and `df = false` move into
  `AbiMatch`.
- `extRet`: as now, labelled `.extRet (retState d') ops`.
- `callIn`: the environment transfers to any `pc ∈ ourText`, with a return
  address satisfying `ForeignRet`. It is labelled `.callIn pc (argState d') (bound I ctl) ops`.
  `bound I ctl` is the end of the stack the environment may use: our
  pending frames, if any, lie above it. The event carries it so that
  `ArgsInAt` reads a callback's stack arguments only from the free stack.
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
  variadic, such as a private `static int f(int)`. So the shape rule gives
  every such call one canonical payload, `callIn fa [] ops`, with the
  environment's `ops` checked as now. It is a violation, and it matches
  the machine call uniquely (Codex's sixth and seventh reviews of PR
  #230). The three cases are disjoint:
  - `¬ CallInTarget`: the canonical `callIn fa [] ops`;
  - `CallInTarget` but not `SigCovered .in`: `callInUncovered fa ops`;
  - otherwise, `callIn fa vs ops` with the callee's shapes.
- `retOut`: as now, labelled `.retOut (retState s)`.
- `exit`, `abort`, `envStep`, `envIdle`: unchanged, apart from the label type.

**Removed from the trusted base:** `AbiSlot`, `AbiSig`, `AbiSig.fitsRegs`, `Entry`,
`Iface.ext`, `Iface.entries`, `Image.ext`, `Image.entries`, `Image.vol`,
`abiOf`, `sseOf`, `xmmArgs`, `argValsIn`, `argVals`, `retVal`, `abiSlot`,
`abiSig`, `extOf`, `entriesOf`, `Boundary.arity`, `Boundary.entryArity`,
`Boundary.entryFetch`, `Ordinary`, `NoVolTouch`, `FaultOk` and `VolMatch`.
`VerifiedCC/Target/ClassifyAgree.lean` and `OpenIface.lean` become obsolete,
because `AbiMatch` uses the classifier directly.

**Kept:**
- `Iface.objs`, `Iface.objAligns`, `objsFit` and `declsFit`: loader facts
  about foreign objects.
- `Iface.vols`, `volsOf`, `volRangesOf` and `volsFit`: the static volatile
  ranges, which are taken from the source and the link, not the compiler.
  They feed `Abi.Ctx.volRanges`, not `Open.lts`.
- `ForeignRet`, but stated against the link's foreign function symbols
  and `Iface.extNames`' addresses, instead of `Iface.ext`. A
  source-declared callee placed in foreign `.text` whose link symbol is not
  marked as a function is still no return address. Otherwise a callback
  returning there, which then calls `f`, would have `callOut` disabled
  (its `pc` is the return address) and `retOut` unable to fire (Codex's
  eleventh review of PR #230).
- `Boundary` reduced to `foreignInCode`, `guard`, `extInj`, and a new
  `extOutside`: every foreign function symbol lies outside `ourText`.
  `extInj` (distinct foreign functions at distinct addresses) stays,
  independent of arity. `C.InitMem` gives each symbol its own block, and
  `ImageMem` pins each to its link address, so two labels at one byte
  would leave no `ImageStart` witness. `LayoutGaps.disjoint` relies on it
  (Codex's eighth review of PR #230).
- The foreign-code placement check (`declsFit`'s foreign `.text` check)
  takes the link's foreign function symbols *regardless of arity*. Today
  it reads `Link.link`'s `externs`, which keeps only symbols with an
  arity, and PR C lets arity be missing. So otherwise a function symbol in
  a foreign `.data` piece would pass, and a jump there would be a
  `callOut`, not a failed fetch (Codex's eighth review of PR #230).
  The check also keeps its source-derived half, without arity: every
  function our units declare and call externally must be placed in
  foreign `.text`. `Iface.ext` shrinks to `Iface.extNames`, the names of
  those declarations, which `ifaceOf` takes from the source. It carries no
  signatures. A unit that declares `f` a function while the foreign side
  defines `f` as an object in `.data` is still caught. Otherwise a jump
  there would be a `callOut` that `AbiMatch` matches to `extCall "f"` by
  address alone (Codex's tenth review of PR #230).

The closed LTS (`CStep`) boots at `L.addr "main"`. The `int main(void)`
restriction, which `Open.CStep.boot` checks today through `mainEntry`'s
signature, moves to the closed theorem's applicability condition. That is
`C.MainDef`, which already accepts only that signature, so
`int main(int x)` is outside the theorem rather than booted with an
arbitrary `%edi` (Codex's eleventh review of PR #230). The frame `exitCtl`
pushes for the return from `main` has an explicit no-return marker in
place of a destination (`Ctl.ext`'s `dest` is `.noReturn` or `.at pc`).
So an image with no `exit` symbol, such as `int main(void) { return 0; }`,
still enters exit processing (Codex's tenth review of PR #230). An
explicit call to `exit` has `dest = .at pc` with `pc = L.addr "exit"`,
from which `CStep` refuses a return as now. On return from `main`, `CStep.mainRet` makes the C
event `extCall "exit" [status]` from `%rax` without executing a call.
So its machine label is a dedicated `X64Event.mainExit (status : BitVec 32)`,
and `AbiMatch` has the one case
`.extCall "exit" [.mk 32 s], .mainExit s' => s = s'`. It is not a
`callOut`, which would read the status from `%rdi` and check the call
entry's state (Codex's seventh review of PR #230).

## 4. `AbiMatch` (`VerifiedCCSpec/Target/X64/Abi.lean`, new, trusted)

It imports `X86Asm.Call.Classify` (lean-verified-asm, already a declared
dependency, so `scripts/spec-imports.sh` accepts it). The classifier joins the
trusted base, which docs/TRUST.md records.

```lean
structure Ctx where
  addr      : String → Option Nat      -- Open.addrNat L: the link's symbol addresses
  volRanges : List (Nat × Nat)         -- Open.volRangesOf L st (ifaceOf units)

/-- The classifier's type of one C-level argument value. Scalars only for now;
`agg` and `vaList` have no case in the first PR (excluded). -/
def abiTy : AbiVal → Option Call.CType
  | .mk 8 _ => some (.scalar (.int .b1 false)) | .mk 16 _ => … | .mk 32 _ => …
  | .mk 64 _ => some .long | .mk 128 _ => some .int128
  | .sse 32 _ => some .float | .sse 64 _ => some .double
  | _ => none

/-- The bytes an argument occupies under its `ArgInfo`: register pieces read
from `a.gpr`/`a.xmm` (`Piece`: register, offset, size), or `size` bytes of
`a.mem` at `rsp + 8 + offset` for a stack slot. -/
def argBytes (a : ArgState) (i : Call.ArgInfo) : Option (List (BitVec 8))

/-- The arguments `vs` are where the psABI puts them. -/
def ArgsAt (vs : List AbiVal) (a : ArgState) : Prop :=
  ∃ tys, vs.mapM abiTy = some tys ∧
    let l := Call.classify ⟨none, tys, false⟩
    l.args.length = vs.length ∧
    ∀ i v info, vs[i]? = some v → l.args[i]? = some info →
      (argBytes a info).map (fun bs => valOfBytes v.width bs) = some v.bits

/-- `%al` for a call that may reach a variadic function (psABI §3.5.7):
an upper bound on the vector registers used, at most 8 (Q2). -/
def AlOk (vs : List AbiVal) (a : ArgState) : Prop :=
  ∃ tys, vs.mapM abiTy = some tys ∧ (Call.classify ⟨none, tys, true⟩).sseUsed ≤ a.al.toNat ∧ a.al.toNat ≤ 8

/-- The result is in the registers the classifier's `retLocOf` names:
`%rax`, then `%rdx` for an `__int128` (low half in `%rax`), or `%xmm0`.
Aggregates have no case yet. -/
def RetAt : Option AbiVal → RetState → Prop
  | none, _ => True
  | some v, r => ∃ ty, abiTy v = some ty ∧
      match Call.retLocOf (some ty) with
      | .regs ps => piecesBytes r ps = some (valBytes v)
      | _ => False

def AbiMatch (X : Ctx) : C.Event → X64Event → Prop
  | .extCall f vs,     .callOut pc a     => X.addr f = some pc ∧ ArgsAt vs a ∧ AlOk vs a ∧
                                            a.df = false ∧ (a.rsp.toNat + 8) % 16 = 0
  | .callIn fa vs ops, .callIn pc a top ops' => fa = pc ∧ ops = ops' ∧ ArgsInAt vs a top
  | .callInUncovered fa ops, .callIn pc _ _ ops' => fa = pc ∧ ops = ops'
  | .extRet v ops,     .extRet r ops'    => ops = ops' ∧ RetAt v r
  | .retOut v,         .retOut r         => RetAt v r
  | .envStep ops,      .envStep ops'     => ops = ops'
  | .exit s ops,       .exit s' ops'     => s = s' ∧ ops = ops'
  | .abort ops,        .abort ops'       => ops = ops'
  | _, _                                 => False

/-- One machine event against a block of C events. A `mem` event is matched
to the volatile events it performs, in order. An access that is matched to no
event must touch no static volatile range. -/
inductive EvMatch (X : Ctx) : X64Event → List C.Event → Prop
  | one {c t} : AbiMatch X c t → EvMatch X t [c]
  | mem {accs vs} : AccsMatch X accs vs → EvMatch X (.mem accs) vs

inductive AccsMatch (X : Ctx) : List Access → List C.Event → Prop
  | nil : AccsMatch X [] []
  | skip {a as vs} : ¬ Touches X.volRanges a → AccsMatch X as vs → AccsMatch X (a :: as) vs
  | vol {a as vs w addr v} : a.isWrite = w → a.addr = addr → a.bytes.length * 8 = v.width →
      leValue a.bytes = v.bits → AccsMatch X as vs → AccsMatch X (a :: as) (.vol w addr v :: vs)
```

Notes:
- Calls are matched by address through the link (`Ctx.addr`). That is where
  PIE/PLT plugs in: in a PIE, the address our code calls for `f` is its PLT
  entry.
- Stack arguments are covered as soon as the classifier places one on the
  stack. More than 6 INTEGER or 8 SSE arguments stop being a boundary
  exclusion and become a compiler limit (`Bounds`) only. For that, PR C also
  drops the legacy arity gates from the open link path (Codex's fifth
  review of PR #230):
  - `Link.link`'s `noArity` rejection of a referenced foreign function with
    no arity metadata;
  - `Linked.wfErrors`' rejection of recorded arities above six;
  - `Link.LinkLoaded`'s requirement of `X64.Boundary.arity` through
    `X64.Loaded`.

  Those that the closed Spike path still uses stay on that path only, and
  the arity metadata goes once nothing reads it.
- `__int128` results are covered. The classifier returns them in
  `%rax:%rdx`, and `RetAt` reads the pieces `retLocOf` names. PR B tests
  this case.
- **The source must not be able to choose an ill-shaped response**
  (Codex's first review of PR #230). `ArgsAt` and `RetAt` read the values'
  shapes (count, class, width) from the C event. A source `callIn fa []`
  for a one-parameter function, or an `extRet none` for a non-`void` one,
  would match any machine state. Today `EnvViolation` makes such a
  response an environment violation, which would excuse everything after
  it. So PR C makes a response whose values do not have the shapes of the
  callee's parameters or the pending call's result *impossible* rather
  than a violation, with the same `AbiShape` the ABI conversions use. This
  follows the precedent of a read that disagrees with memory
  (`EnvBadOps`). A value of the right shape that is no value of the type
  (a `_Bool` of 2) stays a violation. Then, given the machine event, the
  matching C event is unique.
- A call in through a signature `AbiMatch` does not cover (an aggregate
  parameter) must not make the theorem false. So the C semantics gets one
  predicate, `Abi.SigCovered : Dir → Target → composites → FunType → Bool`
  (`Dir := in | out`, §8), in a
  small shared module `VerifiedCCSpec/C/AbiDomain.lean` that `AbiMatch`'s file
  also cites. A call in to an uncovered definition is an `EnvViolation`.
  The violating call is in the source trace (`C.Step.envBad`), so the
  machine call has to match it. `AbiMatch` cannot tell from the call's
  argument shapes whether the definition is covered. A covered
  `void f(long)` and an uncovered function taking a `long` and returning
  a large struct look the same. `Ctx` has no signatures, and keeps none
  (decision 50:b). So the C semantics emits a distinct event for this
  call, `C.Event.callInUncovered fa ops`, only when the definition at `fa`
  is not `SigCovered`, and then goes `envBad`. A covered definition's call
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
  shapes, classes included, with the callee's parameters, so the shapes of
  the `vs` in a `callIn` *are* the callee's signature. `ArgsAt` classifies
  them, `unread` included, and so gets the callee's layout. An `unread`
  argument cannot pretend to be an INTEGER where the callee takes a
  `double` read from `%xmm0`, or push later arguments onto the stack
  (Codex's fourth review of PR #230). `ArgsInAt vs a top` is `ArgsAt`
  for a call in, with a stack slot *readable* when its bytes are all
  mapped in the snapshot and it lies wholly below `top`. A slot reaching
  `top` would lie in our suspended caller's frame, which is mapped but not
  the environment's to pass (Codex's fifth review of PR #230). The two
  branches are complementary (Codex's sixth review of PR #230):
  - an ordinary value matches a stack slot only if the slot is readable;
  - `unread sse w` matches exactly when the slot is not readable.

  Register slots are always readable. So the matching C event stays
  unique.
  Approved by the coordinator, with three conditions for PR C:
  - **Never produced by C.** A theorem (or test) in PR C shows that no
    C-side step makes an `unread` value: none is ever an argument of an
    `extCall`, a result of `retOut`, or stored. So it can only come from the
    target's snapshot, through a call in.
  - **A violation, not UB.** `EnvViolation` makes a `callIn` with an
    `unread` argument an environment violation (`envBad`), never C
    undefined behaviour. The guarantee is vacuous after it only for an
    environment that broke the ABI's contract.
  - **TRUST.md.** TRUST.md gets a line for it, since it extends the trusted
    `AbiMatch` text. PR C's "Statement change (needs Kim)" section
    describes it.
  `extCall`s of uncovered types are outside the domain, through the
  compiler, not the C semantics. The C semantics can emit an `extCall`
  with a fixed aggregate argument or result. `noAbiTy` only checks
  floating types and `VarAggs` only variadic arguments, so neither stops
  it. PR C therefore makes the gate explicit: the compiler refuses a call
  to an external whose type is not `SigCovered .out` (the selection's
  `Sigs.refused`, as for floats). The theorems are about compiled units,
  so such a unit is outside them by the compiler's refusal (Codex's sixth
  review of PR #230). `SigCovered` is the one place the domain is
  narrowed, for calls in and out. Each new case of `AbiMatch` widens it in
  the same PR.

## 5. Traces through the relation (`Sem/Behaviour.lean`, trusted defs plus proofs)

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

`ifaceOf`'s docstring loses the functions: what remains is the objects and the
volatile objects. The module docstring's sentence "their conformance to the
calling convention is the target lifting's (trusted)" becomes "… is
`Abi.AbiMatch`'s (trusted)". Every PR that touches this text puts the full
diff at the top of its body under "Statement change (needs Kim)".

## 7. Volatile accesses

### Design

The table is untrusted:
- `Link.VolAcc`, `Component.vols`, `ownVols`, `Linked.vols` and
  `Object.vols` leave the spec.
- The compiler's `Backend.X64.Obj` keeps its table, as a compiler-side field
  that `toObject` forgets.
- `Target.ImageCheck` verifies each entry against the linked bytes: an
  instruction at the label, making exactly one access of the listed kind and
  width.
- The emission proof uses the table to know which instruction realises which
  source `vol` event.

The trusted guarantee is in `AccsMatch`:
- **Missing or reordered accesses:** every source `vol` event (static,
  automatic, or `*(volatile T*)&x` on a plain `x`, which the C semantics keeps
  volatile as GCC does, decision 50) must be matched in order by a target
  access with the same kind, address and bytes.
- **Extra accesses:** a target access that matches no source event must not
  touch a static volatile range (`volRanges`, from the image).

So the guarantee is exact for objects defined volatile with static storage:
no extra, missing or reordered accesses, *on the part of the trace that is
matched*. Two exceptions from §5 apply as they do to every event. A target
that faults, as permitted, makes none of the source's later accesses. If
the source goes wrong after the first access of a multi-access
instruction, the rest of that instruction's block is unconstrained
(`HasPrefixBy`). For automatic volatile objects, and
for volatile accesses to non-volatile objects, the target may make extra
accesses. Nothing outside the process can observe an automatic object, and a
non-volatile object's extra accesses are what C17 6.7.3p7 leaves to the
implementation. This is the P3 audit's "(a) without a table". It compares
target accesses only with the static ranges, never with source-volatile
addresses tracked along the trace, which is the cost 50:b wanted to avoid.

A volatile read-modify-write (`v += 1`, in decision 26's order) may match
one `add [m], 1`, whose `OutA` lists a read and then a write. This is now
allowed. Today `Step.vol` refuses it.

While the compiler has no volatile objects (`NoVol`), `volRanges = []` and
every access is erasable, so the emission proof's obligation is only "the
label is a `mem` event".

### Draft replacement for PLAN.md *Volatile accesses* (Kim's text, not edited by me)

> - **Volatile accesses.** Each volatile access is an event with its address,
>   width and value. The target semantics depends on the machine alone. Every
>   data access the compiled code makes is a target event with its address and
>   bytes. The one trusted ABI relation (`Abi.AbiMatch`) requires every source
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

- **Activation.** A variadic activation records its abstract arguments
  `List VaArg`, which already exists: unit, promoted type, value. The
  `internalVa` rule loses `vaLayout`, `vaFixed`, the 176-byte register save
  area and the overflow-area blocks.
- **Cursors.** One Mem field replaces `vaSlots` and `vaLive`:
  `vaCursors : BlockId → Nat → Option VaCur`, keyed by the location of the
  `va_list` object, with
  `VaCur := { token : Nat, args : List VaArg, spent : Bool }`. If
  c17-profile introduces a generic ghost component of `Mem`/`State`, the
  table goes there instead and Mem loses both va fields (to coordinate).
- `va_start(ap)` resolves `ap`'s object (24 bytes, aligned 8, as now). It
  writes a fresh token as the object's bytes, an unspecified value (model
  choice), and records the cursor with the activation's arguments.
- `va_arg(ap, T)` needs a cursor at the location whose token the bytes still
  hold. It pops the head and type-checks it (`VaArgOK`, unchanged). The value
  is the argument's `Val`, converted for the signed/unsigned and
  `void*`/`char*` exceptions. No cursor, a stale token, or no argument left is
  undefined behaviour (C17 7.16.1.1p2).
- `va_copy(d, s)` needs a live cursor at `s`. It installs, together, a new
  cursor at `d` with `s`'s remaining arguments and a fresh token as `d`'s
  bytes, so a `va_arg(d, T)` right after it passes the token check (Codex's
  ninth review of PR #230).
  `va_end(ap)` needs a cursor at the location, live or spent, and removes
  it. A cursor passed to the environment (`vprintf`) becomes *spent* when
  the call returns, whether or not the callee applied `va_arg` to it, so
  `va_arg` on it after that is UB. C17 7.16p3 makes the list
  indeterminate only if the callee did apply `va_arg`, and the model
  cannot see that. This is a documented restriction, "less defined than
  C17": outbound calls that receive a `va_list` are taken to consume it,
  as `vprintf` and its family do (Codex's eighth review of PR #230). It still needs
  `va_end`, whatever the environment wrote over its bytes. C17 7.16p3
  requires the caller to pass it to `va_end`, and the current semantics
  supports that sequence (Codex's seventh review of PR #230). Whether a
  list can supply another argument and whether it still needs `va_end`
  are tracked separately.
- **Bytes.** Reading a `va_list` object's bytes (through `unsigned char *`,
  `memcpy`, or any lvalue other than the `va_list` itself) is undefined
  behaviour in the model. On a System V machine the bytes change as
  `va_arg` advances `gp_offset`, but the token does not, so a program
  comparing them before and after would observe a difference that no
  token model could match. This is a documented restriction: C17 7.16
  makes `va_list` opaque and gives its representation no meaning (Codex's
  ninth review of PR #230). The environment's reads are matched by
  projection, below. Writing them, or a `memcpy` copy, leaves no *live* cursor at the destination, so
  a later `va_arg` there is UB. A write invalidates the token but does not
  clear the outstanding `va_end` obligation: the record stays, spent. So
  `vprintf`'s write to `gp_offset` keeps what the following `va_end`
  needs. Copying bytes never creates a record, or an obligation, at a new
  location (Codex's eighth review of PR #230). C17 7.16 makes `va_list` an opaque object type, and
  only `va_copy` copies one. GCC tolerates `memcpy`: a documented "less
  defined than GCC" point.
- **Passing `ap` to our own function:** `void f(va_list ap)` receives a
  pointer, and the cursor is shared. C17 7.16p3 makes the caller's `ap`
  indeterminate after `f` uses `va_arg`. Here it is the advanced cursor: more
  defined than C. The optimisation this forbids is none that the compiler
  plans.
- **Passing `ap` to the environment (`vprintf`):** `ToAbi` at a parameter of
  type `__va_list_tag *` whose pointee holds a live cursor gives a new
  `AbiVal.vaList (p : BitVec 64) (rest : List AbiVal)`. That is the pointer
  and the remaining arguments as ABI values, so the contract of `vprintf`
  sees them, and the object is exposed as pointer arguments already are.
  `abiTy` classifies `vaList p rest` as a 64-bit INTEGER, a pointer. So
  `ArgsAt` checks that `p` itself is in that argument's register or stack
  slot, and only then checks the pointee with `VaListAt a.mem p rest`.
  Passing the wrong one of two lists fails the first check (Codex's ninth
  review of PR #230). `VaListAt`: the 24 bytes at `p` read as
  `gp_offset`, `fp_offset`, `overflow_arg_area` and `reg_save_area`, and
  psABI §3.5.7's `va_arg` algorithm, run over `rest`'s classes, reads
  `rest`'s values from `mem`. `vaNext` and `roundUp16` move there from
  Varargs.lean. The environment's `va_arg` writes to the caller's `va_list`
  are listed operations on an exposed object. They overwrite the token, so
  the cursor is dead afterwards, as 7.16p3 asks.
- **The environment's accesses to the `va_list` and its areas** (Codex's
  sixth review of PR #230). While `vprintf` runs, it reads `gp_offset`
  and the other fields, and the register save and overflow areas. It
  writes the fields back. On the machine these are ABI bytes; in C the
  object holds a token, and the areas are no C object at all. If they were
  compared as ordinary `ops`, a correct `vprintf` would be unmatchable, or
  would look like a violation. So, while a call that passed `vaList p rest`
  is pending, `AbiMatch` compares the environment's `ops` *modulo the
  `va_list`'s footprint*. Only the machine list is projected. The machine
  `ops` with their reads in the footprint dropped must equal the C `ops`
  unchanged. Otherwise a source response could invent a read of a private
  save-area byte, which makes it `envBad` (`readBad`). If that read were
  projected out, it would match a conforming machine response, and
  everything after would be excused (Codex's ninth review of PR #230). The footprint is the 24 bytes at `p`, and the
  save-area and overflow-area bytes `VaListAt` located. This applies to
  every event that reports environment operations during the call:
  `envStep`, a `callIn` (a callback), `exit`, `abort`, and the `extRet`
  that ends it. An early read of `gp_offset` reported in an `envStep` must
  match too (Codex's seventh review of PR #230). Only *reads* in the
  footprint are dropped: those are what decoding the arguments needs.
  Writes are compared as they are (Codex's seventh review of PR #230).
  - A write to the 24 bytes at `p`, such as `va_arg` updating
    `gp_offset`, is a write to an exposed C object. It matches, and it
    overwrites the token.
  - A write to the save or overflow area is to bytes that are no C shared
    object, so the C side's `EnvBadOps` makes it a violation (`writeBad`).
    A retained `va_copy`, whose machine cursor may share those slots, is
    therefore never silently changed under C.

  `AbiMatch` relates one event at a time, so the events carry what it
  needs:
  - the C events carry the arguments of *every* pending external call,
    which the C semantics has;
  - the machine events carry the machine data at each of those calls,
    which the target keeps in its pending `Ctl.ext` frames. That is a
    machine fact.

  From these, `VaListAt` recomputes each call's footprint, and the
  projection uses their union. A foreign function that saves `ap`, calls
  back into our units, and whose callback calls a helper that consumes the
  saved list still matches. The helper's response is projected by the
  outer call's footprint (Codex's eighth review of PR #230). The C object is
  indeterminate after the call (7.16p3), and its token is gone (the cursor
  is dead), so nothing C does later depends on those bytes. PR F's tests
  include a `vprintf` whose every read and write matches.
- **The footprint must stay put while it is projected** (Codex's tenth
  review of PR #230). `VaListAt` checks the bytes at the call, but the
  projection hides the environment's reads of them for as long as the call
  is pending. So `VaListAt` also requires the save and overflow areas to
  lie wholly in our pending frames, at or above `rsp + 8` at the call.
  Those bytes are not the environment's free stack, so `Scribble` cannot
  change them, and while the call is pending they change only by the
  environment's listed writes, which are compared (above). A miscompiled
  `reg_save_area` pointing into the free stack fails `VaListAt`, even if
  it holds the right value at the call. The 24 bytes at `p` are an exposed
  C object, and change only by listed writes too.
  Being above `rsp + 8` does not protect the areas from our own
  callbacks, which run while the call is pending. A miscompiled
  `reg_save_area` could alias a live local array that a callback changes
  (Codex's eleventh review of PR #230). An unprojected read of such a byte
  would not blame the compiler either: the source could list it as a
  `readBad` violation of the same address and bytes, and be excused. So
  the footprint is made invariant on our side. A data access of ours (a
  `mem` event) that writes into the footprint of a pending call matches
  nothing (`AccsMatch`). Like the environment's events, `mem` events carry
  the pending calls' data for this. A callback that changes a backing
  byte, or a backing pointer that aliases live storage a callback writes,
  is then the target's failure to match, and the compiler is blamed. The
  footprint changes only by the environment's own listed writes, and those
  are compared. After such a write to a field of the 24 bytes at `p`, C's
  memory holds the written bytes, so later reads of that field match as
  ordinary operations.
- **Restriction (new):** a `va_list` that the environment started and passed
  in (a callback or exported `myvprintf(const char *, va_list)`) is
  outside the domain, *at the boundary*. Today `VaEnvArea` admits it. A
  call in to a definition with a `va_list` parameter is `callInUncovered`,
  so the source goes `envBad` and the body never runs. `Safe` counts UB,
  not `envBad`, so this is not program UB. The missing-cursor UB of
  `va_arg` is reached only by our own code: `va_arg` on a list never
  started, one ended, a spent one, or one whose bytes were overwritten
  (Codex's eleventh review of PR #230). The restriction is inbound only. `myvprintf(const char *, va_list)` has
  exactly `vprintf`'s signature, and a call *out* to `vprintf` must stay
  covered. So coverage has a direction:
  `Abi.SigCovered : Dir → Target → composites → FunType → Bool`, with
  `Dir := in | out`. `SigCovered .in` excludes a `va_list` parameter,
  which makes calls in to such definitions `callInUncovered` (envBad).
  `SigCovered .out` admits it through `vaList`. The compiler's outbound
  gate (§4) uses `.out` (Codex's seventh review of PR #230). The
  restriction is documented. A later case of `AbiMatch` can lift it
  (Q4).
- **Removed:**
  - from Varargs.lean: `vaRegSaveSize`, `vaGpEnd`, `VaFrame`, `vaWords`,
    `VaPlace`, `vaNext`, `vaFixed`, `VaSlot`, `vaLayout`, `Mem.setAt`,
    `Mem.vaInstall`, `vaListBytes`, `VaCursor`, `VaRegOK`, `vaOvfOff`,
    `VaPtrField`, `VaStarted`, `VaListGet` and `VaEnvArea`;
  - `Target.vaList` gating, which is not needed for an abstract object;
  - `VaCallOut`'s layout clause.

## 9. Varargs calls (`printf`): the first consumer of `AbiMatch`

The C semantics already makes `extCall "printf" [fmt, promoted args…]`. With
§4, a compiled call is correct if the registers, the stack and `%al` are where
`ArgsAt` and `AlOk` say. That needs no table and no interface entry. The PR
takes over the varargs-calls WIP (branch `intake-varargs-calls`, `ec65c9bab`,
`/var/tmp/varargs-handoff.md`):

- **Intake.** `Slice.callType`, `Lc.FuncDecl.variadic`, `DeclSigOK`, the
  prefix-aware `declFits`, and `Bounds` at most 6 arguments for now (the
  emitter has no stack arguments).
- **Emitter.** Nothing new: PR C already sets `%al` before every call
  (`xor %eax, %eax` while there are no SSE arguments; the floats PRs
  replace it with `mov $n, %al`).
- **Proofs.**
  - Rebase the WIP's proof repairs.
  - The remaining WellTyped/Expr `res_call` generalisation and the
    TotalSource `callDeclared` fix.
  - SimCall gains the `AlOk` obligation.
  - The failures at `Iface/Mx.lean:287,297` and `Assemble.lean:295,300` go
    away, because `extOf` is gone.
- **Tests.**
  - The `variadic.c` reject test becomes a definition.
  - A bounds reject test for more than 6 arguments.
  - Accept fixtures, difftests against GCC, and the `tests/abi` interop
    calling GCC variadic code.
  - Hello world with `printf`.

## 10. Migration order and PR split

| PR | Content | Trusted? | Statement text |
|---|---|---|---|
| A | `Sem/Match.lean` (trusted definitions: `Chop`, `SameBy`, `HasPrefixBy`, `ImprovesBy`, `RefinesBy`, `LblBy`, `BSimBy`) and `Sem/MatchSim.lean` (`BSimBy.refines`, composition lemmas); direct tests in `Sem/MatchTests.lean` (with `Beh.improvesBy_single_iff`). Nothing uses them yet. | defs yes | no |
| B | `Target/X64/Event.lean` (`X64Event` with `top` and `mainExit`), `Target/X64/Abi.lean` (`AbiMatch`, `EvMatch`, `AccsMatch`, `ArgsAt`, `ArgsInAt` with its `top` bound, `AlOk`, `RetAt`), `C/AbiDomain.lean` (`SigCovered` with its direction), with only the cases that today's `C.Event` and `AbiVal` can state. Tests of `AbiMatch` against classifier examples (6+ args on the stack, `%al`, `__int128`, SSE), and mutants. Not used yet. The `callInUncovered` case, the canonical non-entry payload and `unread` need C's new constructors, so they come in C (Codex's eighth review of PR #230). | yes | no |
| C | **The switch.** Kim reviews its Correctness.lean diff, so the statement text is kept to the trusted text: the event constructors, `callInUncovered`, the canonical `callIn`, `SigCovered`'s direction, `top`, and the shape rule in the trusted `EnvViolation`. Its "Statement change (needs Kim)" section lists each with a one-line justification. `Open.lean` to machine events, the cuts of §3, `SigCovered` in `EnvViolation`, `callInUncovered`, `AbiVal.unread`, the legacy arity gates off the open link path, Correctness via `RefinesBy`, the emitter setting `%al` before every call (`AlOk` is checked on every call from this PR on; Codex's fifth review of PR #230) with its proof, the emission-proof migration, the Compose/Start migration, test migration, TS/TRUST docs. Volatile per §7 with the table still emitted but unused by the spec. | yes | **yes** |
| C′ | If they are large, the inner chain's environment-rule preservation proofs (`Proof/Lower/SimEnv` and its counterparts, §11), stacked on C so that Kim's review of C is not buried in proof churn. C and C′ are split for review only and land together: C alone breaks those proofs (Codex's ninth review of PR #230). | no | no |
| D | `printf` calls (§9). Depends on C only. | intake text | no |
| E | Volatile table out of the spec into `Backend.X64.Obj` and checked by `ImageCheck` (§7). Depends on C. | yes (removal) | no |
| F | Abstract `va_list` (§8): Varargs.lean, the Mem field, `internalVa`/`va*` rules, `AbiVal.vaList`, the `VaListAt` case of `AbiMatch`, C-SEMANTICS *Variadic functions*. The intake keeps refusing `va_start`. TRUST.md documents the reads projected out of the environment's operations and the consumption restriction. Depends on C, which switches `Open.lts` to the machine events whose pending `Ctl.ext` frames F's projection reads (Codex's eighth review of PR #230), and on coordination with c17-profile for the Mem field. | yes | no |

A and B can be reviewed while C is in progress. D, E and F are independent
of each other after C. Hello world with `printf` needs A, B, C and D. PR C is
L; the others are S or M.

## 11. Proofs that break (PR C)

These sizes are lines in the file, not lines to change.

- **`Proof/Emit`, the boundary cases:**
  - `SimCall` (1158): the `extCall` step becomes `callOut`, with obligations
    `ArgsAt`, `AlOk`, alignment and `df`. It is restated through `argBytes`
    and the classifier's layout of scalars, reusing `ClassifyAgree`'s lemmas,
    which move here.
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
    rewritten against machine events and `AbiMatch`.
  - `OpenIface` and `ClassifyAgree`: deleted or folded into B's tests.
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
  `fitsRegs`/arity-≤-6 and `Iface.ext` are not boundary facts. The clause
  should not mirror them. `envRet` stays a `Link.link` parameter. Ask them to
  state `ForeignFor` without `AbiSig`, or to land before C so that C rewrites
  it.
- **M6 PIE (#169, #187).** `Ctx.addr` is the one place a symbol's call address
  is resolved. A PLT stub's address is `addr f` in a PIE, so no `Open.lean`
  change is needed for PLT calls. `Boundary.extOutside` must hold for PLT
  stubs, which are foreign (linker-made) pieces.
- **Floats selection.** `AbiSlot`, `abiSlot`, `argVals`, `retVal` and
  `ClassifyAgree` disappear in C, and SSE arguments are `AbiMatch` cases via
  the classifier. Float call emission should target `ArgsAt` and set `%al` to
  the SSE count.
- **c17-profile (decision 51, AByte redesign).** F replaces `vaSlots`/`vaLive`
  with one field or the generic ghost component. The token in a `va_list`'s
  bytes needs only `.int` bytes, with no AByte change.
- **varargs-calls:** stopped, and I own D.

## 13. Questions (options, recommendation)

- **Q1. Volatile observability.**
  - (a) §7: all accesses are events, extra accesses are forbidden only on
    static volatile ranges.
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
- **Q4. An environment-started `va_list` passed in.**
  - (a) Restriction for now (envBad via `SigCovered`).
  - (b) Keep `VaEnvArea`-style reading of the environment's bytes, which
    reintroduces layout in C.
  - **Recommend (a).** A later `AbiMatch` case can lift it.
- **Q5.** `ArgState.xmm` keeps the low 128 bits: AVX arguments are outside
  scope. **Recommend:** yes, keep 128.
