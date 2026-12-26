# The floats slice: design

Status: **design note for the floats slice of milestone 4** (PLAN.md,
*Milestones* 4), written on 2026-12-14 before its Lean code, against the commits
listed under *Inputs*. Sections 1, 13, 14 and 16 and the questions of
section 15 are that snapshot, kept as history: the repins have
landed, the current pins are `lake-manifest.json`'s, and a request
marked *Settled* no longer applies. The status entries of sections 8 and 9 say
what is implemented. It decides or proposes the
source value model, the floating-point environment, the conversions, the
memory and ABI treatment, the instruction-selection subset, the proof
obligations and the tests. It also lists every gap found in the
companions and in Kraken, each with the wording of a cross-repository
request (section 14).

Inputs:
- PLAN.md (*Shared decisions*, *The source semantics*, *The target
  semantics*, *Language scope*, milestone 9's complex slice);
- `docs/C-SEMANTICS.md`, `docs/TARGET-SEMANTICS.md`, `docs/PROFILE.md`,
  `docs/SOURCES.md` and `docs/design/COMPILER-ARCH.md`;
- C17 (N2176): 5.2.4.2.2, 6.2.6.1, 6.3.1.2, 6.3.1.4, 6.3.1.5, 6.3.1.8,
  6.5p5, 6.5p8, 6.5.3.3, 6.5.5, 6.5.8, 6.5.9, 6.6, 6.10.6, 7.6.1 and
  Annex F;
- the System V psABI (§3.2.1 registers, §3.2.3 parameter passing, §3.4.1
  initial process state) and IEEE 754-2019;
- the companions, read at these commits:
  - `lean-hardware-float`, formerly `lean-x86-float`: `6e4f0bc5`, which
    Kraken pins, and `main` at `c4fd9b3`;
  - Kraken: the fork's `integration` branch at `00992c82d`, which
    `lean-verified-asm` pins, and its head `46dc5a28c`;
  - `lean-verified-asm`: `main` at `3a70eee`;
  - `lean-c-frontend`: the pinned `16f7e47f`, and `main` at `e9df46c`.

  Their `STATUS.md` files were read too.
- Cerberus, run only as a black-box binary (section 13).

No other compiler, verified compiler or formal C semantics was consulted.

## 0. Decisions at a glance

| # | Question | Decision |
|---|---|---|
| F1 | Types | `float` is IEEE binary32 and `double` is binary64 (C17 F.2). `long double` values stay out of the compiler slice: the intake refuses their uses (PLAN.md, *Not supported*) and the ABI has no value for them (`abiFmt`), on every target; its layout (`sizeof`, a union member) is accepted |
| F2 | Source values | two new `C.Val` constructors holding raw bit patterns, `f32 (BitVec 32)` and `f64 (BitVec 64)`, with no canonicalisation |
| F3 | Operations | each one is `lean-hardware-float`'s C view. Any result its `Permitted` predicates allow may be chosen nondeterministically at the producing operation; `-x`, `fabs` and same-format casts are exact even on signalling NaNs (section 4) |
| F4 | Evaluation method | `FLT_EVAL_METHOD == 0`: every operation is evaluated in its own type, so there is no excess precision and no x87 |
| F5 | Contraction | `FP_CONTRACT` off: no fused multiply–add is ever formed (C17 6.5p8; F.7) |
| F6 | Environment | `FENV_ACCESS` off. The MXCSR control bits are at their default whenever compiled code has control: round to nearest even, all exceptions masked, FTZ and DAZ off. Foreign code may change them while it runs if it restores them before every transfer into compiled code, callbacks included (psABI §3.2.1). C17 7.6.1p2 makes a test of the status flags undefined while the pragma is off, and no foreign component's results or effects depend on them as compiled code leaves them (section 3) |
| F7 | Overflow, division by zero and invalid operations | defined (but `__builtin_sqrt` with `sqrtDomainError` has no step), by the IEEE 754 rules this dialect adopts **as its own rules** (F.3's operations, stated in `docs/C-SEMANTICS.md` without relying on `__STDC_IEC_559__`), so they are **not** undefined behaviour. This replaces the generic UB of C17 6.5p5 and 6.5.5p5, and of 6.3.1.5p1 for out-of-range demotion |
| F8 | Float→integer out of range | **undefined behaviour**, citing 6.3.1.4p1 (PROFILE.md). So the dialect does **not** claim Annex F (F.1) conformance: `__STDC_IEC_559__` must not be predefined (profile change P1 and request R5b, section 3) |
| F9 | NaNs | payloads are chosen at the producing operation within `Permitted`, and are preserved bit for bit by every copy, load, store, `memcpy`, cast to the same type, `-x`, `fabs` and the ABI |
| F10 | Signed zeros | exact, as in IEEE 754. No folding or rewrite may change the sign of a zero |
| F11 | Memory | a new chunk, `Chunk.flt f` with `f` a format (`.f32` or `.f64`). Its bytes are the little-endian bit pattern, so they are the same bytes as an unsigned integer of its width |
| F12 | ABI events | a new `AbiVal.sse w v` constructor, so C events carry the register class, which the source's types give; the machine label has none, and the relation reads each value where a value of its class goes. SSE arguments are read from `%xmm0`–`%xmm7`, or, once those are used up, from their stack slots (section 8), and SSE results from `%xmm0` (by the lifting when this was written; since decision 50's PR C2c by the boundary relation, `Abi.AbiMatch`, where the classifier places them; for a call in, the stack slots are read inside the inbound window below `top`) |
| F13 | Classifier | the trusted boundary (`Abi.AbiMatch`) uses `lean-verified-asm`'s shared classifier (`X86Asm.Call.classify`); emission computes its own placement (`Frame.intArgs`, `sseArgs`, `argSrcs`, `stackArgs`, `stackParams`), and the emission proof relates the two (`Target/AbiClassify.lean`), so an ABI extension changes both. When this was written the trusted lifting had its own small rule, proved to agree with it; since decision 50's PR C2c the trusted boundary relation (`Abi.AbiMatch`) uses the classifier itself, which is trusted with it, and the agreement proof (`ClassifyAgree`) is gone. The complex slice extends the classifier |
| F14 | IR | `Sty.flt FFmt`. Arithmetic and demotion are *instructions* with a relational step, since they can produce a NaN. Comparisons and integer→float conversions are pure `Expr`s, and float→integer conversion is an `Expr` with an undefined case |
| F15 | Selection | baseline SSE2, legacy encodings only: no AVX/VEX, no FMA, no x87, no packed memory operands, no constant pool |
| F16 | Slice bounds | landed (S2b2b): parameters at most 22 INTEGER (6 in registers, up to 16 on the stack, since #755) and 8 SSE (all in registers), counted per bank (`Bounds.tooMany`, emission's `regsFit`); a call at most 6 INTEGER arguments in registers plus up to 16 INTEGER ones on the stack (the outgoing area, since call-stack-args), and at most 8 SSE arguments, all in registers, with no SSE argument on the stack (`Slice.checkVaArgs` and `Typed.callArity`'s per-bank cap for a variadic call, `Bounds.checkNode` for the others, emission's `callArgsOk`; only a variadic call can enter a callee with more arguments than its named parameter count (a call through `void (*)()` passing one to a `(void)` definition passes the intake but cannot enter it, C17 6.5.2.2p6); a call without a prototype, whose source type lists no parameters, is bounded by `Bounds.checkNode` at its arguments (`Slice.callType`): for a direct call, `Slice.unprotoCallOk` asks their number and types to match the definition's parameters; for one through a pointer (fn-ptr F3e) it checks the call's own shape, and C's `ArgsOK` checks the arguments against the definition the call reaches, 6.5.2.2p6). An SSE argument or result is 32 or 64 bits (`Emit.sseWidthOk`). The linked-image check counts per bank since PR S2b1, six INTEGER by `LinkError.arity` and eight SSE by `ImageCheck.sseProblems`; since decision 50's PR C2c the open boundary, `Open.Boundary`, has no bound of its own, as `Abi.AbiMatch` places any argument list of the scalar types `Abi.abiTy` supports that the classifier places (an aggregate the classifier could place has no `Abi.abiTy`), though the loader assumption's `X64.Boundary.arity` still bounds the link's externs with arity metadata until #552. Incoming INTEGER stack parameters are compiled since #755, the stack slot indexed by INTEGER position (`Frame.stackParams`); SSE arguments and parameters on the stack are not planned for this slice. Parameters and results of calls and definitions are single-eightbyte types only (no `__int128` in a signature). Calls without a prototype stay rejected, but for direct calls of a definition of the unit without one, of any linkage (the `functions` unblocker's PR B and its successor; a `double` parameter admitted, a `float` one, converted at entry, refused), and, since fn-ptr F3e, calls through a pointer whose arguments are all pointers to object types or to `void` (a floating argument refused; an integer one too, whose lift is #1341); every call sets `%al` to its number of SSE arguments (`Frame.alSet`, since S2b2b; decision 50's PR C2b cleared it). Conversions between `__int128` and floating types are refused by the intake (the C semantics has them) |

## 1. Where the dependencies stand

At the time of writing, the slice could not start on the pins then in
use. The dependencies were in two groups:
- **available now:** Kraken's scalar SSE, `lean-verified-asm`'s SSE
  encoder, classifier and blocks, and `lean-hardware-float` `6e4f0bc5`
  through Kraken are on their `main` branches, after the commits pinned
  here. The asm/Kraken repin can start now (lane R has started it);
- **pending:** the frontend's bit-pattern float AST and C-view
  interpreter are still on its `float-bitvec` branch (#41), and the
  float-library revision it shares with Kraken is not yet validated.

Against the current frontend pin (`Nat` float constants, no
interpreter), everything up to and including the compiled code can
proceed once the asm/Kraken repin lands: the C semantics, the lifting,
the IR, the bridge, selection, emission and their proofs (taking the
`Nat` bit patterns through one conversion function, to be removed at
the frontend repin), and the gcc-referenced difftests and ABI tests.
What waits for the frontend repin is the `BitVec` adaptation, the
interpreter-referenced difftests, and R8's oracle for the corpora.

Design-time snapshot (current pins: docs/TOOLCHAIN.md).

| Dependency | Pinned then | What the slice needs | First on `main` at |
|---|---|---|---|
| Kraken (`kim-em/kraken`) | `b20d1148` | scalar SSE (`add`/`sub`/`mul`/`div`/`sqrt`/`min`/`max` `ss`/`sd`, `ucomis*`/`comis*`, `cvtsi2s*`, `cvtts*2si`, `cvtss2sd`/`cvtsd2ss`), with `lean-hardware-float` semantics | `integration` `3c7208bc7`. `lean-verified-asm` pins `00992c82d` |
| `lean-verified-asm` | `49b9461f` | the SSE encoder, decoder and checker; the shared classifier (`X86Asm.Call.Classify`, `Properties`); `Builtin.u64ToFloat`/`floatToU64`/`u32ToFloat`/`floatToU32`; `SseStep` lemmas | classifier `13fe129`; SSE `5f42cf0`; head `e539766` |
| `lean-hardware-float` | not a dependency | `X86Float` (`F32`/`F64`), the C view `X86Float.C.Double`/`Single`, `C/Permitted.lean`, and the theory (`Compare`, `ToIntBasic`, `QuietNaN`, `NaNRel`) | `6e4f0bc5`, through Kraken's manifest (requirement name `x86float`) |
| `lean-c-frontend` | `16f7e47f` | `CFrontend.Interp` with floating point on the C view; float constants as `BitVec` (its issue #41, in progress on `float-bitvec`, which pins `lean-hardware-float` `e6f0ab9`) | after #41, and after one float-library revision serves both it and Kraken (below) |

When the pins move (lane R is doing the first repin now):
- **The asm/Kraken repin is not a manifest-only change.** Kraken
  `00992c82d` adds `AvxOperation` constructors for the scalar SSE
  operations (`addss` … `cvttsd2si`), the packed bitwise operations
  (`andps` … `pxor`, `pand`/`pandn`/`por`) and, at the fork's head,
  FMA3. The core matches every constructor exhaustively in two places:
  `AvxOperation.addrs` (`VerifiedCCSpec/Target/X64/Machine.lean`, the memory
  operands the stack-access rule `StackOp` inspects) and
  `AvxOperation.symMods` (`VerifiedCCSpec/Target/X64/Link.lean`, the symbol
  modifiers the link check collects). Both are trusted. The repin must
  list each new constructor in both, with its real memory operand and
  modifiers: a catch-all `_ => []` would build, but would hide the
  memory source of `addsd m, %xmm` from the lifting's stack-access
  recognition and its `@GOTPCREL` modifiers from the link check. The
  integer source of `cvtsi2s*` (a `RegOrMem n`) and the `AvxRegOrMem`
  source of `cvtts*2si` and `ucomis*` are memory operands too. So the
  repin commit is TRUSTED, and the mutation check gains one block per
  function (drop a new constructor's memory operand), each killed by a
  test with an SSE memory operand on the stack and one through
  `@GOTPCREL`;
- **One float-library revision must serve both consumers.** (Update,
  PR #66: the float library is now required under its new Lake name
  `hardwarefloat`, at `c4fd9b38` through Kraken `e250fa0b`. The frontend
  repin must use `hardwarefloat` too, not `x86float`, or Lake installs two
  copies. The revision analysis below predates the rename.) Keeping
  the Lake requirement name `x86float` (as `lean-hardware-float`'s
  *Notes for consumers* require: two names install two copies and fail
  on duplicate modules) avoids duplicate modules but does not reconcile
  revisions, since Lake installs one copy. Kraken `00992c82d` pins
  `6e4f0bc5`. The frontend's `float-bitvec` branch (its #41) pins
  `e6f0ab9`, a descendant that imports `AArch64Float`, which does not
  exist at `6e4f0bc5`. The two repins cannot build together on
  `6e4f0bc5`. A prerequisite of the frontend repin is therefore one
  revision, at or after `e6f0ab9`, with which both Kraken's
  `integration` and the frontend build and pass their tests. Since
  `X86Float` names are kept across the core split (`lean-hardware-float`
  milestone 10), Kraken should build at it unchanged, but that must be
  checked, not assumed. If it needs a Kraken repin, that comes through
  `lean-verified-asm` (request R7). Until then the frontend stays at its
  current pin and the floats slice uses only the asm/Kraken repin;
- update `STATUS.md`: the *Waiting on* entry for Kraken's scalar SSE
  (kim-em/lean-verified-asm#6) is satisfied on `lean-verified-asm`'s
  `main`. Ask that repository to close #6, with a comment;
- adapt to frontend #41 (`floatConst (bits : BitVec _)`,
  `DataItem.float32/float64` as `BitVec`). The design below assumes
  `BitVec` bit patterns throughout.

## 2. The source value model

**Types.** The frontend's `CType.float k`, with `k` either `.float` or
`.double`, maps to binary32 or binary64 (`Target.floatFormat`). Sizes
and alignments come from `Target.floatLayout`, never recomputed (4/4 and
8/8). The compiler's intake refuses uses of `long double` values, not
its layout (`sizeof`, a union member). The pinned frontend has `long double` values on every target
(`Target.floatSupported`: binary64, AArch64's binary128, and the x87
extended format on the default target, so a literal such as `1.0L`
reaches the AST). The compiler's C semantics has a narrower domain:
its values follow its target format (`C.fltFmt`), none on the default
target (x87 extended) and none for binary128, binary64's on
`x86_64_linux_ldbl64`; the ABI excludes it on every target
(`abiFmt`).

**Values (F2).** `C.Val` gets two constructors:

```
| f32 (b : BitVec 32)   -- a value of type float: its binary32 bit pattern
| f64 (b : BitVec 64)   -- a value of type double: its binary64 bit pattern
```

These are new cases. Nothing existing is reorganised. A bit pattern is
used rather than a mathematical value because:
- the C view is stated on bit patterns (`C.Double.T := BitVec 64`);
- NaN payloads and the sign of zero must be observable (PLAN.md: the
  spike's "observable NaN bits");
- a bit pattern is what memory, the ABI and Kraken hold.

Two constructors, rather than one indexed by a format, keep the trusted
`Val` first-order and readable, and they mirror the AST's
`ArithKind.float`/`.double`.

**Indeterminate values.** The uninitialised-read rule
(`docs/C-SEMANTICS.md`, *Bytes and the uninitialised-read rule*) applies
unchanged. A wider read containing an indeterminate byte yields
`mixed bs`. A use of it that needs a determinate value is undefined;
copying it into a non-volatile object of the same type, or discarding
it, is not. Binary32 and binary64 have no trap representations, but
the rule does not depend on that (it is less defined than C17 there,
`c17-147`, section 17).

## 3. Evaluation method, rounding and environment

**`FLT_EVAL_METHOD` 0 (F4).** Both frontends (ours, and GCC with SSE
math, the x86-64 default) predefine `__FLT_EVAL_METHOD__` 0 (frontend
`Preprocess/Predefined.lean`). Every
`float` operation is a binary32 operation and every `double` operation a
binary64 one, each rounded once to its type (5.2.4.2.2p9). The frontend
makes every usual arithmetic conversion explicit (`conv .usualArith`), so
the semantics never widens on its own. `float_t` and `double_t` are
`float` and `double`. Method 0 removes the excess-precision case
(5.2.4.2.2p9, F.6); a return expression of another type is still converted
(6.8.6.4p3: `return 1.0;` in a `float` function).

**Contraction (F5).** `FP_CONTRACT` off: `a * b + c` is two roundings.
The compiler never selects FMA3 (`vfmadd*`), even though Kraken now
models it. The frontend ignores `#pragma STDC FP_CONTRACT`, and ignoring
it is conforming: an implementation may always decline to contract.

**Rounding mode and the floating-point environment (F6).**
- The semantics is the C view, which is the default environment:
  round to nearest, ties to even, exceptions masked, no FTZ or DAZ
  (`lean-hardware-float` *Available*: "The default environment is used").
- `#pragma STDC FENV_ACCESS` is not supported (PROFILE.md).
  - C17 7.6.1p2 makes it undefined to test flags or to run under
    non-default modes while the pragma is off.
  - The frontend flags some floating operations in the scope of
    `FENV_ACCESS ON` (`ExprNode.fenvAccess`: for example arithmetic and
    comparisons; not `-x`, `fabs` or a static initialiser). With floats, the intake
    refuses every file-scope `#pragma STDC FENV_ACCESS`, in any state,
    since an implicit truth test (`if (x)`) carries no flag
    (`Slice.fenvPragmas`, `slice.fenv`). Independently of the flag, its
    statement checker rejects every function-body pragma it reaches (`slice.pragma`).
  - `FP_CONTRACT` and `CX_LIMITED_RANGE` are harmless to ignore, so R5
    asks only about `FENV_ACCESS` (and C23's `FENV_ROUND`).
- **MXCSR.** Kraken has no MXCSR. Its scalar SSE operations are
  `lean-hardware-float`'s default-environment functions, so Kraken
  agrees with the hardware only while the control bits are at their
  default. This is stated as a premise on concrete executions, not
  proved:
  - **At entry:** psABI §3.4.1 gives MXCSR `0x1F80` and the x87 control
    word `0x037F` at process entry.
  - **Across calls:** psABI §3.2.1 makes the MXCSR control bits and the
    x87 control word callee-saved, and PROFILE.md (*Floating point at
    external calls*) says foreign code keeps them.
  - **This is a premise on concrete executions, not a contract the
    model can check.** A foreign return or callback with changed
    rounding is indistinguishable, in Kraken and in the trace, from a
    valid one: Kraken has no MXCSR, and `Contract.allowed` and
    `EnvSpec.topLevel` see only trace data and shared views of memory,
    which do not carry it. So it
    cannot be `envBad`. Instead `docs/TRUST.md` states, next to the
    loader assumptions: *at every transfer of control into compiled
    code (process entry, a return from foreign code, a callback from
    it), the MXCSR control bits are `0x1F80`'s and the x87 control word
    is `0x037F`; the theorems say nothing about executions where this
    fails*. Since compiled code never writes them (below), they then
    hold at every point where compiled code has control, which is the
    scope of F6. In between, foreign code may change them, as the psABI
    allows a callee to do if it restores them before returning; such
    executions are covered when the bits are also default at each
    callback. This changes the wording of PROFILE.md's
    *MXCSR* entry (profile change P2, confirmed in R6), and widens
    two lines this note does not own: PLAN.md's shared decision (it
    said "MXCSR at its default for every covered execution") and
    PROFILE.md's *Floating point at external calls* row (it said
    "external contracts may not change the rounding mode"). Both now
    carry the wider wording (Q4, ledger decision 16). A callback entered
    with non-default control bits violates this premise; it is not `envBad`. It is the
    same kind of premise as "the loader maps the image
    as stated": it relates the model to the hardware. Request R3 asks
    for the Kraken-side counterpart; if Kraken ever models the control
    bits, the premise becomes a hypothesis of the theorem instead.
  - **The unit's own use of `<fenv.h>` (proposed; not implemented).**
    Today their names have no denylist: an otherwise admitted call of
    one is an ordinary external call (`CallStep.external`; `docs/TRUST.md`,
    `docs/C-SEMANTICS.md`). The proposal: UB where C17 says so, plus a
    documented restriction; never `envBad`. Where it is less defined
    than C17 (below), decision 72 requires a named, tested refusal or a
    blocking follow-up before it lands. The environment-pointer case was
    refused, when this was written, by the intake's refusal of
    every indirect call (`Slice.checkCallee`, `slice.expr`); fn-ptr F3a
    admitted indirect calls and F3c floating ones. Two cases follow. A
    pointer the environment supplies that resolves to a linked function
    block is called as that function, so the proposal's denylist would
    apply to it as to a direct call, and is deferred with it. A pointer
    to a function with no block is c17-151 (docs/C-SEMANTICS.md), a call
    that goes `wrong` whatever the function. C17 7.6.1p2: "If part of
    a program tests floating-point status flags, sets floating-point
    control modes, or runs under non-default mode settings, but was
    translated with the state for the `FENV_ACCESS` pragma 'off', the
    behavior is undefined." This holds however the unit reached the
    function, by name or through a pointer, and also when the mode set
    is the current one (`fesetround(FE_TONEAREST)` *sets* a control
    mode). Classifying any of it as `envBad` would let such executions
    pass the safety premise, which excludes environment violations
    (`docs/C-SEMANTICS.md`, *Safety*).

    7.6.1p2 covers actually testing flags or setting modes, not every
    call of these functions: `fesetround(-1)` changes nothing (7.6.3.2p2:
    "If the argument is not equal to the value of a rounding direction
    macro, the rounding direction is not changed"), and `fegetenv` only
    saves the environment; it tests nothing until the saved bytes are
    read. Narrowing the rule to exactly those cases would need the
    semantics to know glibc's macro values and to treat `fenv_t`'s
    layout as observable, for calls of no practical use. So the design
    keeps one simple rule and is explicit that it is stricter than C:
    - **the rejected calls** (a denylist): `fesetround`, `fesetenv`,
      `feupdateenv`, `feholdexcept` (7.6.4.2: it installs non-stop
      exception handling, a mode setting), C23's `fesetmode`, and the
      flag readers `fetestexcept`, `fegetexceptflag` and `fegetenv`;
    - **which callee is matched:** the external library function. A
      name on the denylist matches only a reference that resolves to a
      function with external linkage that no unit of the program
      defines. A unit's own `static int fegetenv(void)`, without
      `<fenv.h>`, is valid C (7.1.3p1 reserves the C17 names, not C23's
      `fesetmode`, for external linkage, and for file scope only when
      the header is included)
      and is not matched. A unit that defines a denylist name with
      external linkage, or with file scope after including `<fenv.h>`,
      is undefined by 7.1.3p2 (for the names the selected dialect
      reserves) and rejected by a separate check of
      reserved definitions;
    - **the semantics** would make a call whose resolved callee, direct
      or indirect, is on the denylist undefined (`Step.callUB`). For the
      calls that test flags or set a mode it cites 7.6.1p2. For the
      rest (`fesetround` with an argument that is not a rounding
      direction macro, `fetestexcept(0)`, and `fegetenv` and
      `fegetexceptflag` saving flags that are never tested) it
      is an **explicit
      restriction of the supported source domain**, listed in
      `docs/C-SEMANTICS.md`, *Restrictions*, as PLAN.md (*Undefined
      behaviour must be justified*) requires. It covers every call whose callee the semantics can name
      (a linked symbol, `Linked.syms`, `Linked.blockOf`). One case
      remains where it cannot: a pointer the environment supplies to a
      function with no linked symbol, whether or not a unit declares it. That is
      a second explicit restriction ("the units do not call, through a
      pointer from the environment, an undeclared function on the
      denylist"), also not `envBad` (when this was written refused
      with every indirect call; since fn-ptr F3a such a call has no
      block to step into and goes `wrong`, c17-151, above);
    - **the intake** would reject a unit whose definitions *refer* to a
      function on the denylist: a call or an address taken, in a
      function body or a static initialiser (`[floats.fenv]`, a named,
      decidable predicate). A declaration alone is not a reference: a
      unit that includes `<fenv.h>` to call `fegetround` or
      `feclearexcept` can declare functions on the denylist and must
      still compile. This is the intake's policy for unused
      declarations (`docs/C-SEMANTICS.md`, *Unused declarations*:
      only symbols the definitions refer to are symbols of the
      program). The rejection gives the direct case a diagnostic; the
      semantics rule is what makes the indirect case sound;
    - allowed: `feclearexcept`, `feraiseexcept` and `fesetexceptflag`
      (they write status flags only: they neither set modes nor test
      flags), and `fegetround`, which reads a control mode, not covered
      by 7.6.1p2; its contract returns `FE_TONEAREST`.

    `envBad` is left for what the model can see a foreign component do
    wrong (memory, events).
  - **The unit itself:** the compiled code never writes MXCSR or the x87
    control word. This holds by construction, since the selection
    subset (section 9) has no `ldmxcsr`, `fldcw`, `fxrstor` or `xrstor`,
    and Kraken does not even have them.
  - **Status flags are a second premise, on foreign code.** They are
    sticky and change freely, and neither semantics has them. Within the
    unit that is enough. But a SysV-conforming foreign function may read
    them (the psABI makes the status bits caller-saved, not hidden): a
    foreign helper could return the invalid bit after a compiled
    callback evaluated an unused `0.0/0.0`, and that return would change
    if section 6 deletes the operation. External contracts constrain
    returns, memory and I/O (`docs/C-SEMANTICS.md`, *External
    functions*), but they cannot mention flags the model does not have.
    So `docs/TRUST.md` states, with the control-bit premise: *in a
    covered execution, no foreign component's observable behaviour
    (its results, its memory effects, its events and its I/O) depends
    on the MXCSR status flags or the x87 status word as they are when
    compiled code transfers control to it*. A foreign component that
    depends on flags the unit raised is outside the covered executions, the
    same way a unit that reads them is UB under 7.6.1p2. Modelling the
    flags instead would cost a flag state in Kraken (R3) and flag
    effects in every float rule, for programs C already leaves
    undefined on the unit's side.
**Annex F is not claimed (F7, F8).** C17 F.1: an implementation that
defines `__STDC_IEC_559__` conforms to Annex F. F.4 then makes an
out-of-range float→integer conversion raise "invalid" with an
unspecified value, and code gated on the macro may rely on that. This
dialect keeps it undefined (F8). Listing F8 under *Restrictions* would
not be enough if the macro told source code otherwise. So:
- the dialect adopts, **as its own rules** stated in
  `docs/C-SEMANTICS.md` and independent of any macro, the C view's
  permitted results for the IEEE 754 operations of F.3 (section 4 for
  NaNs): correctly rounded `+ - * /` and `__builtin_sqrt`, comparisons,
  conversions between the floating types and from integers, overflow to
  ±∞, division by zero, and invalid operations giving NaNs, except that `__builtin_sqrt` with
  `sqrtDomainError` has no step (each citing
  F.3 and IEEE 754-2019 as the source of the rule, not as a conformance
  claim). It does not adopt F.4;
- `__STDC_IEC_559__` is **not** predefined, nor
  `__STDC_IEC_559_COMPLEX__` (Annex G presupposes Annex F), nor C23's
  `__STDC_IEC_60559_BFP__` and `__STDC_IEC_60559_COMPLEX__`.
  `__GCC_IEC_559` and `__GCC_IEC_559_COMPLEX` are 0, which is what GCC
  itself predefines when it does not claim IEEE conformance, so that
  headers that derive the standard macro from GCC's (glibc's
  `stdc-predef.h`) do not reintroduce it;
- **profile change P1** (to `docs/PROFILE.md`, *C floating-point
  dialect*, owned by `lean-hardware-float`, and *Out-of-range
  float→integer conversion*, owned here), proposed wording: "The dialect
  does not claim Annex F (C11 F.1): `__STDC_IEC_559__`,
  `__STDC_IEC_559_COMPLEX__`, `__STDC_IEC_60559_BFP__` and
  `__STDC_IEC_60559_COMPLEX__` are not defined, and `__GCC_IEC_559`
  and `__GCC_IEC_559_COMPLEX` are 0. Floating-point arithmetic follows
  the IEEE 754 operations of F.3 as dialect rules; an out-of-range
  float→integer conversion is undefined (C11 6.3.1.4p1), not F.4's
  unspecified value." (Adopted: `docs/PROFILE.md`.)
- **the frontend:** the driver selects its profile without Annex F
  (`Driver.Frontend.frontendProfile`), so its predefined macros are as
  above;
- **the driver's standalone preprocessing, in this repository.** `lean-cc
  -E` (and `-M`…) bypasses the frontend (`Driver/Main.lean`, `driver`:
  `o.mode == .preprocess`) and runs the host GCC (`Driver/Build.lean`,
  `hostCpp`), which predefines `__GCC_IEC_559` 2, and its implicit
  `stdc-predef.h` then defines `__STDC_IEC_559__`. So `hostCpp`
  adds, for C (`profileCppArgs` in `Driver/Args.lean`), `-U__GCC_IEC_559
  -D__GCC_IEC_559=0 -U__GCC_IEC_559_COMPLEX -D__GCC_IEC_559_COMPLEX=0`,
  and the feature macros the frontend is given
  (`Driver.Frontend.frontendProfile`: `__STDC_NO_VLA__`,
  `__STDC_NO_ATOMICS__`; `Driver.Frontend.frontendMacros`:
  `__STDC_NO_COMPLEX__`, `__STDC_NO_THREADS__`). A user's `-D` or `-U`
  of any of these, or of `__STDC_IEC_559__` and the other macros
  `stdc-predef.h` derives from them, is refused when compiling C input
  (`Driver.Frontend.profileMacroNames`; not by `-E` or the
  dependency-only modes): the host's `stdc-predef.h`
  would derive `__STDC_IEC_559__` again from an overridden
  `__GCC_IEC_559`, and the passes would diverge. The same host pass
  writes the `.i` of `-save-temps` beside a compilation, so for these
  macros it follows the compiled program's branches too; the dependency
  file is written from the frontend's own preprocessing (issue #540), so
  it follows them whatever the host pass does (`tests/run.sh`, *the
  profile's feature macros*). Checked with the
  host GCC 11.5: with these, `gcc -E -dM` defines neither
  `__STDC_IEC_559__` nor `__STDC_IEC_559_COMPLEX__`, in C11 and C2x
  modes (`stdc-predef.h` derives them from `__GCC_IEC_559` and
  `__GCC_IEC_559_COMPLEX`). GCC's
  `__FLT_IS_IEC_60559__`/`__DBL_IS_IEC_60559__` stay: they state the
  formats, which are binary32 and binary64, not Annex F conformance.
  The driver test checks the branch taken, the dependency file and the
  `.i`; no test checks the Annex F macros in `lean-cc -E -dM`'s output.

- A direct call of a linked `<fenv.h>` function is an ordinary external call today; the proposal
  above makes every call of the denylist undefined, more than 7.6.1p2,
  which covers an actual flag test or mode setting with the pragma off
  (`feholdexcept` installing non-stop handling sets a mode;
  `fetestexcept(0)`, `fesetround(-1)` and an unread `fegetenv` or
  `fegetexceptflag` do neither).

## 4. NaNs and signed zeros

**The rule (F3, F9).** For `+ - * /`, `__builtin_sqrt` (without
`sqrtDomainError`) and conversions between
the two formats, the source step chooses a result `r` with `Permitted op
a b r`, using `lean-hardware-float`'s predicates in
`X86Float/C/Permitted.lean`: `Double.BinPermitted`, `UnPermitted .sqrt`,
`ToFloatPermitted`, `Single.ToDoublePermitted`.

**The exact operations.** At `6e4f0bc5`, the revision examined for this
note, `UnOp.Permitted` tested `a.isSNaN` *before* `op.isExact`, and
`ConvertPermitted` tested it *before* `src = dst`, so for a signalling
NaN they permitted anything even for `-x`, `fabs` and same-format
casts. The current pin tests the exact cases first (`UnOp.PermittedBy`,
`ConvertPermittedBy`), so the predicates are exact there too; the raw
evaluator `Spec.convert f f` still quiets a signalling NaN. The
semantics defines `-x` directly as a sign flip (`fltNeg`), and takes
`fabs` (`Red.fltBuiltin`, `UnPermitted .fabs`) and a same-format cast
(`FltConv`, `ConvertPermitted`) from the predicates, which are exact
there: the sign cleared, and the operand itself, on every
operand, signalling NaNs included, as PROFILE.md's *NaN results* entry
and IEEE 754-2019 §5.5.1 (`negate`, `abs` and `copy` are quiet,
bit-exact operations) require. The target (an `xor`/`and` on the bits,
or no instruction) meets this rule. Concretely:
- **A signalling-NaN operand of `+ - * /`, `__builtin_sqrt` or a
  conversion between different formats permits any result.** C17 F.2.1 leaves
  signalling NaNs undefined, and the C view reads that as an
  unconstrained result rather than as undefined behaviour. This is the
  weaker reading, so it adds no UB. "Any result" means any bit pattern:
  another signalling NaN, a quiet NaN, or a number. So a signalling NaN
  *first enters* the program only through bits written as integers (a
  union, `memcpy`, an external function), but once there, results
  computed from it may be signalling NaNs too, and every later invariant
  must allow that: no proof may assume a result of these operations is
  quiet, or fixed, unless its operands are known not to be signalling
  NaNs.
- **With no signalling-NaN operand, a NaN result of arithmetic, `__builtin_sqrt`
  or a conversion between formats may be any quiet NaN, with any sign
  and payload.** The x86 result is
  one of them (`Double.x86_permitted`, `BinOp.eval_permitted`).
- **`-x` and `fabs` are exact sign-bit operations,** NaNs included,
  signalling ones too (IEEE 754-2019 §5.5.1). A cast
  to the operand's own type is the identity (6.5.4), likewise.
- With no signalling-NaN operand, every non-NaN result is fixed: the
  correctly rounded result in the default environment.

The choice is made once, at the producing operation. From then on the
bits are data. A temporary, a stack slot, a load, a store, `memcpy`,
union punning, the frontend's `signbit` (read through a union), argument
passing and returns all preserve them exactly (PLAN.md, *Nondeterminism*;
PROFILE.md, *NaN results*).

**What the target computes is narrower than what the source permits.**
`cvtss2sd`, `addsd` and the rest always return a quiet NaN for a NaN
operand (the first NaN operand, quieted) and the default NaN for an
invalid operation: deterministic, and never signalling. The proofs use
that only in the direction target ⊆ source (`x86_permitted`), never to
narrow the source.

PLAN.md says payload freedom justifies reordering the operands of `+`
and `*`. The C view proves what is needed for that: the result set is
symmetric. It does not justify reordering side effects. The status
flags are unobservable, so exceptions are not an obstacle either.

**Signed zeros (F10).**
- `-0.0 == +0.0` is true. `1.0 / -0.0` is `-inf`. `-0.0 + +0.0` is `+0`
  under round to nearest.
- `-x` (unary minus, a sign flip) is never `0 - x`, which is `+0` at
  `x = +0`. The frontend keeps unary minus as `unary .neg`, and lowering
  must keep it as its own operation.
- The frontend folds static initialisers itself (`Elab/StaticInit.lean`,
  `fltArith`). It gives exact zeros the right sign (`negA && negB` for a
  sum), and its default NaN for `inf - inf` is the positive one, where
  the x86 default NaN is negative. Both are permitted. GCC does the same
  (section 13).

**Comparisons (6.5.8, 6.5.9, F.3).** The C view's `eq`, `lt`, `le` (and
`ne`, `gt`, `ge` built from them) are deterministic. Every ordered
comparison with a NaN is false. `!=` with a NaN is true, and so is
`!(a < b)`. The unordered result is never "less", "equal" or "greater".
So:
- `!(a < b)` is **not** `a >= b` (F.9.3). Linearisation and every later
  pass must negate a float comparison only by swapping branch targets,
  or by an explicit `lnot`.
- `a == a` is **not** true (F.9.3: it is false for NaNs).
- `if (x)`, `!x`, `x && y` and `conv .toBool` (6.3.1.2) compare with
  zero: `x != 0.0`, so a NaN is true and `-0.0` is false.

## 5. Conversions (6.3.1.4, 6.3.1.5, 6.3.1.8)

Every conversion the frontend emits is an explicit `conv kind e` node:
`usualArith`, `assign`, `cast`, `defaultArgPromotion`, `toBool` and the
K&R incoming conversion. The semantics reads only the source and target
types. The table gives the rule, the undefined cases and the selected
sequence.

| From → to | Rule (C view) | Undefined when | Sequence |
|---|---|---|---|
| `int8/16` (signed) → `float`/`double` | `ofInt32` of the sign-extended value; exact | never | `movsx` to 32 bits, `cvtsi2ssl`/`cvtsi2sdl` |
| `int32` → F | `ofInt32` (binary32: rounded) | never | `cvtsi2s{s,d}l` |
| `int64` → F | `ofInt64` (rounded) | never | `cvtsi2s{s,d}q` |
| `_Bool`, `uint8/16` → F | `ofInt32` of the zero-extended value | never | `movzx`, `cvtsi2s{s,d}l` |
| `uint32` → F | `ofUInt32` | never | 32-bit `mov` (zero-extends), then `cvtsi2s{s,d}q`: one rounding of an exact `int64` |
| `uint64` → F | `ofUInt64` | never | `lean-verified-asm`'s `Builtin.u64ToFloat` (halve to odd above `2^63`), or its port (section 9) |
| `__int128` ↔ F | in the C semantics, to F, `Conv.wideToFlt` (rounded to nearest even, so an `unsigned __int128` from `2^128 - 2^103` up gives binary32 `+∞`); from F, `Conv.fltToWide` (truncated, as `fltToInt`; `docs/C-SEMANTICS.md`, *Small constructs*) | from F: a truncated value out of range, a NaN or an infinity | **refused** by the compiler's intake (F16) |
| F → `_Bool` (6.3.1.2) | `ne x 0` | never | `ucomis` against a zeroed `%xmm` (`xorps` register form), `setne`/`setp`, `or` |
| F → `int8/16/32` | `toInt32?`, then a range check for the narrow types | a finite value whose truncated value is not representable (6.3.1.4p1); NaN and ±∞ (6.3.1.4p1: no representable integral part, see below) | `cvtts{s,d}2si` (32-bit), then the low bits |
| F → `int64` | `toInt64?` | likewise | `cvtts{s,d}2si` (64-bit) |
| F → `uint8/16` | `toInt32?` and a range check | outside `(-1, 2^w)` | 32-bit `cvtts*2si`, then the low bits |
| F → `uint32` | `toUInt32?` | outside `(-1, 2^32)` | 64-bit `cvtts*2si`, then the low 32 bits (the defined range lies within `int64`) |
| F → `uint64` | `toUInt64?` | outside `(-1, 2^64)` | `Builtin.floatToU64`, or its port |
| `float` → `double` | source: `ToDoublePermitted`: exact for numbers, any quiet NaN for a quiet NaN, **anything** for a signalling NaN | never | `cvtss2sd`, which returns the operand's NaN quieted (deterministic; within the permitted set) |
| `double` → `float` | source: `ToFloatPermitted`: round to nearest for numbers, overflow gives ±∞; any quiet NaN for a quiet NaN, **anything** for a signalling NaN | **never** (F7: F.3 gives the IEEE conversion, so the UB in 6.3.1.5p1 for out-of-range values does not apply) | `cvtsd2ss`, which is `Double.toFloat` (deterministic; within the permitted set) |
| F → the same F (`cast`, `assign`) | the identity, bit for bit | never | `Mx.fcvt` with the same format: the home's bits, a binary32 normalised by a 32-bit `mov` |
| pointer ↔ F | a constraint violation (6.5.4p4) | — | rejected by the frontend |

`(unsigned)-0.5` is `0` and defined: the truncated value is `0`
(6.3.1.4p1 and its footnote: the portable range is `(−1, Utype_MAX+1)`). `(unsigned)-1.0` is undefined. The narrow
types need their own range check: `(signed char)300.0` is undefined
(Cerberus agrees, section 13), although `cvttsd2si` and truncation give
`44`. Selection may produce any value there, since the source is
undefined.

**NaN and infinities converted to an integer type other than
`_Bool`.** (`(_Bool)NaN` is 1 and `(_Bool)INFINITY` is 1, by
6.3.1.2p1: the table's F → `_Bool` row.) Undefined by 6.3.1.4p1
itself: the behaviour is undefined when "the value of the integral part
cannot be represented by the integer type", and a NaN or an infinity has
no integral part that can be (the S3b ruling, 2026-12-19: this reading,
stronger than undefined by omission, C17 4p2, is the one cited). Only
F.4 (not adopted, section 3) defines it. `docs/C-SEMANTICS.md` lists it
with F8, a consequence of not claiming Annex F.

## 6. Constant folding constraints

The milestone-3 compiler does not fold. The constraints bind any later
folding in `lower` and every milestone-8 pass. Two rules are behind
them:
- **a rewrite must map every input to a result the source permits**
  (F3);
- **one choice per source producer.** Pointwise membership is not
  enough. If one source `a + b` feeds two uses that observe its bits,
  and a pass duplicates or rematerialises it, the two copies may each
  yield a permitted but different NaN, and no source execution, which
  chooses once, matches both observations (PLAN.md, *Nondeterminism*:
  payloads chosen at the producing operation, then preserved). So a
  pass's simulation relates each source producer to *one* target value
  shared by all its uses: duplication is sound only if the copies are
  proved to produce the same bits (they do when both run the same
  deterministic x86 operation on the same operands, or are folded with
  the same `eval`), and a proof that only shows each copy's result to be
  permitted is not accepted. The relational `fbin` step (section 9)
  makes this the natural proof shape: the choice is a value in the
  simulation relation, not re-made per use.

Folding is done with the C view's evaluation functions: `C.Double.add`
and the rest, which are the x86 results. A folded value then equals what
the unfolded code computes at run time. So folding one copy of an
expression and leaving another unfolded cannot make two uses of one
source value disagree. Folding to any other permitted NaN would also be
sound, provided every use of the producer sees the same folded bits,
but is not worth the proof.

Valid rewrites:
- folding an operation on constants with `eval` where the source has
  that result (not `__builtin_sqrt` with `sqrtDomainError`). Comparisons and
  integer→float conversions are deterministic. **Except** same-format
  casts, which fold to the identity even on a signalling NaN: the
  raw evaluator `convertEval` (unlike the predicate) quiets a signalling NaN even when the formats
  are equal, while the emitted cast is no instruction, so folding with
  it could change bytes a later read observes (PLAN.md: bits are
  preserved);
- `x * 1.0 → x`, `x / 1.0 → x`, `x + (-0.0) → x`, `x - (+0.0) → x`:
  exact on non-NaNs, a quiet NaN maps to itself (which is permitted),
  and a signalling NaN permits anything; `-(-x) → x`: two sign flips;
- `a + b ↔ b + a` and `a * b ↔ b * a` (PLAN.md);
- `x / 2^k → x * 2^-k` when both powers are representable: the same exact
  quotient, rounded once;
- deleting a dead floating-point operation: no float operation traps
  (exceptions are masked), and an operation whose result is unused has
  no other effect;
- evaluating a floating-point operation speculatively (hoisting it out
  of a branch or a loop), **only when its operands are already defined
  values** at the new position: `f32`/`f64` values, not `undef` or
  `mixed`. Masked exceptions make arithmetic total on bit patterns, not
  on every source value: using an indeterminate value in arithmetic is
  undefined (`docs/C-SEMANTICS.md`, *Bytes and the uninitialised-read
  rule*), so moving `x + 1.0` above the test that skips it can add UB on
  the skipped path when `x` is indeterminate there. Otherwise the pass
  needs its own proof that early evaluation is safe. Float→integer
  conversion is never speculated (it is partial, like integer division).

Invalid rewrites (C17 F.9.2, F.9.3):
- `x + 0.0 → x` (`-0 + 0 = +0`), `x - x → 0.0`, `0.0 * x → 0.0`,
  `x / x → 1.0`, `x == x → 1`, `x != x → 0`, `!(x < y) → x >= y`;
- reassociation, distribution, `x * y + z → fma` (F5), and reciprocal
  multiplication by a non-power of two;
- hoisting a float→integer conversion above the test that guards it:
  the conversion is partial, like integer division.

Not done: `(float)((double)a op (double)b) → a op b` for binary32 `a`
and `b` and `+ - * /`. It needs a proof, which the pinned library does
not have, covering the two roundings, each in its own format
(5.2.4.2.2p9) and to nearest with ties to even (PROFILE.md), signed
zeros, and
the exceptional and NaN cases.

A conversion of an out-of-range constant (`(int)1e10`) is undefined in
the source. The folder must stay total. It either leaves the conversion
in place or returns any value of the target type; it must never fail.

## 7. Memory and the memory bridge

**The chunk (F11).** `Chunk.flt (f : FFmt)` is a new case of the
trusted `Chunk`. `chunkOf T (.float k)` is `(fltFmt T k).map .flt`:
`.flt .f32` for `float`, `.flt .f64` for `double`, and for `long
double` its target format's (none on the default target, `.flt .f64`
on `x86_64_linux_ldbl64`).
- **`encode (.flt .f32) (.f32 b)`** is `bytesOfInt 4 b.toNat`, mapped to
  `.int`, and likewise for `.f64`: the little-endian bytes of the bit
  pattern. These are exactly the bytes of `encode (.int n false)`, so
  every bridge lemma about integer bytes applies unchanged.
- **`Decode m (.flt f)`** gets one new rule, a copy of `Decode.int` that
  builds `.f32`/`.f64` from the bytes (`fltOfBytes`). Pointer fragments read
  through a float lvalue expose their blocks, as for an integer read
  (TS 6010: a non-pointer read of a pointer's representation). That is
  the conservative choice, consistent with `Decode.int`. Indeterminate
  bytes fall to the existing `Decode.indet` rule, since `.flt f` is
  neither `.ptr` nor `.fnPtr`.
- No canonicalisation: storing and reloading any NaN, signalling or
  not, gives back the same bits. This is the property behind F9.
- **Static data.** The frontend gives float objects as `DataItem.float32
  bits` and `float64 bits`. Init lays them out as 4 or 8 little-endian
  bytes. The bridge treats them as integer items of that width.

**Flat memory and the target.** The flat semantics stores the same
bytes. On Kraken:
- `movss`/`movsd` stores write exactly the low 32 or 64 bits of the
  register (`MachineData.movScalar`);
- `movss`/`movsd` loads read exactly those bytes;
- `movq`/`movd` between general registers and `%xmm` move bits
  unchanged.

No step in the chain changes a bit, so the bridge needs nothing new
beyond the chunk's size and alignment cases.

## 8. The ABI, events and the shared classifier

**SysV facts used** (psABI §3.2.3):
- `float` and `double` are class SSE;
- an argument takes the next free register of `%xmm0`–`%xmm7` (only its
  low 32 or 64 bits are meaningful), and SSE and INTEGER registers are
  counted separately;
- a result is returned in the low bits of `%xmm0`;
- every `%xmm` register is caller-saved (§3.2.1);
- the upper bits of an argument or result register are unspecified: a
  callee must not rely on them, and the caller must not assume them
  clean;
- arguments after the eighth SSE one go on the stack (outside this slice:
  F16).

**Events (F12).** `AbiVal` gets a new constructor, `sse (w : Nat) (v :
BitVec w)`, with `w` 32 or 64. `ToAbi`, `OfAbi` and `ToAbiRet` gain
`f32`/`f64` cases. The event records the class, so a source and a target
that disagree on the register class cannot produce equal traces. This
matters for calls through mismatched declarations, where an `int` and
a `float` of the same width travel in different registers.

**Calls without a prototype stay out of this slice**, but for a direct
call of a definition of the unit without one (below). psABI §3.2.3 asks
a caller of a function without a prototype to pass `%al` as for a
variadic call: for `double f(); … f(1.0)`, an upper bound on the vector
registers used, between 1 and 8. `X86Asm.Call.classify` fills
`CallLayout.al` only when `sig.variadic` is true. The core sets `%al`
before every call to the number of its SSE arguments (`Frame.alSet`,
since S2b2b; decision 50's PR C2b cleared it), an exact and so valid
bound for a prototyped call, and for a call without a prototype too.
`Slice`'s rejection of function types without a prototype ("the slice
needs prototypes") was kept here for every function type; the
`functions` unblocker's PR B lifted it for a static definition of the
unit, called directly at its parameters' types, and a later PR for a
definition of the unit of any linkage (docs/design/SLICES.md,
*Functions without a prototype*); it is kept
for every other function the intake checks (a declaration the unit uses; an unused declaration is not checked,
docs/design/SLICES.md). Computing `%al` from the SSE count of the
actual arguments, an exact and therefore valid upper bound, is done:
emission sets it on every call (`alSet`, since S2b2b). For a call without a
prototype the three stages are separate: the frontend applies the
default argument promotions to the arguments (C17 6.5.2.2p6, a `float`
argument passed as `double`); the C semantics' `ArgsOK` checks the
promoted argument types against the types the parameters come in at
(`Param.incoming`, the promoted parameter types for a K&R definition,
`double` for a `float` one; with the exceptions of 6.5.2.2p6 only for
a call without a prototype of a K&R definition: the C semantics' call
check enables them by `!fty.prototyped && knr` (the definition's
old-style flag; `ArgsOK`'s exceptions flag, `VerifiedCCSpec/C/Step.lean`),
while 6.5.2.2p6 gives them when the definition's type does not include
a prototype; the two differ for a K&R definition with a prototype
visible at it, whose composite type has one (6.2.7p3–p4), which the
slice refuses (`knr-proto.c`)), the
6.5.2.2p6 compatibility check; and `BindParams` converts each value
to its parameter's declared type on entry (6.9.1p10, `double` to a
declared `float`, `C.BindParams.consFlt`; C-SEMANTICS.md,
`C.CallStep.internal`).

**The lifting** (`Target/X64/Open.lean`, trusted), as planned and built
by floats PR 2. Decision 50's PR C2c removed it again: the target has no
signatures (`argVals`, `retVal`, `AbiSlot`, `AbiSig.fitsRegs`, `extOf`
and `Boundary.arity` are gone), and `Abi.AbiMatch` places SSE values
where the classifier does (docs/design/ABI-MATCH.md):
- `argVals` takes a list of slots, `AbiSlot := int w | sse w`, instead
  of widths. INTEGER slots are read from `%rdi … %r9` in order, and SSE
  slots from `%xmm0 … %xmm7` in order, as `.sse w ((zmm i).setWidth w)`;
- `retVal` reads `%rax` or the low bits of `%xmm0`;
- `callIn` writes arguments to the same places, and `retOut` reads the
  result the same way;
- `Saved` is unchanged, since no `%xmm` register is callee-saved;
- **the arity bound is per bank, everywhere** (planned; landed only for
  the lifting and boundary, status below). When this was written,
  these bounded the *total* argument count by six: `Open.extOf` drops external
  signatures with more than six arguments, `OStep.extCall` and
  `OStep.callIn` require `sig.args.length ≤ 6`, and `Boundary.arity`/
  `entryArity` assume it of the image. An eight-`double` call fits the
  SysV registers but would be dropped or have no boundary step. The
  checked link repeats the bound: `Driver/CUnit.lean`'s `foreignOf`
  records each foreign function's arity as `sig.args.length`, and
  `Target/X64/Link.lean`'s link check rejects an arity above six
  (`LinkError.arity`), so `ImageCheck.checkFile`, on the normal
  delivery path, would reject a call to a GCC callee with eight
  `double` parameters after emission succeeded. The plan (landed for
  the lifting and boundary only; status below): these uses, `foreignOf`'s
  arity and the link check are replaced by
  one predicate, `AbiSig.fitsRegs sig := (int
  slots ≤ 6) ∧ (SSE slots ≤ 8) ∧ every slot, arguments and return,
  is `AbiSlot.ok` (an INTEGER slot of at most 64 bits, an SSE one of
  32 or 64), defined once in
  `Target/X64/Open.lean` and used by `extOf`, both steps and `Boundary`.
  `ImageCheck.ForeignFn` carries the foreign function's `AbiSig` (its
  slot list, with the return slot) instead of a count, and the link
  check tests `fitsRegs` on it. A count cannot tell an INTEGER argument
  from an SSE one, so the checks that compare a foreign function with
  the units' prototype compare slots: `foreignConflicts` rejects two
  declarations whose slot lists differ, and `arityProblems` becomes a
  slot-for-slot comparison (bank and width of each argument, and the
  return slot) with the prototype's `AbiSig`. `Driver/CheckImage.lean`'s
  option becomes `--foreign=NAME:SIG`, where `SIG` spells the argument
  slots and the return slot; the old `NAME:ARITY` form stays as a
  shorthand for that many 64-bit INTEGER arguments and an INTEGER
  return, so existing scripts keep their meaning. The exact syntax is
  checked in implementation. `Link.lean`, `ImageCheck` and the driver are trusted, so this
  is part of the TRUSTED lifting commit.
  As planned, the compiler's intake (`Bounds`'s `[bounds.params]`) and
  the interface construction were to share one predicate. As built
  there are separate conditions: the intake's per-bank `Bounds`, the
  checked link's per-bank gates on a foreign callee's fixed parameters
  (`LinkError.arity`, `ImageCheck.sseProblems`), and the open boundary's
  `Abi.AbiMatch`; a used foreign prototype with seven fixed INTEGER
  parameters passes the intake and fails the link. **Emission's checks
  are a fourth.** `Backend/X64/Emit.lean` caps, by
  the total count against `argRegs.length` (six), the parameters of
  every defined function and of every declaration (`unitChecks`), and
  the arguments of every call (`callArgsOk`) at six when this was
  written; since call-stack-args a call passes up to 22 INTEGER
  arguments, six in registers and 16 on the stack (`Emit.maxArgs`), and
  since stack parameters (#755) `unitChecks` counts every signature's
  parameters against the same 22, all INTEGER. The intake's gates and emission's become two checks over one
  argument classification. The fixed-signature check (`unitChecks`, on every
  defined function and declaration) counts per bank: at most 8 SSE
  parameters, all in registers (SSE stack parameters are out of scope),
  and INTEGER parameters as since #755, six in registers and the rest,
  up to 16, on the stack, so that a signature the intake admits today
  stays admitted. This signature predicate (`AbiSig.fitsSig`, planned)
  is not the foreign boundary's check, which is count-based: the
  driver's `ImageCheck.ForeignFn` counts a foreign callee's INTEGER and
  SSE parameters, and the link refuses more than six INTEGER
  (`ForeignFn.arity`, `LinkError.arity`, until abi-match PR C3) and the
  image more than eight SSE (`ImageCheck.sseProblems`); the register
  predicate `AbiSig.fitsRegs` planned for it was removed by decision
  50's PR C2c (below). A seven-`long` internal signature passes the
  first and fails the second. The outgoing-call check
  (`callArgsOk`) keeps the stack: at most 6 + 16 INTEGER arguments, the
  ones after the sixth on the stack (`Emit.maxArgs`), and at most 8 SSE
  arguments, all in registers (SSE stack arguments are out of scope).
  The intake's two call gates share the per-class upper bounds, 22
  INTEGER and 8 SSE arguments (`Slice.intCount`, `Slice.sseCount`;
  landed in S2b2b), and differ otherwise: `Typed.callArity` also checks
  the named-argument minimum (a call passes at least the prototype's
  parameters, C17 6.5.2.2p2), `Slice.checkVaArgs` also refuses a
  trailing argument whose type, after the default argument promotions
  the frontend has already applied (a `float` is passed as `double`,
  C17 6.5.2.2p7), is outside the slice's trailing types, and the
  named arguments' types are checked against the prototype by
  `Typed.argList` (C17 6.5.2.2p7). The proof that the checks pass on every admitted unit is
  `unitChecks_of_lower` (`Proof/Emit/TotalUnit.lean`, for the shipped
  `lower`, at the floats flag since #692's S3b, from the facts of
  `sigOf?` at `true`), whose result
  `Emit.total` takes as its `unitChecks` premise (`Proof/Emit/EmitChecks.lean`
  extracts the per-check facts from a successful emission); its premises
  are the intake's per-bank predicate for signatures and the call bound
  for calls, instead of `Bounds`'s total count of 22. Three cases pin it: 6 `long`
  and 8 `double` parameters, called in both directions; an internal
  (`static`) definition with 22 INTEGER parameters and one `double` (23
  in all), called from the same unit, which the signature check admits
  and a total count of 22 refuses (a foreign prototype with 22 INTEGER
  parameters would be refused by the foreign arity gate either way); and
  a call out through a foreign variadic prototype that satisfies that
  gate, `int v(double, ...)`, with the `double` named first and 22
  trailing INTEGER arguments (23 in all; the fixed parameter's
  conversion is not the trailing promotion, C17 6.5.2.2p7; when this
  case was written a trailing `double` was refused, and since #868 it
  fits both counts too), which tests
  the outgoing-call check alone, since the prototype's fixed signature
  passes a total count too. All are compiled through the intake before
  their ABI is checked. A mutation that reverts either check to the
  total count is killed by them. These end-to-end tests need floating
  signatures through the intake, so they land with S3 (floats switched
  on): S2b2b, which builds with the floats flag off, pins the per-bank
  counts by the intake's unit tests (`bounds_params_per_class`,
  `variadic_per_class`, `typed_callArity_per_class`), emission's
  (`declF`, `fltFunUnit`) and the `f16-*` mutants. S3 owes the test
  named here: `abi/s3-22int-double`, the internal definition with 22
  INTEGER parameters and one `double`, plus the foreign variadic call.
  S3 also owes the update of Theorem 1's docstring in
  `VerifiedCCSpec/Correctness.lean` ("at most 22 parameters per defined
  function, used declaration and called function type", accurate while
  every admitted parameter is INTEGER) to the per-class limit, 22
  INTEGER and eight SSE.

The statement-deps goldens change through `Bounds.tooMany`,
`Slice.checkVaArgs` and `Typed.callArity` (their per-class counts,
`Slice.intCount`, `Slice.sseCount`, `Slice.sseTy`); no `AbiVal` or
`AbiSlot` parameter type changes. The commit is marked TRUSTED and
explains this.

**Status (floats PR 2, the ABI at the target).** Landed (and, but for
`AbiVal.sse` and the TRUST.md premises, removed from the target by
decision 50's PR C2c, above):
- `AbiVal.sse`, `AbiSlot`, `argVals`/`retVal` over the `%xmm` registers,
  `AbiSig.fitsRegs` in `extOf`, both boundary steps and `Boundary`
  (the intake's `bounds.params`, emission's `callArgsOk` and
  `unitChecks`, and the checked link's `ForeignFn.arity` with
  `LinkError.arity` still bound the total count by six when this was
  written; since call-stack-args `callArgsOk` bounds a call by 22,
  `Emit.maxArgs`);
- `abiSlot` for the interface;
- the TRUST.md premises of section 3;
- `classify_scalar_agrees` (`VerifiedCC/Target/ClassifyAgree.lean`,
  deleted in decision 50's PR C2c, when the boundary relation took the
  classifier into the trusted base).

**Status (floats PR 2b, the ABI on the C side).** Landed: `ToAbi.f32`,
`ToAbi.f64`, `OfAbi.f32`, `OfAbi.f64` and `ToAbiRet.missingFlt`, so a
`float` or `double` crosses the boundary as an `AbiVal.sse`. PR 1's
interim rules narrowed to `long double`, which has no ABI value
(`noAbiTy`): `FltCallOut`'s first case, `CallStep.external`'s and
`Step.retOutUB`'s result premises and `ArgsReadable`. `Step.callInFltUB`
and `ParamsLaidOut` are gone: on the default target a `long double`
parameter has a layout (16 bytes, C17 6.5.3.4p2) but no ABI value (no
`abiFmt`), so the boundary excludes it and they never applied. `long double` is excluded
by type, not format (`abiFmt`, shared with the target's `abiSlot`): on
`x86_64_linux_ldbl64` it has a layout and GCC passes it as SSE, but its
ABI transfer is deliberately unsupported, so a callback with such a
parameter is outside the domain even where it could not be placed.

**Status (floats PR 2c, K&R `float` parameters).** Landed:
`BindParams.consFlt`, the relational entry conversion of a parameter
whose declared floating type is not the one its argument is passed as
(a K&R `float` parameter, whose argument is promoted to `double`): any
rounding `FltConv` permits (6.9.1p10, 6.3.1.5). So such calls, by the
units or the environment, are ordinary steps, and PR 2b's interim rules
for them are gone: `FltCallOut`'s second case and `Step.callInUB`'s K&R
premise.

**Status (floats PR S2b1, the linked-image check's contracts).**
Landed, revising the plan above, whose `AbiSig.fitsRegs` decision 50's
PR C2c removed:
- `ImageCheck.ForeignFn` carries per-class counts, not a slot list: its
  INTEGER arguments (`arity`, the link model's arity, which the trusted
  link text already describes as a number of integer arguments, so
  `Link.lean` and the statement's `ForeignFor.arity` are unchanged), its
  SSE arguments (`sse`) and its result's class (`sseRet`, a result in
  `%xmm0`). Within the registers, which was all the compiler passed then
  (since call-stack-args a call also passes up to 16 INTEGER arguments
  on the stack; the counts describe the fixed parameters),
  SysV gives each argument the next register of its own class, so the
  counts fix the occupied registers of each bank whatever the order of
  the classes (which parameter uses which register is the prototype's);
- `ImageCheck.protoOf` counts a prototype's parameters by class
  (`sseTy`: `float` and `double`, through `C.abiFmt`) and takes its
  result's; `foreignConflicts` and `arityProblems` compare whole
  contracts, so, when the caller supplies the units' prototypes
  (`checkFile`'s `protos`, as the driver does for C units), a contract
  that disagrees with the matching prototype in either bank or in the
  result's class is refused (the prototype
  `double f(void)` places the result in `%xmm0`, so the prototype
  comparison refuses `--foreign=f:0`, an INTEGER or `void` result,
  against it);
- the per-class bound: six INTEGER arguments by `LinkError.arity`, as
  before, and eight SSE ones by the image check (`sseProblems`);
- `--foreign=NAME:N[+M][:sse|:int]` (`CheckImage.parseForeign`):
  `NAME:N` keeps its meaning (`N` INTEGER arguments, an INTEGER or
  `void` result).

Deferred to PR S2b2, which first passes a floating value: emission's
per-class caps (with `Bounds`'s `[bounds.params]` per class, imported by
the emission checks). When this was written the intake refused floating
point, so these saw INTEGER-only signatures, for which the total and the
INTEGER count agree; since #692's S3b they see floating signatures, and
the counts are per class (S2b2b).

**The shared classifier (F13).** PLAN.md and PROFILE.md require one
classifier, `lean-verified-asm`'s `X86Asm.Call.classify : Signature →
List CType → CallLayout`. It already handles every scalar:
- `Scalar.float`/`double` are one SSE eightbyte;
- `complexFloat` is two SSE leaves in one eightbyte, so one `%xmm`;
- `complexDouble` is two eightbytes, so two `%xmm` registers;
- `placeArg` puts an argument wholly on the stack when its classes do
  not fit the remaining registers (`fitsInRegs`). That is the rule
  milestone 9 states for complex arguments.

The design:
- **Adapter** (new, untrusted, proved): `Abi.callType : Target → CType →
  Option VerifiedAsm.Call.CType` maps `int k`, pointers, `float` and
  `double` to `Scalar`, from the frontend's layouts. Selection uses
  `classify` for every call, entry and return. The integer-only calls of
  milestone 3 then go through it too, which removes the compiler's
  private six-register rule.
- **The lifting does not call the classifier.** Its rule above is small
  and readable. One lemma, `classify_scalar_agrees`, shows that for a
  signature of single-eightbyte scalar types within F16's bound,
  `classify` places the
  k-th INTEGER argument in `intArgReg k` and the k-th SSE argument in
  `xmm k`, each as one piece at offset 0 of the type's size, and the
  result in `%rax` or `%xmm0`. It follows from
  `X86Asm.Call.Properties` (`argPieces_xmm`, `placeArgs_regs`) plus a
  direct induction. So the classifier stays out of the trusted base.
- **`__int128` is outside this ABI slice** (F16). Under SysV,
  `__int128 f(__int128 x, double y)` passes `x` in two INTEGER registers
  and returns in `%rdx:%rax` (low half in `%rax`), so the one-piece rule
  and the agreement lemma above are false for it. The intake rejects
  any parameter or result of a function type whose type is wider than
  eight bytes (`[floats.abi-width]`; today this means `__int128` and
  `unsigned __int128`, whatever lane A admits for them as values).
  Supporting them meant counting INTEGER eightbytes in `AbiSlot` (a
  two-piece slot) and in `fitsRegs`, which belongs with the aggregate
  ABI slice, where multi-piece arguments arrive anyway. Since decision
  50's PR C2c the boundary relation already places a 16-byte INTEGER
  value as the classifier does (`Abi.AbiMatch`), so what remains is the
  intake's and the emitter's.
- **Complex reuse.** The complex slice adds `complexFloat`/
  `complexDouble` to the adapter, and to the lifting's rule (one SSE
  slot of 64 bits holding both parts, or two slots of 64 bits), then
  re-proves the agreement lemma. The stack case (only one SSE register
  left) comes with the stack-argument slice, which the complex slice
  depends on anyway (milestone 9's "seven named `double`s" test).
- **Varargs** (a later slice): `%al` (the classifier's `CallLayout.al`)
  and the register save area (`X86Asm.Call.Varargs`) for SSE arguments.
  Since S2b2b the emitter sets `%al` before every call to the number of
  its SSE arguments (`Frame.alSet`: `xor eax, eax` for none), an exact
  and so valid bound (psABI 3.5.7, `AlOk`). With the floats flag, which
  the shipped intake pins on since S3b, a variadic call may pass a
  floating named argument (`int g(double, ...)` called as `g(0.25, 1)`)
  and, since #868, `double` trailing arguments (`printf("%f", x)`; a
  `float` one reaches the call promoted to `double`,
  `Slice.checkVaArgTy`), at most eight SSE ones in all, and its `%al`
  counts both.
  Variadic definitions are admitted since varargs-defs PR 1a, with
  their builtins (`va_start`, `va_arg`, `va_copy`, `va_end`) still
  refused (`slice.expr`): a variadic function's prologue spills
  `%xmm0`-`%xmm7` into its register save area (`Frame.vaSpill`, by
  `movaps`), and a call passes at most eight SSE arguments, so none
  reaches the overflow area. The C semantics lays out variadic SSE arguments in a variadic definition's
  register save area, and past the eight vector registers in its
  overflow area (named SSE parameters only set the initial cursors:
  register-passed ones advance `fp_offset` by 16 each, stack-passed ones
  `overflow_arg_area` by 8 each, `vaFixed`),
  since Quake Q4-1 (`vaClass`, `fp_offset`, `Red.vaArgSse`,
  `Red.vaArgSseOvf`;
  docs/C-SEMANTICS.md, *Variadic functions*), ahead of the compiler.

## 9. The compiler

Following `docs/design/COMPILER-ARCH.md`, section 6 (*Later language
slices*). Every item adds new constructors or new cases, so that lanes A
and B are not disturbed.

**`IR/Types.lean`.** `FFmt := f32 | f64` with `FFmt.width`, and
`Sty.flt (f : FFmt)`.

**`IR/Expr.lean`** (pure and deterministic):
- `fconst (b : BitVec f.width) : Expr (.flt f)`;
- `fcmp (op : Cmp) (a b : Expr (.flt f)) : Expr .cint`;
- `ftrue (a : Expr (.flt f)) : Expr .cint` (`!= 0`);
- `itof (a : Expr (.int w s)) : Expr (.flt f)`;
- `ftoi (a : Expr (.flt f)) : Expr (.int w s)`, with the undefined case
  in `Expr` evaluation, as for integer division;
- `fneg`, `fabs` (exact).

**`IR/Instr.lean`** (relational, F14): `fbin (f) (op : add | sub | mul |
div) (x : Temp (.flt f)) (a b : Expr (.flt f))`, `fsqrt`, and `fdemote`
(`double → float`) and `fpromote` (`float → double`). Each steps to any
result its `Permitted` predicate allows. Making them instructions keeps
`Expr` evaluation a function. It also leaves milestone-8 passes free to
commute operands, which a deterministic x86 `Expr` semantics would
forbid. `lower` already flattens calls into instructions, and it
flattens these the same way.

**Status (floats PR 3a, the IR).** Landed, under the names below:
- `Sty.flt (f : C.FFmt)`, the C semantics' format, with `FFmt.bits`;
- `Expr.fconst`, `fneg`, `fcmp`, `ftruth` (the `ftrue` above), `itof` and
  `ftoi`, evaluated by the C semantics' functions (`fltNeg`, `fltCmp`,
  `fltTruth`; `intToFltS` and `fltToIntS` at a width and a signedness,
  where `C.intToFlt` and `C.fltToInt` take an integer kind). An operand
  of another format has no value;
- `Instr.farith` (the `fbin` above) and `Instr.fconv`, one instruction
  for both directions and the same-format case, stepping as `C.FltArith`
  and `C.FltConv`;
- in `Cfg`: the chunk `.flt f`, `ToAbi`/`OfAbi` at `AbiVal.sse`, and
  `ToAbiRet.missingFlt`;
- the flat semantics computes the x86 results (`farithBits`, through
  `X86Float.C.BinOp.eval`, and `fconvBits`), and the memory bridge
  shows that the C view permits them (`Bridge.instr_sim`). Since
  AARCH64.md's R7-i the flat semantics computes the layout profile's
  operations (`IR.FltOps`, `FlatProfile.flt`); `farithBits` and
  `fconvBits` are their x86-64 instance, and the bridge asks only
  `FltOps.OK`.

Landed since: `lower` of floating expressions (floats PR 3b; see the
status of floats PR 3b-1 below; since #692's S3b the shipped `lower` is
`lowerAt true`), and the intake of floating programs (#692's S3b,
section 16, the S3b note).

Not yet:
- `fabs` and `fsqrt`. The C semantics has rules for `__builtin_fabs` and
  for `__builtin_sqrt` off its domain error (`Red.fltBuiltin`); the
  intake refuses both.

Selection itself is done (step 6). Until S3a, `Select.funcFltFree`, part of `FuncExtra`, kept
  floating operations, floating types where the ABI passes them, and
  floating block parameters and edge arguments out of the selected code; S3a drops it and proves `Select.correct` for
  floating code (section 16, the S3a note), and `FuncExtra` has no
  floating condition.
  Floating temporaries get the register numbers 5 modulo 6
  (`Select.tempId`). The other temporaries and the scratch registers
  keep their numbers. The argument registers' numbers double, which
  grows `spillAll`'s area only when an argument register has the
  highest number. The pipeline runs the register allocator
  (`Regalloc.unit`) before emission, and it renames the registers.
  Since S2b2b emission passes a floating parameter, argument or
  result in the SSE registers ("As built: the ABI at emission" below);
  `unitChecks` counts defined functions' and declarations' parameters
  per class (`regsFit`) and bounds a call's arguments per class
  (`callArgsOk`); `Mx.Func.Ok` no longer refuses one (its `sigNoFlt`
  is gone). Emission's totality with the flag was S3's (section 11),
  with the `sigOf?` changes; as built (S3b), `unitChecks_of_lower`
  holds for the shipped `lower`: `lowR_good` and `lowS_good`
  (`Proof/Lower/EmitFacts.lean`, used only by `Proof/Emit/TotalSource.lean`)
  take the typing at the flag, and `CallGood` asks for `sigOf?` with it
  and for `Typed.funTypeOk` of the call's type with it, whose parameters'
  classes `Proof.Emit.sigOf?_classes` reads;
- conversion to `_Bool` is `ftruth`, never `ftoi` at `.int .b8 false`
  (6.3.1.2p1). `ftruth` gives an `int`, which `conv` narrows to
  `.int .b8 false`. Lowering must choose this from the C type.

**Status (floats PR 3b-1, the intake and the lowering behind a flag).**
The names of section 9 are now those of the IR: `ftrue` is `ftruth`,
`fbin` is `Instr.farith`, and `fdemote` and `fpromote` are the one
`Instr.fconv`. Landed:
- the floats slice, behind a flag of the trusted intake:
  `Slice.checkAt (floats : Bool)` and `Typed.checkAt (floats : Bool)`,
  with the predicates `Slice.InSliceAt floats` and `Frontend.TypedAt floats`.
  `Slice.check`, `Typed.check`, `InSlice` and `Typed` name the language
  the compiler accepts, the `false` instances; `Slice.check` and
  `Typed.check` are the two places the pin lives, and `Correctness.lean`'s statements are unchanged. The pin
  flips to `true` when floats join the compiled language (after 3b-2 and
  selection). The mutations `fl3b-slice-pin` and `fl3b-typed-pin` flip
  the two definitions, and `IntakeTests.float_unit_rejected` and
  `LowerTests.typed_check_pin` kill them;
- with the flag, the floats slice is the floating *scalars*: unqualified
  `float` and `double` objects (locals, globals and their initialisers),
  parameters and results; floating constants, `-`, `!`, the truth value
  of a condition (`if`, the loops, `?:`, `&&`, `||`, the conversion to
  `_Bool`), the four arithmetic operators, the comparisons, the
  conversions between the formats and to and from the integer types,
  assignment, compound assignment and `++`/`--` at a floating
  computation type, and the calls that pass and return them. Refused
  even with the flag: arrays of floating types, pointers to them
  (both need a floating `Ty` in the lowering's object types),
  qualified floating types, `long double` and `_Complex` (the frontend
  or the slice), the floating builtins (`fabs`, `sqrt`), compound
  assignment to a `_Bool`, and every file-scope `#pragma STDC
  FENV_ACCESS` (`Slice.fenvPragmas`: the frontend flags the floating
  operations in the scope of `FENV_ACCESS ON`, but not an implicit truth
  test such as `!x`). A structure's array member may be of a floating
  type: its elements are initialised by stores at their offsets, but no
  expression reaches them, since that takes a pointer to a floating
  type;
- `Lower.styOf?` maps `float` and `double` to `.flt f`, and the lowering
  of the floats slice's expressions: arithmetic is `farith`, comparison
  `fcmp`, negation `fneg`, truth `ftruth`, the integer conversions
  `itof` and `ftoi`, and the conversions between the formats `fconv`
  (a conversion to `_Bool` is `ftruth`, then `conv`). The lowering has
  its own flag too (`Lower.unit … (floats := false)`, a default
  parameter threaded through `rvalue`, `stmt` and `func`); `lower`
  leaves it off. Floats PR 3b-2, or the selection flip, removes that
  flag, once `Lower.correct` holds with it on;
- `MatchExpr.TyOK` of a floating temporary now also says the value is
  not a floating value of the other format, as the bridge's `FltOk`
  does: `ftruth` and the floating operators check the format of their
  operand, so 3b-2's simulation needs it.

**Status (floats PR 3b-2a, the lowering's code with the flag on).**
The relations describing the lowered code (`Proof/Lower/Code.lean`) are
indexed by the flag: `LowRAt X fl`, `LowLAt`, `CalleeRAt`, `LowArgsAt`,
`CondRAt` and `TruthRAt`, with one constructor per floating case of
`rvalueNode` at `true` only (`fconst32`, `fconst64`, `fltConv` through
`FltConvR`, `fneg`, `farith`, `fcmp`, `fcompound`, `fincDec`, and the
`flt` cases of `condOf` and `truthInto`); `LowR := LowRAt X false` and the
others are the instances the proofs use, so their case analyses have no
floating case. `rvalue_inv`, `lvalue_inv` and `list_inv` hold at either
flag; so do the syntactic facts of the lowered code (`lowR_jf`,
`lowR_atoms`, `lowR_temps`, `lowR_plain`; `lowR_good`, from the typing
without the flag).

**Status (floats PR 3b-2b, the result types with the flag on).**
`lowR_valOkT` (`Proof/Lower/LowRTy.lean`) and `lowArgs_valOkT`: with the
typing facts of `Typed` with the flag, a lowered expression's result has
the lowered type of its slice type (`ValOk`) or of its floating type
(`FltOk`, the type `styOf?` gives with the flag). `lowR_valOk` remains
the instance without the flag.

**Status (floats PR 3b-2c, the match with the flag on).** The match
relation of expressions in mid-evaluation (`Proof/Lower/MatchExpr.lean`)
is indexed by the flag: `MRAt`, `MLAt`, `MCalleeAt` and `MArgsAt`, with
the floating nodes of `LowRAt` (`fltConv`, `fneg`, `farith`, `fcmp`,
`fcompound`, `fincDec`) at `true` only, and `MR := MRAt … false` and the
others for the simulation without the flag. A call's arguments are of
their types with `FltOk` too at `true` (`ArgsTy`). The match's facts that
do not step (`done`, `bounds`, `valSet_run`, `seqEq`, `good`, `src_any`,
`mr_plain`, `LowArgs.toM`) hold at either flag; `catchUp` and `decomp`,
which follow C's steps, are the next layer.

**Status (floats PR 3b-2d, catching up and decomposing with the flag
on).** The typing facts of runtime expressions are indexed by the flag
(`SrcTAt`, `TRAt` in `Proof/Lower/CatchUp.lean`; `SrcT`, `TR` without
it), and their operands' facts (`srcT_kids`, `srcT_seqRest`) hold at
either flag, from `nodeF` for the floats slice's nodes. C catches up on a
code-free operand at either flag (`LowRAt.catchUp`, `MRAt.catchUp`,
`MCalleeAt.catchUp`, `MArgsAt.catchUp`); the new code-free operand is a
floating constant, which C evaluates to its bit pattern, the lowered
`fconst`'s value (`fconst_cu`, `Red.floatConst`). The heads of the
decomposition (`Proof/Lower/ExprDecomp.lean`) are indexed by the flag
(`OwnAt`, with the floating nodes' own instructions at `true`: `fltConv`,
`fneg`, `farith`, `fcmp`, and the load of `fcompound` and `fincDec`; the
head shapes of `Proof/Lower/StepParts.lean`), and so is the
decomposition (`DecompAt`, `MCtxAt`). `MRAt.decomp` and `LowRAt.decomp`
hold at either flag, and a head matches its own code at either flag
(`OwnAt.toMR`). When 3b-2d landed, the steps of the floating heads
(`HeadOK`), the combined floating redexes and the assembly remained;
3b-2e and 3b-2f (below) did the first two.

**Status (floats PR 3b-2e, the floating heads' own steps).** A head's
steps are indexed by the flag (`HeadOKAt`, `AdvAt`, `HeadStepsAt`; the
names without `At` are at `false`). Each floating head whose own code is
one instruction steps as C does (`Proof/Lower/ExprFlt.lean`): `fneg` is
`Red.fneg`; `farith` is `Red.farith` and `fcmp` is `Red.cmpFlt`, unless
the operands' accesses conflict; `itof`, `ftoi` and `fconv` are
`Red.conv` with `Conv.intToFlt`, `Conv.fltToInt` and `Conv.fltToFlt`.
Where the lowered instruction has no step, C has no rule either (an
indeterminate operand; `(unsigned char)300.0`, C17 6.3.1.4p1). The
nondeterministic results (`FltArith`, `FltConv`) are the same choice in
both semantics. `itof` takes the signedness of the operand's lowered
type, so `MRAt.fltConv` and `OwnAt.fltConv` carry the operand's
`ValOk ∧ FltOk` (as `MRAt.ptrAdd` carries its index's `ValOk`), from
`lowR_valOkT` at the decomposition; with the typing (`conv_src_ty`) the
operand is then an integer type of at most 64 bits of that signedness
(`itof_src`). The truth value of a floating operand is its `ftruth`, no
code (`CondRAt.flt`; `ready_ftruth`): `!e` and `(_Bool)e` take their
steps at either flag (`head_logNot`, `head_toBool`), `&&`, `||` and
`?:` their branch on the condition (`cond_headsAt`), and the second
operand of `&&` and `||` its `ftruth` (`TruthRAt.flt`, `head_logRight`).
A `void` expression has no lowered
result at either flag (`lowR_void`, for the chosen operand of a `void`
`?:`). The remaining heads went to the flag in floats PR 3b-2g (below).

**Status (floats PR 3b-2f, the floating combined redexes).** A
floating compound assignment (`Red.fcompound`) and a floating `++`/`--`
(`Red.fincDec`) are simulated as the integer ones are
(`Proof/Lower/CombinedFlt.lean`): between the lowered load and store
only the lowered code advances, C staying at the redex, and at the store
the simulation matches C's one combined step, or C's redex is
undefined. The stages hold the
values each lowered instruction chose. A compound assignment's
(`FCompStage`) run the conversion to the computation type (`itof`,
`fconv`), `farith`, and the conversion back (`ftoi`, `fconv`). A
`++`/`--`'s (`FIncStage`) run only `farith`, of the loaded value and
`1.0` already in the object's format (`fltOneE`). In both, the lowered
`store` is C's step with the same choices (`C.FltConv`, `C.FltArith`;
`conv_lcv`, `lcv_conv`), unless the store clashes with an operand's
unsettled write: then the lowered store still succeeds, but C's redex is
undefined (C17 6.5p2; `WriteClash`, `RedWrong`). An instruction with no
step gives an undefined execution of C's redex, the one with the values
the target's steps chose: a result with no conversion back to the lvalue's type is
`RedUB.fcompoundBack` (`int i = 0; i += 3e9;`, C17 6.3.1.4p1), and
otherwise the load's result has no completion (`CombinedLoadUB`, now
also for `Red.fcompound` and `Red.fincDec`, from `RedUB.placed`). The
conversion kinds are `Typed`'s (`usualArith` to the computation type,
`assign` back, `fcomp_kinds`). The mid-stage relations are indexed by
the flag (`MidHAt`, `MidRAt`, with the floating redexes at `true`), and
so are their steps (`MidHAt.step`) and the combined heads' loads
(`own_enter`, `EnterOK`). When 3b-2f landed, the expression match the
seams serve (`MidM`, `exprMatch`) and the statements of the seams
themselves (`MidEnter`, `MidStep`) were still at `false`. The match has
since been put at the flag in 3b-2h1 (`MidMAt`, `exprMatchAt`), the
seams' statements in 3b-2h2 (`MidEnterAt`, `MidStepAt`), and the seams
proved there in 3b-2h4 (below). When part B landed, what remained of
floats PR 3b-2 was the rest of the assembly, listed below (its part A,
the statement simulation at the flag, and its part B, the calls, the
returns and the environment at the flag, had landed): the startup memory's object sizes (`objPos_init`), the
target's progress (`exprMatch_codeOK`,
`rel_progress`), the construction of `SettingAt` from a successful
lowering at the flag and the linked source's premises (its
well-formedness, `WF`, which lowering each unit does not give: units
that each lower can define the same external symbol), with its
`DefsOKAt` and `ObjsPos` fields, as `sliceFacts_setting` gives them at
`false` (`DefsOKAt` itself is at either flag, and
`SInvAtTests.dblUnit_defsOKAt` proves a concrete `true` instance),
`Lower.correct` and the lowering's totality (`Lower.total`), all then
at `false` or open. Parts C and D have since put them all at the
flag (`objPos_init`, `rel_progress`, `settingAt`, `correctAt` in part
C, `Lower.total` in part D, below).

**Status (floats PR 3b-2g, the heads at the flag).** Every head's own
steps hold at either flag (`HeadOKAt`): the integer heads of
`Proof/Lower/ExprOwn.lean` (a value's `set`, the load, the integer and
pointer conversions, `-`/`~`, the bit builtins, arithmetic, comparisons,
pointer difference, assignment; not a call instruction's step, which
is `call_reach`'s, below), the `ptrAdd` of pointer
arithmetic and the copy of a `?:`'s chosen value (`head_ptrAddLast`,
`head_condValRight`), and the head parts of `StepParts` (`cond`,
`ptrConv`, `ovf`, `copy`, each `∀ fl, HeadStepsAt fl …`; the stuck parts
need no flag). `own_headOK` takes `OwnAt` at either flag and gives
`HeadOKAt` for every head but two kinds: a combined redex
(`CombinedHead`, the floating ones included), whose load enters the
mid-stage (`own_enter`, `MidHAt`), and the `trap` of `__builtin_trap()`,
which the expression step handles apart. The floating heads are
`Proof/Lower/ExprFlt.lean`'s, and `OwnAt.headOf` covers `OwnAt.fltConv`. A load or an assignment of a
floating object takes its access from the object's floating type
(`flt_access`). At the flag an integer head can meet the floating typing
(`Typed.nodeF`, `tr_nodeFl`): an integer conversion or comparison of a
floating operand whose lowered operands are integers. There C goes
wrong, since C converts or compares a floating operand only when its
value is a floating one, and the operands' values have their lowered
integer types (`conv_flt_wrongs`, `cmp_nonInt_wrongs`). Pointer
conversions have no floating typing (`Slice.fltConvOk`). When 3b-2g landed,
the statement relations and the expression match at the flag (`LowSAt`,
`LowKAt`, `FullRAt`, `FullMAt`, `MidMAt`, `exprMatchAt`) and the seams
(`MidEnterAt`, `MidStepAt`) were still to come; 3b-2h1 to 3b-2h4 below
did them.

**Status (floats PR 3b-2t, the typing invariant at the flag).** C's
typing invariant is indexed by the flag (`TInvAt ps fl`, with
`TypedKAt`, `TypedCAt`, `ExprTAt`, `TypedFAt`; `Proof/Lower/TInv.lean`).
Its expression part is `TRAt` at the flag, which gives the heads their
typing at `true`. The type of an `if`'s or a loop's controlling
expression is `condTy fl`: one of the slice's integer and pointer types,
and with the flag also unqualified `float` and `double`. All of these
are C17 scalar types (6.2.5p21; 6.8.4.1p1, 6.8.5p2). A `switch` still
takes an integer controlling expression (6.8.4.2p1). Every C step keeps it for units with `TypedAt fl`
(`TInvAt.cstep`), from a source state with the progress invariant at
the same flag (`Progress.SInvAt fl`, since floats PR 3b-2h3). That covers entering a definition
(`tinv_entry`, `Typed.func … fl`), the statements and their
continuations, the redex steps (`red_TR`, `plug_TR`, `RStepA.tr`, now
at the flag), and calls and returns. The names without `At` are the
`false` instances (`TInv`; `TInvAt.cstep` at `false`, for units with `Typed`), so the
simulation and its source of the typing (`Progress.UnitsAt.typed`, of
`Typed` at `false`) are unchanged.

**Status (floats PR 3b-2h1, the relations at the flag).** The
relations of the lowering of statements are indexed by the flag
(`LowSAt`, `LowStepAt`, `LowSLAt`, `LowIAt`, `LowIsAt`, `LowGAt`,
`CondSAt`, `TestSAt`, `SwVAt`; `Proof/Lower/CodeStmt.lean`), with the
expressions' (`LowRAt`, `CondRAt`) and the scalar types (`styOf? … fl`)
at the same flag, and `stmt_inv` and `func_inv` describe the lowering at
either flag. So are the continuations (`LowKAt`), the full expressions'
uses (`FullRAt`, `DecRAt`), the starts (`StartAt`), the expression match
(`FullMAt`, `MidMAt`, `exprMatchAt`, with its resumes) and the
activations (`ActRAt`, the function lowered at the flag). The match of an
initialiser's value (`StartAt.init`, `FullRAt.init`) asks the subobject
for a type of `initTy fl`: one of the slice's types, and with the flag
also an unqualified floating one, as `Typed.initStep` does. The raw
lowering (`initStep`, `LowIAt.store`) has no such guard: it also lowers
a store to a `const double` subobject, which the match leaves to the
typing. A floating condition
branches on its truth value (`CondRAt.flt`, `ftruth`). Every start
matches at the flag (`exprMatch_start`, from `TInvAt ps fl`); for
`return e` the lowered result has the function's lowered result type
(`retR_start`): with the flag, `Typed` asks `e` for the function's
slice or floating type (`sameVal`), and the lowered function's result
type is its lowered type (`sigOf?_ret_of`). The names without `At` are
the `false` instances, so the statement simulation is unchanged.

The stages of floats PR 3b-2 after 3b-2g, and where each assumption is
discharged. 3b-2h1 to 3b-2h4 and the assembly's parts A to D have
landed; the pin flip is open:
- floats PR 3b-2h1: the relations at the flag, above;
- floats PR 3b-2h2: the relations and statements of the step at the
  flag. These are the overall relation's parts (`StRAt`, `MSAt`,
  `SuspRAt`, `FrameRAt`, `StkRAt`, `ReachAt`, `HandoffAt`, `ExprAtAt`,
  `StepOutAt`). They also cover the setting and the invariants:
  `SettingAt`, which lowers with `lowerAt fl`, the intake's decision at
  the flag (`sourceCheckAt`) and then `Lower.unit` at the flag; and
  `InvAt`, which takes `TInvAt ps fl`. Finally they cover the step's
  parts as statements: `StepPartsAt`, `MidStepAt` and `MidEnterAt`.
  Symbol resolution and the functions and declarations of the lowered
  units hold at either flag (`resolve_refOfAt`, `funcIn_of_funDefInAt`,
  `decls_protoAt`, `ActRAt.atomR`);
- floats PR 3b-2h3: `Progress.UnitsAt fl` and the progress invariant at
  the flag (`Progress.SInvAt`, `GE`, `GR`, `NodeOK`, `GoodSAt`,
  `GoodKAt`, `GoodCAt`, `GoodStepAt`), which `SettingAt` and `InvAt`
  take. At `true` its statements and initialisation steps are typed by
  `TypedAt true`; `GE` has the floating constants of a format of the
  target (`GEAt.floatConst`); `NodeOK` has the calls whose arguments and
  result are not excluded from the ABI boundary (`noAbiTy` is `false`:
  no complex type, and no floating one without an ABI format); and a
  returning state's result type is not excluded either. The steps keep
  it at either flag (`SInvAt.step`). For units with `UnitsAt fl`, a
  state with it and the jump invariant (`JInv`) is final, undefined
  behaviour, an environment violation or a trap, or has a step
  (`SInvAt.progress`), so `C.progress` holds of `UnitsAt fl`. The
  expression facts (`GE`, `GR`, `NodeOK`) and the returning state's
  clause take no flag: only the typing facts do; `TInvAt.cstep` takes `SInvAt fl`. The ABI facts are at
  the flag too: `AbiTyRAt fl` and `RetTyRAt fl` (of `styOf?` at the
  flag, and of a type `noAbiTy` does not exclude: `long double` of the
  format of a `double`, which `styOf?` lowers by its storage, does not
  cross), in `DefOKAt fl` (`DefsOKAt fl`), in `FrameRAt.pending`, and in
  `RetsOKAt fl`, which holds at either flag (`retsOKAt`). `ParamOK`
  takes no flag: a floating parameter has the floating kind the caller
  passes, so not a K&R `float` passed as a `double`, which C converts at
  entry (`C.BindParams.consFlt`); the intake at the flag refuses a K&R
  definition with a `float` parameter, passed as a `double`
  (`slice.function`; one with a `double` parameter, static, is in), so this
  refuses no unit it admits. `DefsOKAt true` stays a hypothesis of
  `SettingAt true`, satisfiable (`SInvAtTests.dblUnit_defsOKAt`, of
  `double f(void) { return 1.0; }` and its lowering at `true`). When
  3b-2h3 landed, its proof from the lowering at `true` for every unit was
  open, `sliceFacts_setting` being at `false`; the assembly's part C has
  since put `sliceFacts_setting` at the flag, and it stays a field of
  `SettingAt true`, which `settingAt` builds;
- floats PR 3b-2h4: the expression step's parts and seams at either
  flag, so the expression-step theorem at `true` (`exprMatch_step_all`)
  takes no part or seam as a hypothesis: only its premises, the setting
  (`SettingAt true`), a matched expression state (`MSAt`), its
  invariant (`InvAt true`) and a target step from a statement `S` with
  `NotCall S`. When 3b-2h4 landed, `ExprFacts.step` was at `false` and
  the theorem at `true` stood alone; the assembly's part A has since
  put it into the facts at the flag (`ExprFactsAt`, `exprFactsAt`). The steps of call instructions,
  `callUB` included, are the calls' proof's. When 3b-2h4 landed,
  the calls' match (`exprMatch_call`, which proves `CallReady`, a ready
  call or C's silent failure, or a handoff), the call step's simulation
  (`call_reach`, the call transition and its label), and the target's
  progress were at `false`; the assembly's part B has since put the
  first two at the flag, and part C the target's progress (it was at `false`): `exprMatch_codeOK` (if the residual
  lowered code has a first statement, it is `StOK`; it can be empty, as
  after a true `do` condition, where the target continues by
  `skipLoop`) and `rel_progress` (from a matched
  state that is not final, C goes wrong or gets stuck, the target
  traps, or it has a step). The expression-step theorem itself takes the
  target's step (`Lc.Step`) as a premise. `StepPartsAt`' `done`, `dec`
  and `ready` hold at either flag (`stepPartsAt`), and so do the
  seams (`midStep_holds`, `midEnter_holds`); `exprMatch_step_of`
  combines the parts and the seams, its premises, which
  `exprMatch_step_all` supplies, with the heads' typing at the flag from
  `TInvAt ps fl` (`InvAt.typed`).
  The relations of two cases were already at `true` (3b-2h1 and
  earlier); this PR proves their full-expression steps: a floating
  condition, related with no code (`CondRAt.flt`), whose truth value is
  ready from the value's (`ready_ftruth`, in `done_cond`) once the
  operand's own code has run (as `++d`'s load, `farith` and store in
  `if (++d)`), `CondRAt.flt` adding no instruction of its own, and
  whose `done_cond` takes the undefined branch when the value has no
  truth value (an indeterminate one, or a call's missing result, C17
  6.9.1p12); and a
  floating subobject of an initialiser whose type `initTy true` admits
  (an unqualified `float` or `double` of default alignment,
  `Slice.QualType.flt?`; not a `const double` member), whose access is
  its format's chunk (`accessOf_initTy`, in `done_init`). The paths of a `switch`'s jumps are at the flag
  too (`PathRAt`, `SeekRAt`, `lowS_seek`, `enterR`). The statement
  simulation (`SimStmt*`) stayed at `false`: it is the assembly's;
- the assembly, part A: the statement simulation at either flag. The
  statement step lemmas (`SimStmt*`, `stmt_reach`), the zero
  initialisations' (`zeroH`, `ZeroHAt fl`) and the facts of the
  expression match the assembly takes (`ExprFactsAt fl`, with
  `CallReadyAt fl`) are at the flag. An initialiser's step that stores
  an expression's value (`initStore_init`) takes the subobject's
  `styOf?` at the flag. The subobjects that step's match admits
  (`initTy fl`) are the first slice's scalar types and, at `true`, also
  unqualified `float` and `double` of default alignment. None is a
  structure or union (`initTy_notComp`), so C's `initStore` premise on
  a composite subobject's volatility holds vacuously. `stmtAt_reach` is the statement
  simulation for `exprMatchAt fl`. It takes the start and the step of
  the expression match at the flag (`exprFactsAt`: `exprMatch_start`,
  `exprMatch_step_all`) and, as hypotheses then still to prove at
  `true`, the code's first statement (`ExprCodeOKH`, `exprMatch_codeOK`
  at `false`), the calls' readiness (`exprMatch_call` at `false`) and
  the step of a ready call (`CallHAt fl`, `call_reach` at `false`).
  Part B discharged the last two, and part C the first. Its tests are `StmtAtTests`;
- the assembly, part B: the calls, the returns and the environment at
  either flag. The calls' match (`exprMatch_call`, `callSearch`, with
  the ready call's arguments at `AbiTyRAt fl` and its signature from
  `sigOf?` at `fl`), the step of a ready call (`call_reach`), the
  returns' (`ret_step`, with `toAbiRetAt_lc`, `toAbiRetAt_c`) and the
  environment's steps (`wait_step`, with an external call's result read
  by `ofAbiRetAt_lc` and the calls in at `DefsOKAt fl`) are at the flag. At `true` a call may pass and return `float` and
  `double` values. Their ABI values are their formats' (`abiTyRAt_cases`,
  `ofAbiAt_c`, `toAbiAt_c`, `Proof/Lower/FrameAt.lean`). At a floating
  parameter, `C.entryVal` is the identity (`entryIds_call`). The binding
  itself converts a K&R `float` parameter's received `double`
  (`C.BindParams.consFlt`, C17 6.9.1p10); for a lowered definition
  `ParamOK` rules that out, since the received and declared floating
  kinds agree. The
  callee's received parameter types are its declared ones up to typedef
  names at either flag (`SF.defIncomingTyAt`, from `Slice.checkFunction`). Compatible
  floating types are the same type, so a call into a definition of the
  linked units has the callee's signature at either flag (`call_sig`,
  `Common.sigOf?_compatIn`; such a callee is not variadic). An
  external call's signature agrees with every declaration of its symbol
  in the lowered units (it is the declaration's, or, for a variadic one,
  starts with its parameters and has its result) (`Common.extSigOK_of_extCallOK`, with the units'
  declarations `us.map (·.decls)`), through the environment's definition
  type, which C asks to be compatible with each declaration and with the
  call's type (`C.ExtCallOK`, C17 6.2.7p2, 6.5.2.2p9). Nothing here
  checks a foreign implementation or its declarations.
  When part B landed, the statement simulation (`stmtAt_reach`) and the
  steps of every matched state (`msAt_reach`: statements, expressions,
  returns and the environment) took only the code's first statement
  (`ExprCodeOKH`), which part C discharged. Its tests are `StmtAtTests`, with a `double`
  argument's ABI values in both directions and the `double (double)`
  prototype's signature and result at `true` only;
- the assembly, part C: the refinement at either flag. The code's first
  statement (`exprMatch_codeOK`) and the target's progress
  (`ret_progress`, `ms_progress`, `rel_progress`) are at the flag, so
  `exprFactsAt fl` takes no hypothesis and `stmtAt_reach` no longer
  takes `ExprCodeOKH`, only its local premises (the setting, the match,
  the invariant and the target's step). The relation of
  the simulation is `RelAt fl`, and `bsimAt fl` is the backward
  simulation of `exprMatchAt fl`. The definitions' facts follow from the
  lowering at the flag (`SF.DefSliceAt fl`, `SF.defOK`,
  `sliceFacts_setting`): a floating parameter is received and declared
  as one floating type (`checkFunction_paramsAt`), aligned as its format
  (`check_align_flt`), and lowered to its format (`flt_facts`). With the
  units' `TypedAt fl` and `Scoped` from the lowering itself
  (`lowerAt_units`), `settingAt` gives `SettingAt fl` from
  `ps.mapM (lowerAt fl) = .ok us` and the linked source's `WF`, before
  any startup memory is chosen. `correctAt` then takes a startup memory up
  to recorded placement facts (`InitMemUpTo`, as `CorrectStatement`
  does), gets its objects' positive sizes from the lowering and it
  (`objPos_init`, from `TypedAt fl`), and gives the refinement:
  `Lower.correct`'s conclusion at the flag. Its closed
  instance at `true` is `ClosedAtTests`: a unit with a floating
  parameter, initialiser, comparison (of `double` operands, an `int`
  result, so not a floating controlling expression) and compound
  assignment, a `switch` on
  an `ftoi`, an `itof` cast and an external call with `double` and
  `float` arguments and a `double` result. The lowering at `true`
  accepts it and the lowering at `false` refuses it, both decided by
  the kernel. Its `WF` is proved, which closes `SettingAt true`
  (`cUnit_setting`) and the refinement (`cUnit_refines`). The binding of
  its `double` parameter to `-0.0` goes through `actR_entry` on that
  setting. `StmtAtTests` has the bit-level fixtures: a mixed `int`,
  binary32 `-0.0` and binary64 NaN argument list, outgoing (encoded the
  same by C and the target, each bridge direction checked) and incoming
  to a callback (decoded the same), a
  binary32 return and a `float` function's closing brace
  (`missingFlt`), a pending `float` call's SSE and INTEGER responses
  (`RetShape`, `EnvViolation`), a mixed callback's `ArgsFit` and its
  `callIn` step's history, and a
  mixed cross-unit signature with the external declaration check
  (`extSigOK_of_extCallOK`, instantiated). `ClosedAtTests` also takes
  the callee and the signature of the call in `f`'s lowered body, checks
  that the callee is the external `g`, and checks the closed unit's
  lowered declarations of `g` against the signature, and
  a unit defining a `double` object at startup (`objPos_init`). Still
  open (later than part D): a concrete matched state with
  `InvAt true` on which the expression step runs (`exprMatch_step_all`,
  and through it `done_cond`, `done_init`, whose handoff (`HandoffAt`,
  C's `Step.initV` done, the match `StRAt.zero` with a `ZeroRun`) leaves
  the store and any address calculation still to run, so a test would
  follow it into the statement simulation (`SimStmtInit.zero_instr`),
  the seams of a floating compound assignment, and `enterR` along a
  `switch`'s path). The closed instance covers these only through the
  general proofs that `cUnit_refines` instantiates; no test runs them
  step by step. 3b-2h4's tests
  (`ExprStepAtTests`) check these cases below that level: truth values
  and single lowered steps (`Lc.Step.ite`, `InstrStep.farith`), the
  whole lowered statements of their sources (an initialiser's
  instructions, a floating compound step's, a floating test's), the
  `switch`'s paths in C and in the lowering, and the seams' statements
  at `true` as types. The stage-level executions of a floating
  combined redex, from its lowered load to its store through `MidHAt
  true`, are `MatchTests`'; no test runs a `ZeroRun`. Also deferred: step-level runs of
  the floating loop continuations and of a `switch`'s own `ftoi`
  selector, byte-level checks of a floating member's `init`, and
  further fixtures (a `float` condition from source, a `for` with a
  first clause and a floating test and step, a floating selector with
  no match and no `default`);
- the assembly, part D: `Lower.total` at the flag (`total`,
  `Proof/Lower/Total.lean`): under the intake's premises at the flag
  (`InSliceAt fl`, `Bounds`, `Names`, `TypedAt fl`, `Scoped`), the
  lowering succeeds with a well-formed `Lc` unit
  (`∃ q, lowerAt fl p = .ok q ∧ Lc.Ok q`, the form composition
  consumes). Its parts are at either flag: the expressions'
  (`Proof/Lower/RvalueAt.lean`: a lemma per form of `Typed.nodeF`, at
  `true`, which the induction uses once the flag is `true`; the calls
  with floating arguments and results; and the mutual induction
  `rvalue_ok`, `node_ok`, `lvalue_succ`, `args_succ` and `list_succ`,
  with the result's type added by `rvalue_succ` and, for a floating
  value, `rvalue_succT`; the
  forms of `Typed.node'` but the call stay in `Proof/Lower/Rvalue.lean`), the
  statements' (`stmt_succ`: a floating test, `CondOk`; an initialiser's
  floating store, `succ_initStoreT`; a floating result, `RetOk`), and
  the functions' and the unit's (`func_ok`, `unit_ok`, with floating
  parameters and results). `ClosedAtTests` proves the premises at `true`
  for the closed unit (and that the slice at `false` refuses it) and
  instantiates `total` there, giving the unit of the closed setting with
  its `Lc.Ok`. The step-by-step run listed open above is still open;
  it does not block selection;
- **the pin flip** (after floats PR 3b-2 and selection), which makes
  `Typed.check` `Typed.checkAt true` (and `Slice.check` `checkAt true`).
  It is the PR that supplies `∀ P ∈ L.units, TypedAt true P`, from the
  intake's `Typed` in `Correctness.lean`. Until then the `true`
  instances have no caller at the top level, and no hypothesis of
  theirs reaches it.

The relations and `exprMatch_start` do not take the progress invariant:
`exprMatch_start` covers every start with its premises (`TInvAt ps fl`,
an activation `ActRAt fl` in the function's context, and a `StartAt fl`
start), floating constants and calls included. Nor do the redex steps
(`red_TR`, `RStepA.tr`, `TInvAt.rstep`).

With part D, floats PR 3b-2 is complete. The lowering's totality holds
at either flag (`total`, part D). Its premises are the five source
predicates at the flag (`InSliceAt fl`, `Bounds`, `Names`, `TypedAt fl`,
`Scoped`), and it gives the successful lowering. `Lower.correct`'s
conclusion holds at either flag (`correctAt`, part C), from the
successful lowerings, the linked source's `WF` and a startup memory
(`InitMem`). It builds the setting at the flag (`settingAt`) and the
startup memory's `ObjPos` (`objPos_init`) and applies `refinesAt`, which
takes the setting, `InitMem` and `ObjPos`. `refinesAt` uses `bsimAt`,
which takes the setting and an environment and obtains the facts of the
expression match (`exprFactsAt fl`) itself. The parts it
assembles hold at either flag too: the expression step
(`exprMatch_step_all`), the calls (`exprMatch_call`, `call_reach`), the
returns and the environment (`ret_step`, `wait_step`), the target's
progress (`rel_progress`), the statement simulation (`stmtAt_reach`) and
the steps of every matched state (`msAt_reach`). None takes a separate
hypothesis such as `ExprCodeOKH`. For the global facts, `stmtAt_reach`,
`msAt_reach`, `exprMatch_step_all`, `exprMatch_call`, `call_reach` and
`rel_progress` take the setting at the flag (`SettingAt`; `rel_progress` also the facts `ExprFactsAt fl`).
`ret_step` takes the units' facts (`UnitsAt fl`), the return facts
(`RetsOKAt fl`) and the
resumption of internal calls (`ResumesInt`). `wait_step` takes the
units' facts, the lowering, `DefsOKAt fl` and the resumption of external calls
(`ResumesExt`). Each also has its own local premises: the step theorems
(`stmtAt_reach`, `msAt_reach`, `exprMatch_step_all`, the latter with a
`NotCall` statement, `ret_step`, `wait_step`) take a match, its
invariant and the target's step; `call_reach` also `CallReadyAt` (a
ready call, or C's silent failure before it); `exprMatch_call`, which
gives `CallReadyAt` or a handoff, a match and its invariant, with no
target step; and
`rel_progress` a related pair whose target is not final (3b-2h4 and the
assembly's parts A, B and C). Still open: the step-by-step run
listed above. `Frontend.Bounds` counts the parameters per register
bank since S2b2b: at most 22 INTEGER (since #755) and eight SSE ones in a
definition, a declaration that is used, or a call's type
(`Bounds.tooMany`), so seven `double` parameters pass the count and a
ninth is refused. Before S3b a definition with seven `double`
parameters that passed the count was refused by the intake's type check
(`Slice.checkTy`, `slice.type`), which the shipped pipeline's `lower`
ran at the flag off, and lowered only through the separate `lowerAt
true`; had the pipeline called `lowerAt true` with nothing else
changed, the next gate, `checkLowered`, would have refused it first,
since it ran `Frontend.Typed.check` at the flag off. Since S3b `lower`
is `lowerAt true` (`Proof.Lower.lowerAt_true`) and both checks are
pinned to `true`, so the definition is accepted. Until S3a a CFG with a floating
operation, or with a floating type in a signature, parameter, block
parameter, edge argument or returned value (such as this definition's),
that reached `checkLinearised` was refused there too (the selection's
`ShapeExtra`, whose `FuncExtra` included `Select.funcFltFree`; a
floating load and store was allowed). S3a drops that condition, so of
the compiler pipeline's three gates the pin flip (S3b) had two left to
move, and moved them; the driver's `sourceCheck` and the statements (`Main.Intake`,
`TotalWTStatement`) move with them, all through the two shared pins
(section 16, the S3a note).

**`++`, `--` and compound assignment** whose **computation type** is
floating (C17 6.5.2.4, 6.5.3.1, 6.5.16.2). Lowering dispatches on
`computeType`, not on the lvalue's type: `int i = 1; i *= 1.75;` has an
`int` lvalue but computes in `double` (6.5.16.2p3 with the usual
arithmetic conversions, 6.3.1.8), so it takes this path, not the
integer arithmetic one: `(double)i * 1.75 = 1.75`, then the conversion
back to `int` gives `1`. That conversion back is the float→integer
conversion of section 5, with its undefined case: `i *= 1e10` is
undefined. Likewise a `float` lvalue with a `double` RHS computes in
`double`, and an integer lvalue with a `float` RHS in `float`.

**Order of evaluation.** For `x op= rhs`:
1. the lvalue `x` is *designated* once (6.5.16.2p3: "the lvalue E1 is
   evaluated only once"): its address goes into a temporary. This is
   unsequenced relative to the evaluation of `rhs` (6.5.16p3: "The
   evaluations of the operands are unsequenced"), and, if `rhs`
   contains a call, indeterminately sequenced with that call
   (6.5.2.2p10). Lowering may do it first;
2. `rhs` is evaluated completely, including any call;
3. only then is `x` *read*, converted to `computeType` (`toCompute`),
   combined with the RHS value (`fbin op`, or the integer operation when
   `computeType` is an integer type), converted back (`fromCompute`)
   and stored.

The read in step 3 must follow the RHS. 6.5.16.2p3 adds that "with
respect to an indeterminately-sequenced function call, the operation of
a compound assignment is a single evaluation", so a call in `rhs`
cannot fall between the read and the store, and since the operation
needs the call's value, the call is wholly before the read. So for `x
+= f()` with `x == 1.0f` where `f` stores `4.0f` to `x` and returns
`2.0f`, the result is `6.0f`; reading `x` before the call would give
`3.0f`, a miscompilation. Without a call, any side effect of `rhs` on
`x` is unsequenced with the read and undefined (6.5p2), so reading after
the RHS is a valid order for every defined program. The C semantics
already has this shape: `Red.compound` (`C/Expr.lean`) fires once both
operands are evaluated, the left to a location and the right to a
value, and only then loads.

**The compound step's undefined branches.** Doing the floating
operation and the conversion back in one step must not hide an
undefined choice. In `int i = 1; i += sNaN;` the permitted results of
`1.0 + sNaN` include `1.0`, which converts back, and NaNs, whose
conversion back is undefined (6.3.1.4p1: a NaN has no integral part
that can be represented, section 5). As for
placements (`docs/C-SEMANTICS.md`, *Placements are not angelic*),
`RedUB.fcompoundBack` makes the redex undefined when **some** permitted
result of the operation has no `fromCompute` result. `Red.fcompound`
still steps with a result that converts back, and `Step.exprUBSome`
adds an alternative step to `.wrong` beside those normal steps; it does
not remove them. Because some source execution goes wrong there, the
refinement guarantee may be relaxed after that trace prefix, and
lowering may take any choice (implemented with the
semantics of floating compound assignment: `fcompound_snan_ub`, the
mutations `fc-back-ub` and `fc-back-slice`). A floating `++`/`--`
computes in its operand's own type, with no conversion back, so it needs
no such case.

Note the distinction: the lvalue's *designation* (its address) is not
ordered before or after the call; only its *read* is. And the rule
comes from C17, not from `Red.compound`, which follows it.

The RHS is never pre-rounded to `x`'s type. Example: with `float x =
0x1p24f`, `x += -16777217.0` is computed in `double`: `16777216 -
16777217 = -1`, stored as `-1.0f`. Rounding the RHS to binary32 first
would give `-16777216.0f` and store `+0.0f`.

`++`/`--` (`incDec pre inc lhs kind computeType`) are the same with the
constant `1` of `computeType` as the RHS; the value is the old or the
new one.

The conversions come from the AST's `toCompute`/`fromCompute` nodes,
never recomputed in `lower` (the frontend makes every conversion
explicit). Semantics and difftest cases:
- `float x = 0x1p24f; x += -16777217.0;` gives `-1.0f`;
- `int i = 1; i *= 1.75;` gives `1`;
- `int i = 3; i /= 2.0;` gives `1`;
- `unsigned char c = 200; c += 0.5;` gives `200`;
- `int i = 1; i *= 1e10;` is undefined;
- `int i = 1; i += sNaN;` is undefined (some permitted sum is a NaN);
- `x += f()` with `f` writing `x` gives `6.0f`.

**`linearise`.** No new construct. A condition's `ite` becomes a
`.branch` on its expression: `ftruth` for a floating truth value (`if
(d)`), and the temporary an `fcmp` set for a floating comparison (`d <
1.0`), which may keep the `lnot` lowering put on it (`!(d < 1.0)`). For
a comparison the negation rule of section 4 applies: eliminating that
`lnot` swaps the targets, never flips the predicate.

**`Mx`** (deterministic, x86-64):
- vregs stay 64-bit values. **An `f32` vreg holds its bits
  zero-extended**. (32-bit integer temporaries need not: since OPT.md
  B1 a 32-bit integer's value is its register's low 32 bits, and its
  upper half may be a 64-bit copy's.) Not every
  binary32 producer clears bits 32–63 of its destination: the legacy
  `addss`…`sqrtss`, `cvtsd2ss`, `cvtsi2ss` and the unsigned-conversion
  sequences keep the destination's other bits, so a scratch register
  that last held a `double` would leak them into a 64-bit `movq` store.
  So the rule does not depend on what the scratch held: **every binary32
  result is extracted with `movd %xmm15, %eax` (32-bit `movOut`, which
  zero-extends into `%rax`) and stored with a 64-bit `mov` of `%rax`.**
  This covers every producer (arithmetic, conversions, the unsigned
  sequences, ABI results and parameters) with one lemma. Binary64
  values are stored with `movsd %xmm, m64`, which writes exactly the low
  64 bits every binary64 producer writes;
- new instructions: `fbin f op dst a b`, `fsqrt f dst a`, `cvtff`,
  `cvtif (w ∈ {32, 64})`, `cvtfi (w ∈ {32, 64})`, `u64tof`, `ftou64`,
  and `fsetcc f c dst a b` with `c ∈ {oeq, une, ogt, oge}`. There is
  also `Term.fbr`, keeping flags fused (D4), a later optional rule (see
  "As built" below);
- `<` and `<=` are `ogt`/`oge` with the operands swapped;
- `fneg` and `fabs` are integer operations on the bits (`xor` or `btc`,
  `and` or `btr`, with the sign mask), so no `%xmm`, constant pool or
  packed memory operand is involved;
- float constants are integer immediates, `Opnd.imm` with the bit
  pattern. x86-64 has no `movabs` to memory, so a binary64 pattern that
  is not a sign-extended imm32 takes the existing full-width path
  (`Opnd.imm`, `Mx.lean`: `movabs` into a scratch GPR, then a store).
  Binary32 patterns are zero-extended imm32 stores to the low half with
  the high half zeroed, or the same GPR path. There is no `.rodata`
  pool, so the fragments stay label-closed.

**As built: selection (#692, S1).** `Mx` has `fbin`, `fneg`, `fcvt`,
`itof`, `ftoi`, `fsetcc` and `ftest` on 64-bit virtual registers
(`Mx.lean`). Their semantics (`Mx/Sem.lean`) are the IR's flat bit
functions, so the C view's: the layout profile's `FL.prof.flt.arith`
and `FL.prof.flt.conv` (AARCH64.md's R7-i; `farithBits` and
`fconvBits`, the x86-64 instance emission uses), `C.fltNeg`,
`C.fltCmp`, `C.fltTruth`, `intToFltS` and `fltToIntS`. `fsetcc` takes
the IR's `Cmp` directly; reducing it to `oeq`/`une`/`ogt`/`oge` with
swapped operands is emission's (S2). A floating constant is an
immediate of its bits (`fconstCode`), and `fneg` is its own instruction
until emission lowers it to the sign-bit operation above. A conversion
to `_Bool` is the truth value (`ftruth`, C17 6.3.1.2p1), not `ftoi`. `ftoi` whose
value truncated toward zero is out of the integer type's range, or of a
NaN or an infinity, is undefined in `Mx` (`.wrong`) exactly where it is
in C (C17 6.3.1.4p1, for the non-finite values too: they have no
integral part that can be represented) and the flat
semantics has no value, so the tile's soundness never needs it to run
(`ftoi_sound`). The rules are proved at the tile level (`RuleSound`,
through `exprTile` and `selInstr_flat`), and since S3a `Select.correct`
carries them through the simulation: `ShapeExtra` no longer rules out
floating code. Each floating operation's table signature has a baseline
rule (`Rules/Baseline.lean`). Since S2b2a there are no refused
signatures: S2b2a adds fixed signatures for a call's floating result
and a floating return (a call's argument types are not part of its
signature, which is keyed by its callee kind and result type; its
lowering, `selArgs`, records each argument's class). A selected call records its arguments' and
result's classes (`Mx.Arg.flt`, the call's result class); a selected
return records a width and a register, and takes its class from the
function's signature when it steps (`Mx.Func.rflt`). `Term.fbr` is a later optional rule: `Cfg` has no floating
branch (a branch tests an integer value, which a floating comparison or
truth test, possibly negated or otherwise combined, produces), so the
baseline needs none.

There is one register bank. A floating vreg is an ordinary 64-bit vreg,
binary32 zero-extended, so register allocation and the frame are
unchanged: floating values spill to the same 8-byte slots, which need no
16-byte alignment (homes are read and written by general-register `mov`,
and every SSE instruction emitted has register operands only, so no SSE
memory operand arises). `%xmm13`–`%xmm15` are emission scratch, live
only within one instruction's sequence, never across instructions or
calls. Until S3a the pipeline's `funcFltFree` kept the floating
instructions out of the selected code; S3a drops it.

**As built: emission (#692, S2a).** Each floating instruction has a
sequence (`SCtx.instr`, `Backend/X64/Seq.lean`, *Floating point*). Its
first operand is loaded into `%rax` and its second, if any, into `%rcx`;
a core computes the result in `%rax`, zero-extended for binary32, and it
is stored to the destination's home. The SSE cores use `%xmm13`–`%xmm15`
as scratch: an operand moves in by `movq` (or is converted from a general
register by `cvtsi2s*`), and a result moves back by `movd`, which
zero-extends a binary32 result, or `movq` (or is converted into a general
register by `cvtts*2si`); a comparison's result comes from the flags
(`setcc`), and `-x` and a same-format conversion use general registers
only. Where they differ from the table of section 5, the sequences are:
- an integer narrower than 64 bits is extended to 64 bits (`movsx` or
  `cdqe`, Kraken's `cbw` at 64 bits; or `movzx` or a 32-bit `mov`) and
  converted with the 64-bit `cvtsi2s{s,d}q`; that is one rounding of
  the exact value, and an unsigned one is below `2^63` once extended;
- `uint64` → F is `Builtin.u64ToFloat` with `cmov` in place of its
  branch (`u64ToFltCore`): the conversion of `(n >> 1) | (n & 1)`,
  doubled, selected when the top bit is set;
- `Mx.ftoi` to any integer type but `uint64` is the 64-bit
  `cvtts{s,d}2si`, whose low bits are the result wherever the conversion
  is defined (the defined range lies within `int64`); to `uint64` it is
  a port of `Builtin.floatToU64`, keeping its `cmovnc` (`fltToU64Core`:
  the constant built in a general register and an XMM-to-XMM `movq` in
  place of `movaps`). Both candidates are converted, and the discarded
  one may raise the masked invalid flag, which the MXCSR contract allows
  (docs/TRUST.md). A conversion to
  `_Bool` is not `ftoi` but the truth test (`ftest`, C17 6.3.1.2p1);
- `-x` flips the sign bit with a general-register `xor`, and a
  same-format conversion is the identity on the bits (a 32-bit `mov`
  clears the high half of a binary32);
- a comparison is one `ucomis{s,d}` (operands swapped for `<` and `<=`)
  and `seta`/`setae`, or for `==` and `!=` also the parity flag
  (`sete` and `setnp`, `setne` or `setp`); the truth value is `!=`
  against `+0.0` loaded by `movq` from a zeroed general register.

The stepping proofs are local (`Proof/Emit/SeqFlt.lean`: `seq_sse`
steps one `AvxOperation.interp`; `instr_fbin` … `instr_ftest`), against
the C view: `F32`/`F64`'s operations, `cmpPred`, and the facts
`X86Float.Consumer.u64ToF32_eq`, `X86Float.Consumer.u64ToF64_eq`,
`X86Float.Consumer.toU64Seq_of_toInt?` and
`X86Float.SSE.cvtt_of_toInt?_some`. `simAt_flt`
(`Proof/Emit/SimFlt.lean`) puts them in the instruction simulation, so
`unitChecks` no longer refuses a floating instruction. Floating
parameters, arguments and results (the ABI) are S2b's.

**As built: the ABI at emission (#692, S2b2b).** Each argument and
parameter is classified by its class flag (`Mx.Arg.flt`,
`Mx.Func.pflt`), and the banks are counted apart (`Frame.argSrcs`,
`intArgs`, `sseArgs`): an INTEGER one with `g` INTEGER ones before it
(zero-based) is in register `g` of `rdi` … `r9` when `g < 6`, and
otherwise in stack eightbyte `k = g - 6`, at `8 * k` above the argument
area's start; an SSE one with `s` SSE ones before it is in `%xmm{s}`,
never on the stack. The sequences:
- prologue: each parameter with a register (`paramSrcs`) moves from it
  into `rax` (`movq %xmm{s}, %rax` for an SSE one, `Frame.srcMove`), is
  zero-extended from its width and stored to its home (`paramMove`);
  then each INTEGER parameter past the sixth (`Frame.stackParams`,
  indexed by INTEGER position) is loaded at its own width from its
  eightbyte `k` at entry `rsp + 8 + 8 k` into its home (`stackParamMove`);
- call: the stack arguments and the INTEGER register arguments as
  before (both over `intArgs`), then (for an indirect call, after the
  target into `r10`) each SSE argument loaded into `rax` and moved by
  `movq` into its `%xmm` register (`sseMoves`), then `%al` set to the
  number of SSE arguments (`alSet`: `xor eax, eax` for none, else
  `mov rax, n % 256`), then `call`; an SSE result is moved from `%xmm0` to
  `rax` (`callRet`) before the usual zero-extension and store;
- return: the value is loaded into `rax` and, for a function of SSE
  result class (`Mx.Func.rflt`), also moved into `%xmm0` (`retLd`), so
  `rax` and `%xmm0` both hold it.
No vector register is callee-saved and the emission scratch
`%xmm13`–`%xmm15` is never an argument register, so the SSE moves sit
between the INTEGER moves and the call with nothing in between that
writes `%xmm0`–`%xmm7` (the argument moves keep the vector registers
already filled, and `alSet` keeps them all, `ZKeep`, the new
`RegEffect.zmms`; the return sequence above writes `%xmm0`). Emission's
checks are per class: a defined function or declaration has at most 22
INTEGER parameters (six in registers, up to 16 on the stack) and eight
SSE ones, all in registers (`regsFit`), a call at most 22 INTEGER and
eight SSE arguments, and an SSE argument or result is of 32 or 64 bits
(`sseWidthOk`, `callArgsOk`): the scalar SSE values of the ABI relation
(`Abi.abiTy`) have no other width, so such a call has no ABI placement,
and selection never makes one; a direct call of a function the unit
declares but does not define has the declaration's widths and classes
(`callDeclared`; a direct call of a function the unit defines is checked
against the definition by `Mx.argsFit`, and goes wrong, `callBad`, when
it does not fit). The intake bounds the same counts (`Bounds.tooMany`,
`Slice.checkVaArgs`, `Typed.callArity`, over `Slice.sseTy`), so a
floating signature it admits passes emission's checks. Since #692's
S3b the pipeline lowers with the flag on, so compiled programs have
floating signatures, and `unitChecks_of_lower` proves that the shipped
`lower`'s output passes these checks.

**Instruction-selection subset (F15).** Only these, all baseline SSE2
with legacy encodings, all modelled by Kraken at `00992c82d`, and all
encodable by `lean-verified-asm`:

| Use | Instructions |
|---|---|
| moves | `movss`/`movsd` (xmm ↔ m32/m64, xmm ↔ xmm), `movd`/`movq` GPR ↔ xmm (`movIn`/`movOut` with a register operand only), `movaps` xmm → xmm (register form only, for the unsigned 64-bit sequence) |
| arithmetic | `addss/sd`, `subss/sd`, `mulss/sd`, `divss/sd`, `sqrtsd` (`__builtin_sqrt`), and `sqrtss` if the frontend adds `sqrtf` |
| comparison | `ucomiss`/`ucomisd`, with `sete`/`setne`/`seta`/`setae`/`setp`/`setnp`, `and`/`or` on bytes, and `ja`/`jae`/`je`/`jne`/`jp`/`jnp`. (`comis*` differs only in the invalid flag, which is unobservable.) |
| conversions | `cvtsi2ss/sd` (32- and 64-bit sources), `cvttss2si`/`cvttsd2si` (32- and 64-bit destinations), `cvtss2sd`, `cvtsd2ss` |
| zero for `!= 0` | `xorps %xmmN, %xmmN` (register form: no alignment check) |
| sign bit | `btc`/`btr` (64-bit), `xor`/`and` with an immediate (32-bit) |
| unsigned 64-bit conversions | the sequences of `lean-verified-asm`'s `Builtin.u64ToFloat`/`floatToU64` (`test`, `shr`, `or`, `cvtsi2s*q`, `adds*`, `cmov`, …) |

The subset excludes:
- x87;
- AVX/VEX, FMA3 and `vzeroupper`;
- `min`/`max` (no `fmin`/`fmax` builtin reaches the AST);
- `cmpss`/`cmpsd` and blends, which Kraken lacks anyway (its gap B4);
- `andps`/`xorps` with a memory operand (16-byte alignment `#GP`);
- `roundsd` (SSE4.1);
- `ldmxcsr`/`stmxcsr`.

`%xmm13`, `%xmm14` and `%xmm15` are the emission scratch registers:
they are caller-saved and never ABI argument registers. Three are needed
because `lean-verified-asm`'s `Builtin.floatToU64_spec` takes three
distinct `%xmm` registers (the input, the `2^63` constant and the
subtraction temporary), and with `spillAll` the input must be loaded
into one of them; the sequence's register-to-register `movaps` is
admitted to the subset for it. (A ported sequence, Q2, may use the same
three.) With `spillAll`, `x := a + b` is `movsd a(%rsp), %xmm15; addsd
b(%rsp), %xmm15; movsd %xmm15, x(%rsp)`. The `ss` form is `movss a(%rsp), %xmm15; addss b(%rsp),
%xmm15; movd %xmm15, %eax; mov %rax, x(%rsp)` (the normalisation above).

**The unsigned 64-bit conversions.** `lean-verified-asm` proves its
`Builtin` blocks as `Verified` fragments, each with a Kraken
`FragmentSpec`, and its `docs/ASM.md` gives their contracts. If the
core's emission proof can consume a `FragmentSpec` (the asm library's
frames already compose them), reuse the blocks. Otherwise port the
sequences into `Backend/X64/Seq.lean` and prove them with the core's own
stepping lemmas against the same C view functions.
`lean-hardware-float`'s `X86Float.Consumer.*` proves the arithmetic of
these sequences (`uint64 → f64/f32`, `f64/f32 → uint64` on the domain of
`toUInt64?`), so a port needs only the stepping. Recommendation: port.
It keeps one proof style in `Proof/Emit`, and the sequences are 6 to 10
instructions.

## 10. The target side and the trusted base

New trusted content, each item in a TRUSTED commit with its reason:
- `Target/X64/Machine.lean` (`AvxOperation.addrs`) and `Target/X64/Link.lean`
  (`AvxOperation.symMods`): every new Kraken constructor, with its
  memory operands and modifiers, in the repin commit (section 1);
- `Target/X64/Open.lean`: `AbiSlot`, the SSE argument and result registers,
  and the per-bank `AbiSig.fitsRegs` in `extOf`, `extCall`, `callIn`
  and `Boundary` (section 8; since decision 50's PR C2c, `Abi.AbiMatch`'s
  SSE cases instead);
- `C/Value.lean`, `C/Mem.lean`, `C/Expr.lean`, `C/Step.lean`: `Val.f32`/
  `f64`, `Chunk.flt`, the float rules of section 4, the conversions of
  section 5 and the undefined case of F8, each citing its clause;
- `docs/TRUST.md`, which gains:
  - the premise on concrete executions that the MXCSR control bits and
    the x87 control word are at their defaults at every transfer into
    compiled code (psABI §3.4.1 at entry, §3.2.1 across calls; section
    3);
  - the premise that no foreign component's observable behaviour
    depends on the status flags compiled code leaves (section 3);
  - Kraken's scalar SSE semantics, which are `lean-hardware-float`'s
    default-environment functions, as part of trusting Kraken;
  - `lean-hardware-float` itself, whose C view and x86 functions both
    semantics use (PLAN.md: "shared by both semantics");
  - the frontend's float-literal conversion and static folding, both
    parts of trusted elaboration;
- `docs/C-SEMANTICS.md`:
  - a *Floating point* section (sections 2 to 5 of this note, with the
    citations);
  - the IEEE 754 rules adopted as dialect rules, with the statement
    that the dialect does not claim Annex F (section 3);
  - *Restrictions*: F8; the `__int128` rejections (conversions with
    floats, and in signatures); unprototyped calls, but for direct calls
    of a definition of the unit whose merged type has no
    prototype (a K&R `float` parameter refused); and, with section
    3's `<fenv.h>` proposal (not implemented), its `[floats.fenv]`
    rejection, its UB rule, and its restrictions;
  - a note that default control modes at every entry into compiled
    code are a premise (`docs/TRUST.md`), not a contract, and that the
    unit's own flag tests and mode settings, undefined by 7.6.1p2 with
    `FENV_ACCESS` off, are ordinary external calls in the model when
    they are direct calls of a linked function.

Kraken's `Effects` has no floating-point fault, since exceptions are
masked: `cvttsd2si` of a NaN gives the integer indefinite value, and
a finite nonzero value divided by zero gives an infinity of the
appropriate sign (divide-by-zero, masked), while `0.0/0.0`, `∞ - ∞`,
`0 × ∞` and `sqrt` of a negative number are invalid operations, which
give the default quiet NaN (invalid, masked). The only new way to fault is an
alignment `#GP` from a packed SSE memory operand, which the subset
excludes.

## 11. Proof obligations and the lemma inventory

| Obligation | Pass or proof | What it rests on |
|---|---|---|
| F→integer is UB exactly where `toInt*?`/`toUInt*?` is `none` or out of range | C semantics tests (SemTests), not a proof | the C view's partial conversions |
| `lower` refines C for float expressions | `Proof/Lower` | the relational `fbin` steps choose the same `r` as the source; conversions match the C semantics clause for clause |
| linearisation, block→flat bridge | unchanged in shape; new chunk cases | integer-byte lemmas reused (F11) |
| `select`: each Mx float rule computes the flat result under the same layout (`farith_sound`, `fconv_sound`), and the bridge (`Bridge.instr_sim`, from `IR.FltOps.OK`; at x86-64 `FltOps.x86_64_ok`) shows the Cfg step permits it | `Proof/Select`, `Bridge` | `Double/Single.x86_permitted`, `BinOp.eval_permitted`, `convertEval_permitted` (between formats; a same-format cast is the identity), `UnOp.eval_permitted` (`lean-hardware-float`'s `X86Float/C/Permitted.lean` at the current pin) |
| comparison flags | `Proof/Select` or `Proof/Emit` | `X86Float/Theory/Compare.lean`: `ucomi_zf`, `ucomi_pf`, `ucomi_cf`, `X86Float.SSE.rflags_zf`, `rflags_pf`, `rflags_cf`, `lt_iff`, `le_iff`, and `IEEEFloat/Theory/Compare.lean`: `cmp_swap`; plus a short bridge from the API's `F64.cmpRflags a b = UInt64.ofNat (X86Float.SSE.rflags (cmp a b))` (a `UInt64` since lean-hardware-float's value-type API) to the `Bits` statements, through `.toBitVec` (`VerifiedCC.Proof.Emit.nc_ofRflags`, in `Proof/Emit/SeqFlt.lean`, is one such step) |
| truncating conversions agree where defined | `Proof/Emit` | `Theory/ToIntBasic.lean`: `C.Double.cvtt32_of_toInt32?`, `cvtt64_of_toInt64?`, and the `Single` ones (exist) |
| unsigned conversions | `Proof/Emit` (port) | `X86Float.Consumer.*` (exist); `lean-verified-asm` `Builtin/Convert.lean` (exists) |
| stepping each selected instruction | `Proof/Emit` | `lean-verified-asm`'s `X86Asm/Sse/Step.lean` (R1, settled). When this was written, missing: Kraken has the semantics (`MachineData.sseScalar`, `movScalar`, `AvxRegOrMem.interpScalar`) and `sseScalar_mono` only. There are no `RegZmms` get/set lemmas and no stepping lemmas. `lean-verified-asm` has register-form lemmas (`X86Asm/Builtin/SseStep.lean`: `ucomiss`, `ucomisd`, `scalar`, `movScalar`, `cvtsi2ssq`/`sdq`, `cvttss2siq`/`sdq`, `orps`; `Feasibility/Float.lean`: `take_get_xmm`, `setLegacyLow`), but none for memory sources, the 32-bit conversion forms or `movd`/`movq` (request R1) |
| f32 vregs stay zero-extended | `Proof/Emit` | one lemma: every binary32 value reaches its home zero-extended. From an SSE register: by `movd` (the 32-bit `movOut`, which zero-extends) after an SSE operation, or by `movq` followed by `mov eax, eax` (a parameter or call result); on the GPR paths, by the 32-bit operation itself (`fneg`'s `xor` at 32 bits, `fnegCore`) or by `zext` (a same-format conversion); then a 64-bit GPR store, whatever the scratch register held. Existing guards: `Proof/Emit/Tests.lean`'s `mixUnit` checks the printed `movq %xmm0, %rax; movl %eax, %eax` and store of one kept `float` call result, and `CallInTests`' `mixed_sse_payloads` checks the decoding of an entry snapshot (no prologue run, no spill read). The stored-value spill test (section 12) is pending |
| intake, interface, boundary and emission share one argument classification (landed in S2b2b: intake and emission count per bank, 22 INTEGER parameters and arguments, the seventh and later on the stack, and 8 SSE ones in registers; since decision 50's PR C2c the interface and the boundary have none) | `Proof/Iface`, `Proof/Emit/TotalUnit.lean` | the compiler's caps (6 INTEGER in registers plus 16 on the stack, 8 SSE, all in registers) are two checks on two inputs: `Bounds.tooMany` on the C `QualType`s (`Slice.intCount`, `Slice.sseCount`), and emission's `regsFit` on an Mx signature's class flags (`pflt`) and `callArgsOk` on a call's `Mx.Arg.flt`. `Abi.AbiMatch` is no cap: it applies the classifier to the ABI values, whose placement domain is wider (it describes a ninth SSE argument on the stack, `Abi.ArgsAt`, which emission never makes); within the caps, emission's placement agrees with it (`AbiClassify`). When this was written a shared `AbiSig.fitsSig` was planned; decision 50's PR C2c removed the target's signatures. That lowering's output passes emission's checks is proved for the shipped `lower`, at the floats flag since #692's S3b (`unitChecks_of_lower`, from the facts of `sigOf?` at `true`) |
| the lifting reads what the classifier assigns | `classify_scalar_agrees` (landed; gone since decision 50's PR C2c, whose `AbiMatch` uses the classifier itself) | `X86Asm.Call.Properties` |
| no MXCSR or x87 control write | by construction | the subset (section 9). Kraken has no such instruction |
| the main theorems | statements change, as of S2b2b, through the per-class counts of `Bounds.tooMany`, `Slice.checkVaArgs` and `Typed.callArity` (`Slice.intCount`, `Slice.sseCount`), not `AbiVal`/`AbiSlot` | statement-deps goldens updated in the TRUSTED commit |
| totality | `lower` rejects only by the intake predicates, all of them named and decidable: today `Intake ∧ Bounds ∧ Names` on the unit, with `Opts.TagOk` on the compile options for emission (the shipped checks, F16's included: per-bank arity, landed in S2b2b; single-eightbyte signatures, prototypes but for direct calls of a unit's definition without one, no `__int128` conversions; the pragma check `slice.fenv`), and, once implemented, the proposed `[floats.fenv]` function-reference check; `select` and `emit` total on every unit that passes them (proved for the shipped `lower`, at the floats flag since #692's S3b) | the subset is encodable (`lean-verified-asm` M3: every SSE operation over every `%xmm` and memory form) |

## 12. Test plan

**Differential testing** (`tests/difftest`; PLAN.md, *Testing* 1). This
needs the driver to compile floats (it does since #692's S3b, whose
pins check the intake at `true`; emission accepts floating signatures
since S2b2b), `gen_slice.py`
features `+float` and `+double`, and a bump of `GENERATOR_VERSION`.
- **Program shapes:** float and double locals, globals with
  initialisers, parameters, results and structure members (the intake
  refused standalone floating arrays and element access through a
  floating pointer until #869, section 17, and refuses `__builtin_fabs`
  and `__builtin_sqrt`, section 9, so the first generator leaves them out, and with them
  `fabs`, a `memcpy` from a floating object's address and a static
  initialiser with a free result, `slice.init`; the observations below
  that use them are for a later generator). Mixed int/float
  expressions exercise the usual arithmetic conversions the intake
  admits, `?:` with
  float operands, float conditions in `if`/`while`/`&&`/`||`/`!`,
  compound assignment and `++`/`--` on floats, and the casts of section
  5 the intake admits (not `__int128`'s).
- **Extreme values:** generated from a table, as hexadecimal literals
  and as bits through a union:
  - `±0`;
  - `0x1p-1074` and `0x1p-149f` (smallest subnormals);
  - the largest subnormals;
  - `DBL_MIN`/`FLT_MIN`;
  - `DBL_MAX`/`FLT_MAX`;
  - `±∞` (`1e308 * 10`, `__builtin_inf()`);
  - NaNs: `0.0/0.0`, `__builtin_nan("")`, quiet NaNs with payloads and
    both signs, and signalling NaNs (bits through a union);
  - `2^24 ± 1`, `2^53 ± 1`, `2^31`, `2^32`, `2^63`, `2^64` and their
    neighbours;
  - ties for both roundings (`0x1.000001p0` into `float`, and
    `0x1.00000000000008p0`);
  - double-rounding traps for `(float)(double)`.
- **Guarded conversions:** every float→integer conversion is guarded by
  a range test of the same value in its own format, `(d > -2147483649.0
  && d < 2147483648.0) ? (int)d : 0` for a `double` `d`,
  so that generated programs stay defined. The guard's own comparisons
  exercise the unordered cases.
- **Observation:** a `rt.c` helper `dt_obs_f64(id, k, double)` and its
  `f32` twin print the exact bits, plus `dt_obs_bits(id, k, unsigned
  long)` after a `memcpy`. `id` names the static *producer* and `k` its
  *dynamic execution*: a producer in a loop, or in a function called
  more than once, executes many times with different inputs, and each
  execution is its own choice. The generator gives every float variable
  a shadow `unsigned` instance number. The producer sets it from a
  per-run counter it increments, and every exact operation (copy,
  store and reload, `memcpy`, same-type cast, argument passing, `-x`,
  `fabs`, `signbit` through a union) copies it with the value, together
  with the composed sign transform `t` applied since the producer, one
  of identity, flip, clear and set (closed under composition: `-x`
  composes flip, `fabs` makes it clear, so `fabs(-x)` is clear and
  `-fabs(x)` is set). So all
  observations derived from one execution share `(id, k)`, and no
  others do. The producer itself always emits one untransformed
  observation of its result, the *anchor*, before any derived one, so
  that `v` below is the producer's raw bits, never `-x`, `fabs(x)` or a
  sign. A sign is observed as `signbit(x) != 0`, a 0 or 1: C17 7.12.3.6
  only promises a nonzero value for a negative sign, and GCC 11.5
  returns `-2147483648` for a run-time `-0.0f` where the frontend's
  union-based macro returns `1`. The harness then checks:
  - **within one run, one choice per execution.** All observations with
    one `(id, k)` must be consistent with the anchor's bit pattern `v`: an observation with
    transform `t` must equal `t(v)` bit for bit, and a `signbit`
    observation must be the sign of `t(v)`. This enforces payload stability (two different
    quiet NaNs, one before and one after a copy, fail here although
    each is permitted on its own) without anchoring later executions to
    the first;
  - **across runs, a relational check or an inconclusive verdict.**
    Exact equality is required only for observations that are unique
    across all permitted choices (PLAN.md, *Testing* 1). The
    references, gcc and the frontend interpreter, are each **one
    witness**: both compute the deterministic x86 results, so neither
    can establish that an observation is unique over `Permitted`. After
    `r = sNaN + 1.0`, both give one answer for `r == 0.0`, although
    either is allowed. The harness therefore classifies each
    observation itself, from what the generator emits with it:
    - *determined*: no *free* producer execution reaches it through
      data or control flow, and the generator fixes the evaluation order
      of what it depends on. A producer execution is free when its
      result relation has more than one result: arithmetic, `__builtin_sqrt` or a
      conversion between formats with a NaN result or a signalling-NaN
      operand. Freedom also reaches whatever a free value flows into. A typed static initialiser that
      evaluates such an operation (`static double x = 0.0/0.0;`) is a
      producer too. Freedom is decided **without the tested result**:
      from operands the generator emitted as constants, or else from
      the operands' values in a reference run, which are unique because
      a free operand already makes the observation not determined; whether the
      result is a NaN is then a function of those operands. The tested
      compiler's anchor is used only for the membership and consistency
      checks, so a finite `a + b` miscompiled to a quiet NaN is
      determined and fails the exact comparison. Then the observation
      is unique, and exact equality with every reference is required;
    - *directly free, decidable*: the observation is the bits, or an
      exact function of the bits, of a free execution whose operands are
      fixed and quiet. The harness checks the full permitted set itself: `v`
      must be a quiet NaN (any sign, any payload), plus the within-run
      consistency above. The references' sign and payload are never
      compared;
    - *otherwise*: freedom reaches the observation through further
      operations (`r == r`, `r + 1.0 > 0`, a branch on `r`). Reachability does not mean
      variability (`r == r` is false for every quiet NaN `r`), but the
      harness has no relational oracle for an arbitrary computation, so
      it reports the observation as **inconclusive**: shown and
      counted, never counted as a pass (PLAN.md, *Testing* 1).
      Programs are generated so that this class stays small: signalling
      NaNs reach arithmetic only in a dedicated feature, and free
      values are mostly observed directly.

    (The NaN of `0.0/0.0` is not unique: GCC folds static data to `+NaN`
    but computes `-NaN` at run time; section 13.) When the interpreter
    is connected, it adds a witness and its own all-orders exploration,
    which settles evaluation-order nondeterminism, not NaN choices.
- **References:**
  - `gcc -O0` and `-O2`, with `-std=c11 -ffp-contract=off
    -fexcess-precision=standard -fno-fast-math -fno-math-errno` (SSE2 is
    the x86-64 default), and the dialect's Annex F macro policy
    (section 3): `-U__GCC_IEC_559 -D__GCC_IEC_559=0
    -U__GCC_IEC_559_COMPLEX -D__GCC_IEC_559_COMPLEX=0`, the same flags
    the driver's own preprocessing uses. Without them, a program or
    header that branches on `__STDC_IEC_559__` would take different
    paths under gcc and `lean-cc`, a false disagreement before any
    floating-point operation runs.
    `-fno-math-errno` matters: without it, GCC 11.5 compiles
    `__builtin_sqrt(x)` of an unconstrained run-time argument to a call
    of libm's `sqrt` at `-O0`, and at `-O2` to `sqrtsd` with a
    conditional call of `sqrt` (to set `errno`), so a test without `-lm`
    can fail to link; with it, to `sqrtsd` alone. The dialect's
    `__builtin_sqrt` (the frontend's `Builtin.sqrt`, `Red.fltBuiltin`)
    leaves `errno` alone and, for every operand without a domain error,
    gives what the C view permits: the correctly rounded result of a
    number, as `sqrtsd` does, and section 4's choices for a NaN. A domain error (`sqrtDomainError`: a value
    less than zero, `-∞` included, 7.12.7.5p2; the library function then sets
    `errno` if `math_errhandling & MATH_ERRNO`, 7.12.1p2) is outside the
    semantics
    (`docs/C-SEMANTICS.md`, *Floating builtins*). So the reference may
    be built with `-fno-math-errno`, which agrees on every other
    operand, and a program that takes `__builtin_sqrt` of an operand
    with `sqrtDomainError` is outside the comparison domain: its NaN is not a
    required result. Calls of the C library's `sqrt` are tested
    separately, as external calls under their contract;
  - the frontend interpreter.
- **Corpora:**
  - c-testsuite's floating-point programs;
  - `lean-c-frontend`'s float programs (`tests/emitc/progs`);
  - Csmith with its floating-point option once the slice lands.

  These are not instrumented: they print or hash values on standard
  output, with no producer tags. A single gcc or interpreter run cannot
  show that their output is unique, so they need their own oracle. A run
  of the frontend interpreter shows that its floating results were forced
  when **no free producer executes
  in that run** (no producer with more than one permitted result, as
  defined above), **nor
  in its static initialisers**: the startup bytes of `static double x =
  0.0/0.0;` are the frontend's choice, and GCC folds it independently
  (section 13), so a run-time flag alone would not make them unique. Then,
  for the interpreter's evaluation order, every floating choice along
  the run was forced, and a complete exploration exhausts the
  interpreter's choice tree. The pinned interpreter reports this (`floating: forced` or
  `floating: free`; R8), conservatively (an exact `-x` of a signalling
  NaN counts as free), as one status for the whole exploration; it is
  enough only for a complete exploration with supported results, and
  its `printf` still chooses how a NaN prints (C17 7.21.6.1p8). Until the harness reads the report, and for
  every exploration reported free, a corpus program that performs floating-point
  operations is reported as **inconclusive**, not compared exactly. Programs with no
  floating-point operation (decided on the frontend's AST) are compared
  as before.

**ABI interop** (`tests/abi`; PLAN.md, *Testing* 2; it too needs the
driver to compile floats). `gen_abi.py`
gains `float`/`double` parameters and results, and float callbacks.
- **Signatures:** INTEGER and SSE arguments are interleaved in random
  order. A foreign callee's fixed parameters are at most 6 INTEGER and
  8 SSE (the checked link counts fixed parameters per bank); a call's
  actual arguments, its variadic ones included, are at most 22 INTEGER
  and 8 SSE (`callArgsOk` counts all of them), so a foreign variadic
  call such as `int g(double, ...)` with 22 trailing `int`s is in range
  and kept (the 23-argument case above); between the units' functions
  the parameters too are up to 22 + 8 (the intake and emission count
  per bank since S2b2b, INTEGER ones past the sixth on the stack). All-SSE signatures with exactly 8 SSE arguments are
  included. When SSE stack arguments arrive, 9 or more SSE arguments,
  and an exhausted SSE bank with INTEGER registers left.
- **`abi_clobber` and `probe.c`:**
  - put garbage in bits 32–127 (`float`) or 64–127 (`double`) of every
    SSE argument register, and in all of `%xmm8`–`%xmm15`, before each
    call. This catches a callee that reads the upper bits;
  - return `float` results with garbage above bit 31 of `%xmm0`. This
    catches a caller that consumes those bits. It cannot detect an
    internal spill that keeps them (`movq` where `movd` belongs) when
    every later use reads 32 bits, so the f32 vreg invariant is to be
    tested separately (pending, not yet written): an emission test compiles
    units with more live `float` values than free registers and checks
    that every binary32 spill stores a zero-extended value (section 9's
    `movd`, or `movq` then `mov eax, eax` for a value from its SSE
    argument or result register) by a 64-bit store; this is apart from
    the existing incoming-payload test (`CallInTests`' `mixed_sse_payloads`);
  - set the MXCSR status flags before calls, to show that nothing
    depends on them;
  - check with `stmxcsr` around each call that the compiled code
    preserves the MXCSR control bits.
- **Combinations:** all four combinations, as for integers.
- **Complex** (later): the same generator gains `_Complex`. The milestone
  9 cases are listed there.

**Cerberus probes** (`tests/cerberus`, black box; section 13). New
probes `p20`–`p27`. The documented overlap is only the classification
of float→integer conversions:
- out of range for `int`, `unsigned`, `signed char`, and for NaN and
  `∞`: *every execution reaches UB* (UB017);
- `(unsigned)-0.5`: defined, `0`.

Recorded expected disagreements, each with its reason:
- floating division by zero: Cerberus reports UB045a (C17 6.5.5p5),
  while the dialect defines it by its own adopted IEEE 754 rule (F7),
  with no Annex F claim or macro behind it;
- binary32 rounding and representation: Cerberus evaluates `float` in
  binary64.

These probes are UB-classification probes, not value oracles.

**Semantics tests and mutations** (`C/SemTests*`,
`scripts/mutation_check.py`; PLAN.md, *Testing* 10):
- one positive and one negative test per conversion row of section 5,
  at the boundaries (`2147483647.0` is defined, `2147483648.0`
  undefined; `-0.9` to `unsigned` is defined);
- `!(NaN < 1.0)`; `NaN != NaN`; `-0.0 == 0.0`; `1/-0.0 < 0`;
- a NaN round trip through memory, `memcpy` and a call;
- `(float)1e300` is `+∞`, not UB;
- `-x` against `0 - x` at `+0`;
- the compound-assignment cases of section 9, including `x += f()`
  with `f` writing `x`, and the integer lvalue `i *= 1.75`;
- with section 3's `<fenv.h>` proposal (not implemented): a call of
  each function on the denylist is undefined where 7.6.1p2 makes it so,
  directly and through a pointer to a linked symbol; a reference to one
  is refused by the intake (`[floats.fenv]`), including the calls that
  are defined C (`fesetround(-1)`, an unread `fegetenv`);
  `feclearexcept` and `fegetround` are neither; and a unit that
  includes `<fenv.h>`, which declares denylisted names, and calls only
  `fegetround` passes the intake;
- a signalling-NaN operand: `sNaN + 1.0` may give any result, so a test
  enumerates that both `== 0.0` outcomes are reachable.

Mutation blocks (appended at the end of `mutation_check.py`), each
killed by a named test:
- the range bound of float→`int` off by one;
- `Red.compound` (or the lowering) reading the lvalue before the RHS;
- `RedUB.compoundFloat` dropped;
- compound assignment dispatched on the lvalue's type instead of
  `computeType`;
- with the `<fenv.h>` proposal, `feholdexcept` (or `fegetenv`) dropped
  from the denylist;
- `toBool` false for NaN;
- `Decode` canonicalising NaNs;
- `ucomis` conditions with the swapped operands not swapped;
- `fneg` as `0 - x`;
- `ToFloatPermitted` replaced by UB on overflow;
- `AbiSlot.sse` read from the integer registers.

**Lean unit tests.** `decide +kernel` checks of selected rules on
concrete bit patterns (`lean-hardware-float` notes that plain `decide`
gets stuck on finite rational arithmetic).

## 13. Research findings

1. **The pins are behind** (section 1). Every floating-point capability
   the slice needs exists on the companions' `main` branches. None is
   reachable from this repository's pins. `STATUS.md`'s *Waiting on*
   entry for Kraken's SSE is stale. The asm/Kraken repin needs trusted
   code changes (the new `AvxOperation` constructors in `X64.lean` and
   `Link.lean`), and the frontend repin needs one float-library revision
   shared with Kraken (section 1). (Since done.)
2. **Kraken's packed `addps`/`subps` still compute with Lean's native
   `Float32`** (`sseBinOp`, `Kraken/X64/Semantics.lean`), whose logical
   model has one NaN. The scalar forms use `lean-hardware-float`. The
   compiler never selects the packed forms, but the decoder can produce
   them from bytes, and their semantics rests on an opaque native type
   (request R2). (Since resolved: they use `X86Float.F32`.)
3. **Kraken has no MXCSR**, and `X64/SysV.lean` says "TODO: vector
   arguments and results, and the callee-saved control bits of MXCSR
   and the x87 control word". The compiler's own lifting covers vector
   arguments (section 8), and MXCSR becomes a trust assumption
   (section 3).
4. **The frontend ignores `#pragma STDC FENV_ACCESS ON`** (R5). (Since
   resolved: it flags some operations in its scope, and with the floats
   flag the intake refuses the file-scope pragma; section 3.)
5. **The frontend predefines `__STDC_IEC_559__` 1** (`Predefined.lean`)
   while PROFILE.md keeps ordinary C's undefined float→integer overflow
   (F8). Strictly, F.4 then says the result is unspecified with
   "invalid" raised, rather than undefined. The frontend interpreter
   reports UB (`float-to-int-overflow`, `Interp/Eval.lean`), and so does
   Cerberus (UB017). So all three agree on UB, but with the macro
   defined the dialect would advertise F.4. Hence the decision not to
   claim Annex F (section 3, profile change P1, request R5b; Q1). (Since
   resolved: the driver selects the frontend's profile without Annex F.)
8a. **`lean-hardware-float`'s `UnPermitted` and `ConvertPermitted` test
   for a signalling NaN before the exact cases** (`-x`, `fabs`,
   same-format casts), so they permit any result there (section 4; R6).
   (Since resolved: the current pin tests the exact cases first.)
6. **Static folding and run time give different NaNs for `0.0/0.0`, in
   GCC as in the frontend.** `static double sx = 0.0/0.0` is
   `7ff8000000000000`, while `z/z` at run time is `fff8000000000000`
   (GCC 11.5, `-O0`). Both are permitted. Tests must not expect one NaN
   bit pattern from arithmetic.
7. **Cerberus** (`cn-pin-164-g956cec5`, the pinned invocation of
   `docs/design/CERBERUS-WITNESS.md`), on small probes:
   - `(int)1e10`, `(int)2147483648.0`, `(unsigned)-1.0` and
     `(signed char)300.0` are `Undefined`, UB017. This agrees;
   - `(unsigned)-0.5` is `Defined`, `0`. This agrees;
   - `0.0/0.0` and `1.0/-0.0` are `Undefined`, UB045a. We define them
     (F7);
   - `float f = 16777217; f == 16777216.0f` gives `0`, where GCC gives
     `1`;
   - `(double)0.1f == 0.1` gives `1`, where GCC gives `0`;
   - the low byte of `(float)0.1` is `154`, the low byte of the binary64
     `0.1`, where GCC gives `205` (`0x3dcccccd`).

   So Cerberus evaluates and stores `float` as binary64. It cannot
   witness binary32 values or float division by zero.
   - `1e308 * 10 > 1e308` is `Defined`, `1`, as expected;
   - the bytes of `1.0` agree with GCC (`p[7] == 63`).
8. **The shared classifier needs no change for floats or complex
   numbers** (section 8). The core still has to prove that the lifting
   agrees with it.
9. **`lean-hardware-float` provides everything for `float` and
   `double`** except 128-bit integer conversions (R4; the C semantics
   now has them: to a floating type through `IEEEFloat.Spec.ofInt X86Float.x86Policy`). The C view,
   `Permitted` with its evaluation and congruence theorems, the
   comparison-flag theory, the truncation theorems and the consumer
   sequences are all at `6e4f0bc5`, the commit Kraken pins.

## 14. Cross-repository requests (not filed)

Each is written to be filed as an issue, with the label `cross-repo`.
The repository and title come first. No existing issue duplicates them:
the open and closed issues of the three repositories were checked on
2026-12-14.

**R1, to `kim-em/lean-verified-asm` (owner of the Kraken fork).**
(Settled: the pinned `lean-verified-asm` has the lemmas, `X86Asm/Sse/Step.lean`.)
Title: `[from lean-verified-c-compiler] Stepping lemmas for scalar SSE with memory operands, movd/movq, and the xmm register file`

> **From:** `lean-verified-c-compiler`. This does not block it: the core
> can prove these lemmas itself, so this is to avoid duplicating them.
> It helps the floats slice of its milestone 4.
>
> **What I need:** in Kraken, on the fork, or exported from `X86Asm` in
> a module the core can import without the builtins:
> - `RegZmms` read-after-write lemmas: `get_set512_self`,
>   `get_set512_ne` for distinct `RegMm`, and the `setAvxLegacyReg`
>   versions (low 128 bits replaced, the rest kept);
> - one stepping lemma per form, stated on `Executable.step` like
>   `X86Asm/Builtin/SseStep.lean`'s, with the source as a register **and
>   as memory** (`.mem a`, including `disp(%rsp)`), for:
>   - `add`/`sub`/`mul`/`div`/`sqrt` `ss`/`sd`;
>   - `ucomiss`/`ucomisd`;
>   - `cvtss2sd`/`cvtsd2ss`;
>   - `cvtsi2ss`/`cvtsi2sd` with 32- and 64-bit sources;
>   - `cvttss2si`/`cvttsd2si` with 32- and 64-bit destinations;
>   - `movss`/`movsd` loads and stores;
>   - `movIn`/`movOut` (`movd`/`movq` between GPRs and xmm) at 32 and
>     64 bits;
>   - `xorps` with both operands one register.
>
>   The memory forms should state the `require_read_access` span.
>   `SseStep` covers several of the register forms today. Generalising
>   it would be enough.
>
> **Why:** the core's emission proofs step every selected instruction.
> With `spillAll`, every float operation has a memory source.
>
> This is AI-generated (Claude Code).

**R2, to `kim-em/lean-verified-asm` (Kraken fork).** (Settled: the
pinned Kraken computes `addps`/`subps` with `X86Float.F32`.)
Title: `[from lean-verified-c-compiler] Kraken: addps/subps on lean-hardware-float rather than Lean's native Float32`

> **From:** `lean-verified-c-compiler`. Low priority: the core does not
> select packed operations, but its decoder-based linked-image check
> and its trust story cover every instruction Kraken can decode.
>
> **What:** `sseBinOp` (`Kraken/X64/Semantics.lean`) computes `addps`
> and `subps` with Lean's `Float32`, a native, opaque type whose logical
> model has a single NaN. The scalar forms use `X86Float.F32.add`/`sub`.
> Please define the packed lanes with `X86Float.F32.add`/`sub` too, so
> that the instruction semantics rests on one bit-exact model and no
> native float type. The NaN behaviour the comment describes (first NaN
> operand quieted, default NaN `0xffc00000`) is what `X86Float.F32`
> already gives.
>
> This is AI-generated (Claude Code).

**R3, to `kim-em/lean-verified-asm` (Kraken fork).** Optional.
Title: `[from lean-verified-c-compiler] Kraken SysV: state the MXCSR/x87 control-word assumption`

> **From:** `lean-verified-c-compiler`. It does not block it: the core
> records this as a premise on concrete executions in its `docs/TRUST.md`.
>
> **What:** `Kraken/X64/SysV.lean` has the TODO "the callee-saved
> control bits of MXCSR and the x87 control word". Kraken has no MXCSR,
> and its scalar SSE semantics are the default-environment functions of
> `lean-hardware-float`. Please document, next to `SysV.Call`/`Ret` and
> in `docs/KRAKEN.md`, that the scalar SSE semantics are exact only when
> the MXCSR control bits are `0x1F80`'s, and that `Call`/`Ret` assume
> foreign code keeps them (psABI §3.2.1). Today the core states this as
> a premise on concrete executions ("the control bits are the default at
> every transfer into compiled code"), because nothing in Kraken's state
> or in the trace lets a contract see a violation. If MXCSR is ever
> modelled, please add the control bits to `MachineData` (with
> `ldmxcsr`/`stmxcsr` if you add them), have the scalar SSE operations
> read the rounding control, and have `Ret` preserve the control bits.
> The core could then turn its premise into a hypothesis checked at the
> boundary (a foreign return with other control bits would then be a
> visible contract violation), and cite your statement instead of its
> own assumption.
>
> This is AI-generated (Claude Code).

**R4, to `kim-em/lean-hardware-float`.** (Settled: the C semantics
defines these conversions; the compiler's intake refuses them.)
Title: `[from lean-verified-c-compiler] C view: conversions between 128-bit integers and binary32/binary64`

> **From:** `lean-verified-c-compiler`. This blocks `__int128 ↔
> float/double` conversions in its floats slice (milestone 4). They are
> rejected until then. The rest of the slice is not blocked.
>
> **What I need**, in `X86Float.C.Double`/`Single` (and the `F32`/`F64`
> API, if natural):
> - `ofInt128 (n : BitVec 128) : T` and `ofUInt128 (n : BitVec 128) : T`,
>   correctly rounded to nearest even. For binary32 and `ofUInt128`,
>   the IEEE rounding threshold is what matters, not `FLT_MAX` itself:
>   under nearest-even, values below `2^128 - 2^103` (the midpoint
>   between `FLT_MAX = 2^128 - 2^104` and the next value of an unbounded
>   exponent) round to a finite result, and values from `2^128 - 2^103`
>   up round to `+∞`. For example, `2^128 - 2^104 + 1` (`FLT_MAX + 1`)
>   rounds to `FLT_MAX`. Please state the threshold as a theorem
>   (`ofUInt128_finite_iff` or similar), since the boundary tests are
>   built from it;
> - separately from the rounding, the ordinary-C domain: C11
>   6.3.1.4p2 makes the conversion undefined when the value is "outside
>   the range of values that can be represented". Please say whether the
>   C view reads that range as `[-FLT_MAX, FLT_MAX]` (so `FLT_MAX + 1`
>   would be undefined although it rounds to a finite value) or as the
>   values that round to a finite result (below `2^128 - 2^103`), and
>   provide the matching domain predicate (`ofUInt128Defined`), so that
>   the core's semantics and the frontend interpreter use one rule;
> - `toInt128? (a : T) : Option (BitVec 128)` and `toUInt128?`,
>   truncating, `none` where C11 6.3.1.4p1 makes the conversion
>   undefined, with the `cvtt`-style agreement theorems if there is an
>   instruction sequence to state them against;
> - optionally, `Consumer` sequences built from 64-bit SSE conversions
>   with their equality theorems, since x86-64 has no 128-bit conversion
>   instruction (GCC calls `__floattidf` and the like, which the core
>   must not call: PLAN.md forbids runtime helpers outside the trace
>   model).
>
> This is AI-generated (Claude Code).

**R5, to `kim-em/lean-c-frontend`.** (Settled: the frontend records
`FENV_ACCESS ON`, `fenvAccess`, and with the floats flag the intake
refuses the file-scope pragma, section 3; the frontend refuses
`FENV_ROUND` other than `FE_TONEAREST`/`FE_DYNAMIC`, and `FE_TONEAREST`
together with `FENV_ACCESS ON`.)
Title: `[from lean-verified-c-compiler] Reject (or record) #pragma STDC FENV_ACCESS ON`

> **From:** `lean-verified-c-compiler`. The floats slice of its
> milestone 4 can proceed with a trust assumption until this lands.
>
> **What:** `elabPragma` (`CFrontend/Elab/Types.lean`) accepted every
> `#pragma STDC …` silently. `FP_CONTRACT` and `CX_LIMITED_RANGE` are
> safe to ignore. `FENV_ACCESS ON` is not (C11 7.6.1): the program then
> relies on the status flags and the dynamic rounding mode, which the
> shared profile (`docs/PROFILE.md`: "`#pragma STDC FENV_ACCESS` not
> supported") and both semantics exclude. Please reject `#pragma STDC
> FENV_ACCESS ON` (and C23's `#pragma STDC FENV_ROUND` with anything
> other than `FE_TONEAREST`/`FE_DYNAMIC`) with an `unsupported.pragma`
> diagnostic, in every position the pragma is allowed. Alternatively,
> record it in the AST so that the core's intake can reject it. `OFF`
> and `DEFAULT` may stay accepted. Your interpreter's "rounds to
> nearest" statement in `docs/PREPROCESSING.md` would then hold of every
> accepted program.
>
> This is AI-generated (Claude Code).

Now (lean-c-frontend 92db4912, `LeanCFrontend/Elab/Types.lean`): a
misplaced `FENV_ACCESS` pragma is diagnosed, and a valid one is
recorded in the AST.

**R6, to `kim-em/lean-hardware-float`.** (Settled: the entries are
agreed, lean-hardware-float#47, and the current pin's predicates are
exact on `-x`, `fabs` and same-format casts.)
Title: `[from lean-verified-c-compiler] Confirm the floating-point entries of the shared target profile (docs/PROFILE.md v0)`

> **From:** `lean-verified-c-compiler`. It needs these agreed before
> the floats slice of its milestone 4 is reviewed.
>
> **What:** PLAN.md (*Shared decisions*) makes you the owner of three
> entries, proposed in our `docs/PROFILE.md` (version 0): the C
> dialect, MXCSR, and NaN results. Please confirm or correct each,
> wording included:
>
> 1. **C dialect:** `FLT_EVAL_METHOD == 0`; `float` binary32, `double`
>    binary64, in SSE at their own precision; no x87 for them;
>    `FP_CONTRACT` off; `FENV_ACCESS` not supported. **New (profile
>    change P1):** the dialect does not claim Annex F (C11 F.1):
>    `__STDC_IEC_559__`, `__STDC_IEC_559_COMPLEX__`,
>    `__STDC_IEC_60559_BFP__` and `__STDC_IEC_60559_COMPLEX__` are not
>    defined, and `__GCC_IEC_559` and `__GCC_IEC_559_COMPLEX` are 0.
>    Floating-point arithmetic follows the IEEE 754 operations of F.3
>    as dialect rules; an out-of-range float→integer conversion is
>    undefined (C11 6.3.1.4p1), not F.4's unspecified value. (The last
>    clause is our entry; the macro clause is yours, as part of the
>    dialect.)
> 2. **MXCSR (wording changed from v0):** the control bits are the
>    default (`0x1F80`'s) whenever compiled code has control; foreign
>    code may change them while it runs if it restores them before
>    control returns, as psABI §3.2.1 allows (v0 said "at every point of
>    every covered execution", which would wrongly exclude such foreign
>    code). The status flags are unobservable, both to the unit (C11
>    7.6.1p2) and, by premise, to the foreign code it interacts with:
>    no foreign component's observable behaviour depends on the flags
>    compiled code leaves.
> 3. **NaN results:** each producing operation (`+ - * /`, `sqrt`,
>    conversions between formats) may yield exactly the bit patterns
>    your C view's `Permitted` predicates allow, and loads, stores,
>    copies, `memcpy`, `signbit`, `-x`, `fabs`, `copysign`, same-format
>    casts and the ABI preserve them.
>
> Two readings to confirm or fix:
> - a signalling-NaN operand of a producing operation permits any
>   result (C11 F.2.1), and that is not undefined behaviour;
> - `-x`, `fabs` and same-format casts are exact **even on signalling
>   NaNs** (IEEE 754-2019 §5.5.1: `negate`, `abs` and `copy` are quiet
>   bit operations). At `6e4f0bc5`, `UnOp.Permitted` checks `a.isSNaN`
>   before `op.isExact`, and `ConvertPermitted` checks it before `src =
>   dst`, so both permit anything there. Our semantics overrides them
>   with the exact rule. Please either reorder the tests (exact cases
>   first) so the predicates match the profile, or say that the
>   unconstrained reading is intended, in which case we keep the
>   override and record it in the profile.
>
> This is AI-generated (Claude Code).

**R5b, to `kim-em/lean-c-frontend`.** (Settled: the driver selects the
frontend's profile without Annex F; section 3.)
Title: `[from lean-verified-c-compiler] Do not predefine __STDC_IEC_559__ in the core's dialect`

> **From:** `lean-verified-c-compiler`. It blocks nothing in the floats
> slice of its milestone 4, but until it lands that slice lists the
> macro as a known restriction.
>
> **What:** `Preprocess/Predefined.lean` predefines `__STDC_IEC_559__`
> 1 and `__GCC_IEC_559` 2. C11 F.1 makes that a claim of Annex F
> conformance, including F.4 (an out-of-range float→integer conversion
> gives an unspecified value and raises invalid). The shared profile,
> like your interpreter (`float-to-int-overflow`), treats that
> conversion as undefined (C11 6.3.1.4p1), so the macro promises code
> gated on it something neither semantics gives. Proposed profile change
> (P1, being confirmed with `lean-hardware-float`): do not define
> `__STDC_IEC_559__`, `__STDC_IEC_559_COMPLEX__`, or, in C23,
> `__STDC_IEC_60559_BFP__` and `__STDC_IEC_60559_COMPLEX__`; set
> `__GCC_IEC_559` and `__GCC_IEC_559_COMPLEX` to 0, so that glibc's
> `stdc-predef.h`, if included, does not define the standard macro
> either. If you prefer to keep the GCC-compatible macros for the
> frontend's own users, an elaboration-profile switch (as for #40) that
> the core selects would do. Please also update `docs/PREPROCESSING.md`'s
> *Library conformance* list.
>
> This is AI-generated (Claude Code).

**R7, to `kim-em/lean-verified-asm` (Kraken fork).** Only if needed.
(Settled: superseded by the landed repins, which share `hardwarefloat`.)
Title: `[from lean-verified-c-compiler] Kraken integration on a lean-hardware-float revision the frontend can share`

> **From:** `lean-verified-c-compiler`. It blocks our repin of
> `lean-c-frontend` (its #41, `float-bitvec`) for the floats slice of
> milestone 4, because Lake installs one copy of the float library.
>
> **What:** Kraken's `integration` (`00992c82d`, which you pin) requires
> `x86float` at `6e4f0bc5`. The frontend's `float-bitvec` requires it at
> `e6f0ab9` or later, which imports `AArch64Float` (absent at
> `6e4f0bc5`). Please check that Kraken's `integration` builds and
> passes its tests with `lean-hardware-float` at the revision the
> frontend pins (requirement name `x86float` kept), and if so move
> Kraken's pin there, so that one revision serves both. If Kraken needs
> changes for it, please say which.
>
> This is AI-generated (Claude Code).

**R8, to `kim-em/lean-c-frontend`.** (Settled: the pinned interpreter
reports it, one `floating: forced`/`free` status per exploration rather
than per run, counting an exact `-sNaN` as free.)
Title: `[from lean-verified-c-compiler] Interpreter: report whether a run executed a floating operation with a free result`

> **From:** `lean-verified-c-compiler`. It blocks the exact comparison
> of uninstrumented floating-point corpus programs (c-testsuite, your
> `tests/emitc/progs`, Csmith) in the floats slice of its milestone 4.
> Until it lands, those programs are reported as inconclusive.
>
> **What:** With the C view's permitted-result relation, a floating
> operation has more than one permitted result only when its result is
> a NaN from a non-exact operation, or an operand is a signalling NaN.
> Please have the interpreter report, per run, whether any executed
> floating operation (arithmetic, conversion, or a library call it
> models) was of either kind, counting the evaluation of typed static
> initialisers as part of the run. A run that reports none had every
> floating result forced, so its output is the only one its evaluation
> order permits, and a compiler's output can be compared with it
> exactly. A Boolean in the run's result, or a counter, is enough; the
> location of the first such operation would help diagnose a mismatch.
>
> This is AI-generated (Claude Code).

Also, not a new issue: comment on **kim-em/lean-verified-asm#6** (ours,
still open) that scalar SSE is on its `main` at `5f42cf0`, and ask for
it to be closed.

## 15. Open questions for the human

- **Q1. Float→integer out of range: UB (6.3.1.4p1) without the
  Annex F macro, or F.4's unspecified value with it?** The two go
  together: with `__STDC_IEC_559__` defined, F.1 makes F.4 govern.
  **Resolved: UB, and no Annex F claim** (section 3: profile change P1;
  `docs/PROFILE.md`; `docs/C-SEMANTICS.md`, *Floating point*):
  - the frontend interpreter already reports it as UB, so its soundness
    proof needs no change;
  - Cerberus agrees (UB017);
  - GCC's optimiser treats it as UB;
  - the alternative is cheap for the baseline compiler (every selected
    sequence yields some value), but it is a profile change across
    two repositories (the frontend interpreter's UB report becomes an
    unspecified value), and it buys little;
  - the cost of dropping the macro: code that tests `__STDC_IEC_559__`
    takes its non-IEEE path. Few real programs do (CPython and SQLite
    probe IEEE behaviour at configure or run time instead), and the
    bench and real-code runs will show it.
- **Q2. Unsigned 64-bit conversions: reuse `lean-verified-asm`'s proved
  `Builtin` blocks, or port the sequences?** Recommendation: port, and
  prove them against `X86Float.Consumer` (section 9).
- **Q3. Repin order.** The slice needs `lean-verified-asm` at `e539766`
  or later (Kraken `00992c82d`, `lean-hardware-float` `6e4f0bc5`), and
  the frontend after #41. Recommendation: the asm and Kraken repin
  first, with the trusted `AvxOperation` cases of section 1 (lane R is
  doing it). Then the frontend repin, once #41 merges and one float
  library revision builds with both Kraken and the frontend (R7 if
  Kraken must move). (Resolved: both repins landed.)
- **Q4. The scope of the MXCSR premise (PLAN.md and PROFILE.md).**
  **Resolved: the wider scope (ledger decision 16).** The MXCSR control
  bits are at their default whenever compiled code has control; foreign
  code may change them while it runs if it restores them before every
  transfer into compiled code, callbacks included; psABI §3.2.1 allows
  the change (section 3). PLAN.md's shared
  decisions and PROFILE.md's *MXCSR* and *Floating point at external
  calls* rows carry this wording. The narrower wording it replaced
  ("MXCSR at its default for every covered execution") is history.

## 16. Order of work

1. Repin `lean-verified-asm` and Kraken, with the `AvxOperation`
   cases in `Target/X64/Machine.lean` and `Target/X64/Link.lean` (TRUSTED), then
   the frontend after #41 and a shared float-library revision (Q3).
   Update `STATUS.md`.
2. C semantics: values, chunk, rules, conversions, tests and mutations.
   This is TRUSTED and needs review.
3. Target lifting: `AbiVal.sse`, `AbiSlot`, the xmm argument and result
   registers, the per-bank `AbiSig.fitsRegs` at every boundary rule, and
   `docs/TRUST.md`. This is TRUSTED, and the goldens
   change.
4. IR types, `Expr`, `Instr`, `lower` and its proof.
5. The bridge's chunk cases.
6. `Mx`, `select` and `emit`, with the sequences and the stepping lemmas
   (R1, or local ones). `classify_scalar_agrees`, which this step used
   to name, is gone since decision 50's PR C2c: `AbiMatch` uses the
   classifier itself (section 11). The split is #692's: S1 is `Mx` and
   selection of the floating operations (section 9, "As built"); S2a is
   emission of the floating instructions, the unsigned 64-bit sequences
   included (section 9, "As built: emission"); S2b is the floating ABI at
   calls, returns and parameters; S3 switches floats on, in two PRs
   (the S3a note below).

   **As built (2026-12-19): S3 is split into S3a and S3b.** S3a drops
   `Select.funcFltFree` from `FuncExtra` (so from `ShapeExtra.check`,
   which `checkLinearised` runs) and proves `Select.correct` for
   floating code: the simulation passes floating parameters, call
   arguments and results and returned values as SSE values
   (`Cfg.FVal.abi`, `Mx.abiOf`; `Proof/Select/Entry.lean`, `Args.lean`,
   `Terms.lean`, `Correct.lean`), and floating block parameters and edge
   arguments as any temporary. The intake is unchanged: the pipeline
   still runs `lower` at the flag off and `checkLowered` at the flag
   off, so no lowered program has floating code yet. The flag-off facts
   stay: the lowering's invariant (`exprFltFree` and `instrFltFree` in
   `Proof.Lower.SlotsLt` and `IOk`), and the signature facts emission's
   totality uses (`sigFltFree` through `Proof.Lower.sigOf?_fltFree`, in
   `Proof/Emit/TotalUnit.lean` and `TotalSource.lean`). SSA
   construction still leaves floating temporaries unrenamed
   (`Compile/Ssa.lean`); renaming them is a later change. S3b flips the
   pins. They are the two shared definitions `Slice.check := checkAt
   false` and `Typed.check := checkAt false` (docs/TRUST.md, *The floats
   slice's flag*), which every place the flag-off intake is decided or
   stated reads:
   - the compiler: `lower` (`Slice.check`, through `sourceRejections`,
     and `Typed.check`) and `checkLowered` (`Frontend.Typed.check`);
   - the driver: `Compile.sourceCheck`, which `Driver/Frontend.lean` runs
     before the compiler (`sourceRejections`, so `Slice.check`, then
     `Typed.check`);
   - the statements: `Main.Intake` (`Slice.InSlice ∧ Frontend.Typed ∧ …`)
     and `TotalWTStatement` (`WellTyped ∧ Slice.InSlice`), in
     `VerifiedCCSpec/Correctness.lean`, so a floating unit is outside
     both totality statements and the refinement ones until the pins
     move. The two definitions are in every statement's closure (the
     statement-deps goldens change), and docs/TRUST.md's account of the
     flag changes with them;
   - emission's totality at the flag (`sigOf?`, `CallGood`), the ABI
     tests (`abi/s3-22int-double`, a foreign variadic
     `int v(double, ...)` call with 22 INTEGER arguments) and
     `Correctness.lean`'s docstring on the bounds (22 INTEGER and 8
     SSE).

   **As built (2026-12-19): S3b.** The pins are `Slice.check := checkAt
   true` and `Typed.check := checkAt true`, and `lower` is `Lower.unit …
   true` (`Proof.Lower.lowerAt_true`), so the compiler, the driver and
   the statements all take the floats slice. The proofs moved with them:
   `Lower.correct` is `correctAt` at `true`, the facts emission's
   totality uses are stated at the flag (`Proof.Lower.lowR_good`,
   `lowS_good`, `LinChecks`), and the flag-off floating invariant is
   gone (`exprFltFree`, `instrFltFree`, `sigFltFree`,
   `sigOf?_fltFree`). Emission's checks count per class:
   `regsFit` and `callArgsOk` take their bounds from `Bounds` (22
   INTEGER and 8 SSE, counted apart, `Slice.intCount`, `Slice.sseCount`)
   for a function, a used declaration and a call of a non-variadic type,
   and from `Typed.callArity` for a variadic call
   (`Proof.Emit.bounds_fun`, `call_facts`). Still refused at S3b (since
   #869 the arrays of floating types, their element accesses and the
   pointers to them are admitted, section 17): `long double`
   values and standalone objects (a member that only occupies storage
   stays in),
   arrays of floating types as objects and any floating element access
   (a structure's or a union's floating array member is admitted as
   storage, defined and initialised, as `struct S { double a[2]; } s =
   {{1.0, 2.0}};`, but `s.a[0]` needs a pointer to a floating type; an
   automatic initialisation whose path meets an array of arrays is
   refused for every element type, `Slice.rowsOnPath`, `slice.init`),
   pointers to floating types, qualified floating types, the run-time
   floating builtin nodes (`__builtin_fabs`, `__builtin_sqrt`; `<math.h>`'s
   `fabs` and `sqrt` are ordinary external calls), at S3b floating
   trailing arguments of a variadic call (`Slice.checkVaArgs`; since
   #868 a `double` one, a promoted `float` included, is admitted, section
   8), and, in a unit
   the frontend elaborates, a file-scope `#pragma STDC FENV_ACCESS` (C17
   7.6.1; `slice.fenv`) and any `#pragma` in a function body
   (`slice.pragma`, as `<math.h>`'s `FENV_ROUND FE_DYNAMIC`). A
   file-scope `#pragma STDC FENV_ROUND` (the frontend's C23 extension)
   with `FE_TONEAREST` or `FE_DYNAMIC` that the frontend elaborates is
   admitted, both leaving the default rounding (#871); the frontend
   rejects the other directions, and `FE_TONEAREST` while `FENV_ACCESS
   ON` is in effect, in either order (`unsupported.pragma`), while
   `FE_DYNAMIC` with `FENV_ACCESS ON` elaborates and the slice refuses
   the `FENV_ACCESS` directive (`slice.fenv`).
7. Difftest and ABI generators, the Cerberus probes, and the exit
   criteria (a number of seeds with zero disagreements, all four ABI
   combinations green).

## 17. Arrays of floating types and pointers to them (#869): plan

Status: **as built**, 2026-12-20: the plan below, written against
`main` at `736b7158c` (S3b), with the coordinator's rulings on its
questions (at the end of this section).

**Why they are refused.** The intake's `Ty` has no floating type, so
`CType.slice?` has no pointer to `float` or `double` and
`QualType.object?` no floating element. Nothing downstream needs more:
- the C semantics is by `CType`: `chunkOf` gives `.flt f`, `Decode.flt`
  reads it, and `Red.deref`, the loads and stores, `ptrAdd`, `ptrDiff`
  and `memcpy` are type-generic;
- `Typed`'s `deref`, `ptrAdd`, `addrOf` and `ptrDiff` check the
  pointer by `isPtr` (`addrOf` an lvalue and a pointer result, `ptrAdd`
  a positive scale, `ptrDiff` its result and the scale's bound), so a
  new pointee kind needs no operator branch of its own. That a scale is
  the pointee's size is not a `Typed` check: it is the frontend's
  elaboration of the pointer operation. `nodeF`'s
  lvalue conversion and assignment read the lvalue's `flt?`;
- `lower` is by `CType` too (`styOf?`, `lvalue`, `readKind`);
- selection and emission are generic over `Sty`: the load and store
  tables cover `Sty.all`, `.flt` included, and S2a emits `movss` and
  `movsd` with any memory operand.

So the change is to the intake's types, and the backend is expected to
need nothing.

**Trusted change (`VerifiedCCSpec/Frontend/Slice.lean` only).**
- `Ty.flt (k : FloatKind)` is a new constructor. Like `void`, `comp`
  and `arr`, it is only a pointer's target or an array's element.
  `CType.slice?` and `QualType.slice?` never give it, so floating
  scalars stay `flt?`'s. The readers of `slice?` (`accessSize`,
  `toBoolConv`, the integer typing) are unchanged as definitions, but
  their domain grows: `accessSize` of a `double *` is now `some 8`,
  where it was `none`;
- `Ty.size (.flt k)` is `floatLayout k`'s size: 4 or 8 for the two
  kinds `elem?` and `object?` give (`Ty.flt` carries any `FloatKind`,
  and `long double`'s 16 is never reached). Its reader is
  `checkAlign`, for `object?`'s element;
- `QualType.elem?` gives `.flt k` for an unqualified `float` or
  `double` (`plainQuals`, as `flt?`). Through `CType.slice?`'s generic
  pointer case, unchanged, that gives `double *`, `float **` and
  `double (*)[3]`, and `checkConv`'s decay check of `double a[4]` and
  `double m[2][3]`;
- `QualType.object?` gives `(.flt k, count)` for an array, to any depth,
  of fixed positive lengths, whose scalar element is an unqualified
  `float` or `double` (two cases of its own, before the generic array
  case, so that no new definition is needed). A floating scalar still gives `none`, so the
  `flt?` branches of `checkObjTy` and `checkAlign` stay as they are;
- the diagnostic text of `checkTy` and `checkObjTy`, and the doc comments
  of the floats section.

No other trusted definition changes:
- in `Slice.lean`: the body of `CType.slice?` (re-elaborated in
  `elem?`'s mutual block), `slice?`, `flt?`, `checkAlign`, `checkConv`,
  `ptrToPtrConv` and `checkBackCast`;
- `Typed.lean`, apart from docstrings at most;
- the C semantics and the target;
- `Correctness.lean`.

The statement-deps goldens of the three statements whose closures
hold the intake's `Ty` move (`TotalIntakeStatement`, `TotalWTStatement`
and `NoStuckStatement`).
Qualified pointees stay refused (`const double *`, `const double
a[2]`): their lvalue conversion needs `flt?` of a qualified type, which
is #870's.

**The flag-off intake.** `checkAt false` is the integer slice that
docs/design/AARCH64.md's floating row cites. Without a gate it would
admit floating arrays, and pointers to floating types, as storage and as
addresses. It would still admit no floating value: a floating scalar
object type, parameter or result is refused by `checkObjTy` and
`checkTy` with the flag off, and every floating load, store, constant
and operation by `Typed`'s floating branches (`nodeF`), which need the
flag. Not every address passes, though: `checkExpr` checks the type of
every designator (`var`, `deref`, `member`) with `checkObjTy`, even
under `&`, so `&a[1]` and `&*p` of a floating element are refused
(`slice.type`) with the flag off, while
`a + 1` and `p` are admitted. That is a refusal, so it is allowed; it
is pinned in `IntakeTests`. The alternative is a
refusal at `false`, in `checkTy` and `checkObjTy`, of a `Ty` that
contains `.flt`. That costs more trusted text, for a flag no statement
reads (Q1).

**Untrusted.**
- The proofs:
  - `sty (.flt k)`;
  - `Proof/Lower/Expr.lean` (`ptr_slice` and the `slice_ne_*` family);
  - `Proof/WellTyped`: `elem_size_pos`, `SigTy` and the `object?` facts;
  - `SliceFactsCheck`, `SimCallSig`, `Emit/TotalUnit` (globals by
    `object?`) and `Iface/Lower`.
- Mutation blocks for the `elem?` and `object?` floating cases and for
  `Ty.size (.flt k)`.

**Decision-72 audit.**
1. *Character-written bytes read as a float.* Bytes written through a
   character lvalue into a declared `float` or `double`, then read as
   that object: `Decode.flt` of integer bytes is defined, as 6.5p7 (a
   character lvalue) and 6.2.6.1p4 have it. The other direction is not
   C17's: reading the bytes of a character array as a `double`
   (a standalone automatic `unsigned char buf[16] = {0}; double *p =
   (double *)buf; return *p == 0.0;`, which the intake admits) is
   undefined by 6.5p6-7, the bytes' effective type being
   `unsigned char`. The model defines it too (`c17-3`: no effective-type rule,
   more defined than C17, a restriction on the compiler only).
2. *Indeterminate bytes.* A floating load of bytes any of which is
   `.undef` gives `mixed` (`Decode.indet`). A use that needs a
   determinate value (arithmetic, a comparison, a branch, a conversion,
   passing or returning it) is then undefined; a copy into a
   non-volatile object of the same type (`Mem.encode` writes the bytes
   back), or discarding it, is not.
   - binary32 and binary64 have no non-value representation (F1). An
     array not declared `register` and accessed through an element is
     not `register`-like, since the element access decays it (an array
     used only as `sizeof`'s operand is not converted, 6.3.2.1p3, and
     the model marks it `register`-like; a `register` array's decay is
     `c17-19`'s), so 6.3.2.1p2 does not apply, and C17 gives an
     unspecified value.
     The semantics is therefore less defined than C17.
   - `double a[2]; return a[0] > 0;` reaches this case.
   - It is `c17-147`'s class (#574), but that row named only integer
     loads. Since S3b the case is already reachable through a floating
     member of an addressed structure with no initialiser, and through
     a floating scalar whose address is taken only under `sizeof`
     (`(void)sizeof &x`); since #869, which admits `double *`, through a
     scalar whose address is evaluated too (`g(&x)`) (Q2). A never-addressed `register`-like scalar's read is
     undefined in C17 as well (6.3.2.1p2).
3. *NaN payloads.* Memory does no canonicalisation (F9, `Decode.flt`),
   and neither do `movss` and `movsd`.
4. *Aliasing through `char *`.* A character read of a float's
   determinate bytes is a `LoadChar` of integer bytes. The
   representation classifiers (`ptrConvQualOnly`) follow conversion
   chains by syntax, but `qualOnlyPtrConv` judges the chain's start by
   type, and recognises integer and composite pointees only: so a round
   trip `(double *)(void *)&d` counts as changing the type, as
   `(int **)(void *)&p` already does (their documented conservative
   case), where `(int *)(void *)&i` does not. Type-based alias analysis
   is excluded by `c17-3`.
5. *`memcpy` of float arrays.* `Red.memcpy` copies bytes.
   - Copying the `.undef` markers is `c17-149`'s; a floating load of
     the copied bytes afterwards is `c17-147`'s (item 2).
   - Dead pointer fragments, by the lifetime at the first copy: a
     pointer's byte copied into a float array while its pointee lives,
     then read after the pointee dies, is `c17-143`'s, whose row said
     that pointers to floating types are refused (#869), so its text
     changes: the class becomes reachable directly. A byte first copied
     from the pointer after its pointee died (`{ int x; p = &x; }
     __builtin_memcpy(a, &p, 1);`) is `c17-144`'s: the pointer is then
     indeterminate, and C17 permits an unspecified byte.
6. *Misaligned pointers.* `(double *)buf`, for an unrevealed
   `unsigned char buf[8]` whose recorded alignment is 1 (a standalone
   automatic array of 16 bytes or more is 16-aligned, `C.localAlign`,
   so no placement misaligns it; that does not hold of a member, though
   a member such as `s.buf` of `struct S { double h; char pad; unsigned
   char buf[16]; }`, at offset 9, misaligns `(double *)s.buf` in every
   placement, which is undefined in C17 too, not this class), is `c17-129`'s class with a floating
   destination: alignment that depends on placement (blocking, #925).
   The row's text needs updating, and no refusal is added (Q3).
7. *Rows of a flexible array member.* A `double (*p)[3]` that foreign
   code returns, designating an empty flexible member `double rows[][3]`
   of `struct S { long n; double rows[][3]; }`, asks the row's 24 bytes
   when `*p` decays, where C17 6.7.2.1p18 defines forming the pointer:
   `c17-153`'s class (#783), recorded for every element type
   (docs/design/SLICES.md, *Arrays of arrays*); #869 adds floating rows
   to it, with no new refusal.

**Tests.** The admissions are checked to flip: on the base they are
refused (a scratch build with the `elem?` and `object?` floating cases
removed refuses `float-arrays.c` and `dsum.c`, and the mutation blocks
are killed by their named tests). The exclusions (`const double *`,
`const float *`, qualified floating arrays, `long double`, zero-length
floating arrays) passed on the base too and are expected to keep
passing. `SemTestsIndetFloat` pins the C semantics, unchanged by #869:
it is expected to flip when #574 lands.
- `IntakeTests`: the floating-array and floating-pointer guards above
  flip, and their positive neighbours are added.
- An accept fixture, `tests/intake/accept/float-arrays.c`, with an
  `accept-env` component built by gcc, compared with gcc by the
  intake area, at the default level and at `-O1`. It covers:
  - `double *` and `float *` passed to and returned from foreign code;
  - a NaN payload's round trip through an array and through
    `memcpy`, and `-0.0`;
  - a float's bytes read through `unsigned char *`;
  - a two-dimensional `float` array, through a pointer to a row (a
    two-dimensional `double` array is an `IntakeTests` guard);
  - `s.a[i]` of a floating array member;
  - pointer arithmetic and subtraction.
- An ABI test passing `double *` and `float *` arguments and results in
  both directions.
- `LowerTests`: typing guards (`typedAt`) only. The emit smoke tests
  have no floating array; the end-to-end coverage of lowering and
  emission is the accept fixture, at `-O0` and `-O1`.

The random difftest generator has no floats: the floating reference is
#882's. So the gcc-referenced coverage is the accept fixture and the ABI
test.

**PRs.**
- **One TRUSTED PR** carries the intake, the proofs, the tests, the
  docs, the C-SEMANTICS rows and the tracker swap. `tests/tracker_test.py`
  compiles the demos with the built lean-cc, so `dsum` moves to
  `LEAN_OK` in the same PR. `floats` then gets a new only-blocker demo,
  refused for a `const double *` (#870).
- **A backend PR before it**, only if the tests find a gap. None is
  expected.

**As built.**
- The trusted change is the list above, and nothing else.
- In the proofs, `sty (.flt k)` is `.ptr`, the
  placeholder of the other pointee-only types: `.flt` is never a value's
  type. `elem_compat` has a floating case: compatible floating elements
  are the same `Ty.flt`.
- The backend needed nothing: `dsum.c` and the accept fixture compile
  and run as gcc's at `-O0` and `-O1`.
- The ABI coverage is in the accept fixture
  (`tests/intake/accept/float-arrays.c`, with its gcc-built component in
  `accept-env`), with no separate `abi.py` subcommand. Arguments of both
  pointer types go both ways. Results from gcc to the unit: `env_pick`'s
  `float *`, through which the unit stores, then prints the element by
  its own index (`m[1][1]`), and `env_last`'s `double *`, dereferenced
  and printed. From the unit to gcc: the unit calls gcc's `env_cb`,
  which calls back the unit's `unit_mid` (a `double *`), `unit_get` and
  `unit_at` (a `float *`), dereferences both results and returns their
  sum with `unit_get`'s, which the unit prints.
- The tracker's `floats` demo is now `dnorm.c`, refused for a pointer
  to `const double` (#870). `dsum.c` compiles, and is in `LEAN_OK`.

**Questions, with the rulings.**
- **Q1:** gate `checkAt false` or not.
  *Ruling: no gate.* docs/design/AARCH64.md's floating row says that
  `checkAt false` admits these types as storage and addresses, and no
  floating value.
- **Q2:** what to do about indeterminate floating loads:
  - (a) widen `c17-147` and #574 to floating loads (recommended);
  - (b) a new row, `c17-164`, with its own fix issue;
  - (c) refuse automatic floating arrays without an initialiser.
    This leaves reads through pointers into arrays that are only
    partly written.

  *Ruling: (a).* `c17-147` names floating loads, with S3b's
  structure-member case recorded explicitly. The witnesses are
  `SemTestsIndetFloat.a0_read_mixed` and `cmp_mixed_no_step`.
- **Q3:** widen `c17-129`'s text to floating destinations, or refuse
  those conversions.
  *Ruling: widen the text*, with no refusal. `c17-143`'s sentence on
  pointers to floating types is updated too.

## 18. Qualified floating types (#870): as built

Status: **as built**, 2026-12-21, against `main` at `cd3ad8e84`.

**The trusted change (`VerifiedCCSpec/Frontend/Slice.lean` only).** A
floating scalar (`QualType.flt?`), element or pointee (`QualType.elem?`)
and an array's floating element (`QualType.object?`) take the slice's
qualifiers, `sliceQuals` (`const` and `restrict`, not `volatile`, no
alignment of an aligned typedef), in place of `plainQuals`. This is how
the integer types already take them: `const double` has `double`'s kind,
as `const int` has `int`'s slice type. C17 6.2.5p26 gives the qualified
and unqualified versions the same representation and alignment. The
diagnostics of `checkTy` and `checkObjTy` lose their "unqualified" clause,
and the doc comments change with them. No other trusted text changes:
`Typed.lean` reads floating types only through `flt?`, the C semantics
reads `const` from the declared type (`C.objKind`, `C.localKind`: a
modification is undefined, 6.7.3p6), and `Correctness.lean` is
unchanged. The statement-deps goldens of the statements whose closures
hold `flt?` move.

**Still refused:**
- `volatile` floating types (#1004, with the volatile series);
- a `const` member of any type, a floating one included (`Slice.memberOk`,
  docs/design/SLICES.md, *Writability*);
- `long double`.

**Decision-72 audit.** No admitted case is less defined than C17:
- a store to a `const` object is undefined in both. The frontend refuses
  a store through a `const` lvalue (6.5.16p2), and a store through a cast
  pointer to an object defined `const` has no step in the semantics
  (`objKind`);
- a read of an automatic `const double` without an initialiser is
  `c17-147`'s class, as for an unqualified one;
- the qualification conversions of pointers to floating types, which add
  `const` implicitly or remove it by a cast, are the integer pointees'
  (`ptrToPtrConv`, docs/design/SLICES.md).

**Untrusted.** `Proof/WellTyped/Types.lean`'s `flt_parts` and `flt_quals`
conclude `sliceQuals` of the qualifiers in place of `q.quals = {}`, and
`good_float`, `good_of_flt`, `flt_notVolatile` and their callers follow.
Nothing in the lowering, selection or emission changed. The backend
already lowered a `const double` (`styOf?` is by `CType`).

**Tests.**
- `IntakeTests`: the #870 guards flip, with positive neighbours (a
  `const double *restrict` read, `const` locals, parameters and static
  tables) and negative ones (`volatile`, `const volatile`, an aligned
  floating typedef, a `const double` member). `flt_quals_slice` pins the
  four functions, and the mutation blocks `fl870-*` are killed by it.
- `tests/intake/accept/float-quals.c`, with its gcc-built component in
  `accept-env` and a fixed `float-quals.stdout`, is run at the default
  level and at `-O1`.
- The tracker's `floats` demo is now `dprint.c`, refused for a `double`
  passed as a trailing argument of `printf` (#868, PR #946). `dnorm.c`
  compiles, and is in `LEAN_OK`.
