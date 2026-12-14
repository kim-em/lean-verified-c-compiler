# The floats slice: design

Status: **design note for the floats slice of milestone 4** (PLAN.md,
*Milestones* 4). There is no Lean code yet. It decides or proposes the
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
| F1 | Types | `float` is IEEE binary32 and `double` is binary64 (C17 F.2). `long double` values stay out: the frontend rejects them and accepts only declarations and `sizeof` (PLAN.md, *Not supported*) |
| F2 | Source values | two new `C.Val` constructors holding raw bit patterns, `f32 (BitVec 32)` and `f64 (BitVec 64)`, with no canonicalisation |
| F3 | Operations | each one is `lean-hardware-float`'s C view. Any result its `Permitted` predicates allow may be chosen nondeterministically at the producing operation |
| F4 | Evaluation method | `FLT_EVAL_METHOD == 0`: every operation is evaluated in its own type, so there is no excess precision and no x87 |
| F5 | Contraction | `FP_CONTRACT` off: no fused multiply–add is ever formed (C17 6.5p8; F.7) |
| F6 | Environment | `FENV_ACCESS` off. The MXCSR control bits are at their default at every point of every covered execution: round to nearest even, all exceptions masked, FTZ and DAZ off. The status flags are unobservable |
| F7 | Overflow, division by zero and invalid operations | defined by Annex F (`__STDC_IEC_559__` is 1), so they are **not** undefined behaviour. This overrides the generic UB of C17 6.5p5 and 6.5.5p5, and of 6.3.1.5p1 for out-of-range demotion |
| F8 | Float→integer out of range | **undefined behaviour**, citing 6.3.1.4p1 (PROFILE.md). This is listed as an explicit restriction against F.4 (open question Q1) |
| F9 | NaNs | payloads are chosen at the producing operation within `Permitted`, and are preserved bit for bit by every copy, load, store, `memcpy`, cast to the same type, `-x`, `fabs` and the ABI |
| F10 | Signed zeros | exact, as in IEEE 754. No folding or rewrite may change the sign of a zero |
| F11 | Memory | a new chunk, `Chunk.flt n` with `n` 4 or 8. Its bytes are the little-endian bit pattern, so they are the same bytes as an unsigned `n`-byte integer |
| F12 | ABI events | a new `AbiVal.sse w v` constructor, so events carry the register class. The lifting reads SSE arguments from `%xmm0`–`%xmm7` and SSE results from `%xmm0` |
| F13 | Classifier | the compiler uses `lean-verified-asm`'s shared classifier (`X86Asm.Call.classify`). The trusted lifting has its own small rule, and the two are proved to agree. The complex slice extends both |
| F14 | IR | `Sty.flt FFmt`. Arithmetic and demotion are *instructions* with a relational step, since they can produce a NaN. Comparisons and integer→float conversions are pure `Expr`s, and float→integer conversion is an `Expr` with an undefined case |
| F15 | Selection | baseline SSE2, legacy encodings only: no AVX/VEX, no FMA, no x87, no packed memory operands, no constant pool |
| F16 | Slice bounds | at most 6 INTEGER and 8 SSE arguments, as the integer bound `Bounds1` already does; stack arguments come with the ABI slice. Conversions between `__int128` and floating types are rejected until request R4 lands |

## 1. Where the dependencies stand

The slice cannot start on the current pins: **every floating-point
capability it needs is on the companions' `main`, but after the commits
this repository pins.** This is our own work (a repin PR), not a
request.

| Dependency | Pinned here | What the slice needs | First on `main` at |
|---|---|---|---|
| Kraken (`kim-em/kraken`) | `b20d1148` | scalar SSE (`add`/`sub`/`mul`/`div`/`sqrt`/`min`/`max` `ss`/`sd`, `ucomis*`/`comis*`, `cvtsi2s*`, `cvtts*2si`, `cvtss2sd`/`cvtsd2ss`), with `lean-hardware-float` semantics | `integration` `3c7208bc7`. `lean-verified-asm` pins `00992c82d` |
| `lean-verified-asm` | `49b9461f` | the SSE encoder, decoder and checker; the shared classifier (`X86Asm.Call.Classify`, `Properties`); `Builtin.u64ToFloat`/`floatToU64`/`u32ToFloat`/`floatToU32`; `SseStep` lemmas | classifier `13fe129`; SSE `5f42cf0`; head `e539766` |
| `lean-hardware-float` | not a dependency | `X86Float` (`F32`/`F64`), the C view `X86Float.C.Double`/`Single`, `C/Permitted.lean`, and the theory (`Compare`, `ToIntBasic`, `QuietNaN`, `NaNRel`) | `6e4f0bc5`, through Kraken's manifest (requirement name `x86float`) |
| `lean-c-frontend` | `16f7e47f` | `CFrontend.Interp` with floating point on the C view; float constants as `BitVec` (its issue #41, in progress on `float-bitvec`) | after #41 |

When the pins move:
- keep the Lake requirement name `x86float` while Kraken requires that
  name. `lean-hardware-float`'s *Notes for consumers* explain why: two
  names install two copies and fail on duplicate modules;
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
8/8). `long double` declarations and `sizeof (long double)` are
accepted. Every `long double` value is rejected by the frontend, as are
decimal floating types and `_Float128`. No `CType.float .longDouble` can
reach the semantics as a value, and the semantics has no rule for one.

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
`mixed bs`. Every use of an indeterminate value other than copying it
is undefined. Binary32 and binary64 have no trap representations, but
the rule does not depend on that.

## 3. Evaluation method, rounding and environment

**`FLT_EVAL_METHOD` 0 (F4).** Both frontends (ours and GCC) predefine
`__FLT_EVAL_METHOD__` 0 (frontend `Preprocess/Predefined.lean`). Every
`float` operation is a binary32 operation and every `double` operation a
binary64 one, each rounded once to its type (5.2.4.2.2p9). The frontend
makes every usual arithmetic conversion explicit (`conv .usualArith`), so
the semantics never widens on its own. `float_t` and `double_t` are
`float` and `double`. C17 F.6 (the return statement converts as if by
assignment) has no content at method 0.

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
    non-default modes while the pragma is off. So status flags are not
    observable, and covered executions never change the control modes.
  - **Gap:** the frontend accepts every `#pragma STDC` silently
    (`Elab/Types.lean`, `elabPragma`: `"STDC" :: _ => pure ()`).
    `FENV_ACCESS ON` is therefore ignored, which is not conforming
    (request **R5**). Until R5 lands, this is a trusted assumption,
    listed in `docs/TRUST.md` with the slice.
  - `FP_CONTRACT` and `CX_LIMITED_RANGE` are harmless to ignore, so R5
    asks only about `FENV_ACCESS` (and C23's `FENV_ROUND`).
- **MXCSR.** Kraken has no MXCSR. Its scalar SSE operations are
  `lean-hardware-float`'s default-environment functions, so Kraken
  agrees with the semantics only while the control bits are at their
  default. This is stated as a loader and contract assumption, not
  proved:
  - **At entry:** psABI §3.4.1 gives MXCSR `0x1F80` and the x87 control
    word `0x037F` at process entry.
  - **Across calls:** psABI §3.2.1 makes the MXCSR control bits and the
    x87 control word callee-saved. The external-function contracts may
    not change them (PROFILE.md, *Floating point at external calls*).
    So a program that calls `fesetround` or `fesetenv` with a
    non-default mode makes its environment break its contract
    (`envBad`): any target behaviour is permitted from that call on, and
    `docs/C-SEMANTICS.md` must say so.
  - **The unit itself:** the compiled code never writes MXCSR or the x87
    control word. This holds by construction, since the selection
    subset (section 9) has no `ldmxcsr`, `fldcw`, `fxrstor` or `xrstor`,
    and Kraken does not even have them.
  - **Status flags:** they are sticky and change freely. Neither
    semantics has them, so they need no argument.
- `fetestexcept`, `fegetround` and the other `<fenv.h>` functions are
  external functions with contracts. With `FENV_ACCESS` off, a
  `fetestexcept` result is unconstrained (7.6.1p2), and its contract says
  so. `fegetround` returns `FE_TONEAREST` under the contract.

## 4. NaNs and signed zeros

**The rule (F3, F9).** For each operation `op` on operands `a`, `b`, the
source step chooses a result `r` with `Permitted op a b r`, using
`lean-hardware-float`'s predicates in `X86Float/C/Permitted.lean`:
`Double.BinPermitted`, `UnPermitted`, `ToFloatPermitted`,
`Single.ToDoublePermitted` and the rest. Concretely:
- **A signalling-NaN operand permits any result.** C17 F.2.1 leaves
  signalling NaNs undefined, and the C view reads that as an
  unconstrained result rather than as undefined behaviour. This is the
  weaker reading, so it adds no UB. Signalling NaNs arise only from
  bits written as integers: through a union, `memcpy`, or an external
  function.
- **A NaN result of arithmetic, `sqrt` or a conversion between formats
  may be any quiet NaN, with any sign and payload.** The x86 result is
  one of them (`Double.x86_permitted`, `BinOp.eval_permitted`).
- **`-x` and `fabs` are exact sign-bit operations,** NaNs included
  (F.3; IEEE 754-2019 §5.5.1). A cast to the operand's own type is the
  identity (6.5.4; `ConvertPermitted` with `src = dst`), signalling NaNs
  included.
- Every non-NaN result is fixed: the correctly rounded result in the
  default environment.

The choice is made once, at the producing operation. From then on the
bits are data. A temporary, a stack slot, a load, a store, `memcpy`,
union punning, the frontend's `signbit` (read through a union), argument
passing and returns all preserve them exactly (PLAN.md, *Nondeterminism*;
PROFILE.md, *NaN results*).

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
| `__int128` ↔ F | not provided by the C view | — | **rejected** in this slice (F16; request R4). Note 6.3.1.4p2: `(float)` of an `unsigned __int128` above `FLT_MAX` is undefined in ordinary C |
| F → `_Bool` (6.3.1.2) | `ne x 0` | never | `ucomis` against a zeroed `%xmm` (`xorps` register form), `setne`/`setp`, `or` |
| F → `int8/16/32` | `toInt32?`, then a range check for the narrow types | the truncated value is not representable (6.3.1.4p1), including NaN and ±∞ | `cvtts{s,d}2si` (32-bit), then the low bits |
| F → `int64` | `toInt64?` | likewise | `cvtts{s,d}2si` (64-bit) |
| F → `uint8/16` | `toInt32?` and a range check | outside `(-1, 2^w)` | 32-bit `cvtts*2si`, then the low bits |
| F → `uint32` | `toUInt32?` | outside `(-1, 2^32)` | 64-bit `cvtts*2si`, then the low 32 bits (the defined range lies within `int64`) |
| F → `uint64` | `toUInt64?` | outside `(-1, 2^64)` | `Builtin.floatToU64`, or its port |
| `float` → `double` | `Single.toDouble`, exact; a NaN is quieted (`ToDoublePermitted`) | never | `cvtss2sd` |
| `double` → `float` | `Double.toFloat`: round to nearest; overflow gives ±∞ (`ToFloatPermitted`) | **never** (F7: F.3 gives the IEEE conversion, so the UB in 6.3.1.5p1 for out-of-range values does not apply) | `cvtsd2ss` |
| F → the same F (`cast`, `assign`) | the identity, bit for bit | never | no instruction |
| pointer ↔ F | a constraint violation (6.5.4p4) | — | rejected by the frontend |

`(unsigned)-0.5` is `0` and defined: the truncated value is `0`
(6.3.1.4p1 and its footnote: the portable range is `(−1, Utype_MAX+1)`). `(unsigned)-1.0` is undefined. The narrow
types need their own range check: `(signed char)300.0` is undefined
(Cerberus agrees, section 13), although `cvttsd2si` and truncation give
`44`. Selection may produce any value there, since the source is
undefined.

## 6. Constant folding constraints

The milestone-3 compiler does not fold. The constraints bind any later
folding in `lower` and every milestone-8 pass. The one rule behind them
is that **a rewrite must map every input to a result the source
permits** (F3).

Folding is done with the C view's evaluation functions: `C.Double.add`
and the rest, which are the x86 results. A folded value then equals what
the unfolded code computes at run time. So folding one copy of an
expression and leaving another unfolded cannot make two uses of one
source value disagree. Folding to any other permitted NaN would also be
sound, but is not worth the proof.

Valid rewrites:
- folding any operation on constants with `eval`. Comparisons and
  integer→float conversions are deterministic;
- `x * 1.0 → x`, `x / 1.0 → x`, `x + (-0.0) → x`, `x - (+0.0) → x`,
  `-(-x) → x`: exact on non-NaNs, a quiet NaN maps to itself (which is
  permitted), and a signalling NaN permits anything;
- `a + b ↔ b + a` and `a * b ↔ b * a` (PLAN.md);
- `x / 2^k → x * 2^-k` when both powers are representable: the same exact
  quotient, rounded once;
- deleting a dead floating-point operation, and evaluating one
  speculatively: no float operation traps (exceptions are masked) and
  none is undefined, apart from float→integer conversion.

Invalid rewrites (C17 F.9.2, F.9.3):
- `x + 0.0 → x` (`-0 + 0 = +0`), `x - x → 0.0`, `0.0 * x → 0.0`,
  `x / x → 1.0`, `x == x → 1`, `x != x → 0`, `!(x < y) → x >= y`;
- reassociation, distribution, `x * y + z → fma` (F5), and reciprocal
  multiplication by a non-power of two;
- `(float)((double)a op (double)b) → a op b`. This is valid for
  `+ - * /` and `sqrt`, by double rounding, and `lean-hardware-float`
  has `Theory/DoubleRounding.lean`. It is excluded until someone proves
  it;
- hoisting a float→integer conversion above the test that guards it:
  the conversion is partial, like integer division.

A conversion of an out-of-range constant (`(int)1e10`) is undefined in
the source. The folder must stay total. It either leaves the conversion
in place or returns any value of the target type; it must never fail.

## 7. Memory and the memory bridge

**The chunk (F11).** `Chunk.flt (n : Nat)` with `n ∈ {4, 8}` is a new
case of the trusted `Chunk`. `chunkOf T (.float k)` is `.flt
(T.floatLayout k).size`.
- **`encode (.flt 4) (.f32 b)`** is `bytesOfInt 4 b.toNat`, mapped to
  `.int`, and likewise for `.f64`: the little-endian bytes of the bit
  pattern. These are exactly the bytes of `encode (.int n false)`, so
  every bridge lemma about integer bytes applies unchanged.
- **`Decode m (.flt n)`** gets one new rule, a copy of `Decode.int` that
  builds `.f32`/`.f64` from `intOfBytes false`. Pointer fragments read
  through a float lvalue expose their blocks, as for an integer read
  (TS 6010: a non-pointer read of a pointer's representation). That is
  the conservative choice, consistent with `Decode.int`. Indeterminate
  bytes fall to the existing `Decode.indet` rule, since `.flt n` is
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
matters for K&R calls, unprototyped calls and calls through mismatched
declarations, where an `int` and a `float` of the same width travel in
different registers.

**The lifting** (`Target/Open.lean`, trusted):
- `argVals` takes a list of slots, `AbiSlot := int w | sse w`, instead
  of widths. INTEGER slots are read from `%rdi … %r9` in order, and SSE
  slots from `%xmm0 … %xmm7` in order, as `.sse w ((zmm i).setWidth w)`;
- `retVal` reads `%rax` or the low bits of `%xmm0`;
- `callIn` writes arguments to the same places, and `retOut` reads the
  result the same way;
- `Saved` is unchanged, since no `%xmm` register is callee-saved.

These are new cases plus one changed parameter type, so the
statement-deps goldens change. The commit is marked TRUSTED and explains
this.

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
  signature of scalar types within F16's bound, `classify` places the
  k-th INTEGER argument in `intArgReg k` and the k-th SSE argument in
  `xmm k`, each as one piece at offset 0 of the type's size, and the
  result in `%rax` or `%xmm0`. It follows from
  `X86Asm.Call.Properties` (`argPieces_xmm`, `placeArgs_regs`) plus a
  direct induction. So the classifier stays out of the trusted base.
- **Complex reuse.** The complex slice adds `complexFloat`/
  `complexDouble` to the adapter, and to the lifting's rule (one SSE
  slot of 64 bits holding both parts, or two slots of 64 bits), then
  re-proves the agreement lemma. The stack case (only one SSE register
  left) comes with the stack-argument slice, which the complex slice
  depends on anyway (milestone 9's "seven named `double`s" test).
- **Varargs** (a later slice): `%al` (the classifier's `CallLayout.al`)
  and the register save area (`X86Asm.Call.Varargs`) for SSE arguments.
  Until then variadic functions stay rejected (`Slice1`).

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
flattens these the same way. Integer `++`/`--`/`op=` on a float lvalue
lowers to `fbin` with the constant `1.0` (`incDec`, `compoundAssign` with
`computeType`).

**`linearise`.** No new construct. Float conditions become `Term.br` on
an `fcmp`. The negation rule of section 4 applies: swap the targets,
never flip the predicate.

**`Mx`** (deterministic, x86-64):
- vregs stay 64-bit values. **An `f32` vreg holds its bits
  zero-extended**, the same invariant as 32-bit integers. Emission keeps
  it with `movss` loads (which clear bits 32–127), 64-bit `movq` stores
  of the scratch register, and `movd` (32-bit, zero-extending) for every
  `f32` that arrives in an ABI register;
- new instructions: `fbin f op dst a b`, `fsqrt f dst a`, `cvtff`,
  `cvtif (w ∈ {32, 64})`, `cvtfi (w ∈ {32, 64})`, `u64tof`, `ftou64`,
  and `fsetcc f c dst a b` with `c ∈ {oeq, une, ogt, oge}`. There is
  also `Term.fbr`, keeping flags fused (D4);
- `<` and `<=` are `ogt`/`oge` with the operands swapped;
- `fneg` and `fabs` are integer operations on the bits (`xor` or `btc`,
  `and` or `btr`, with the sign mask), so no `%xmm`, constant pool or
  packed memory operand is involved;
- float constants are integer immediates (`movabs` into the slot). There
  is no `.rodata` pool, so the fragments stay label-closed.

**Instruction-selection subset (F15).** Only these, all baseline SSE2
with legacy encodings, all modelled by Kraken at `00992c82d`, and all
encodable by `lean-verified-asm`:

| Use | Instructions |
|---|---|
| moves | `movss`/`movsd` (xmm ↔ m32/m64, xmm ↔ xmm), `movd`/`movq` GPR ↔ xmm (`movIn`/`movOut`) |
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

`%xmm14` and `%xmm15` are the emission scratch registers: they are
caller-saved and never ABI argument registers. With `spillAll`, `x := a
+ b` is `movsd a(%rsp), %xmm15; addsd b(%rsp), %xmm15; movq %xmm15,
x(%rsp)`. The `ss` form is the same with `movss` (the store stays a
64-bit `movq`, which writes the zero upper half).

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
- `Target/Open.lean`: `AbiSlot`, the SSE argument and result registers
  (section 8);
- `C/Value.lean`, `C/Mem.lean`, `C/Expr.lean`, `C/Step.lean`: `Val.f32`/
  `f64`, `Chunk.flt`, the float rules of section 4, the conversions of
  section 5 and the undefined case of F8, each citing its clause;
- `docs/TRUST.md`, which gains:
  - the MXCSR and x87 control-word assumption (psABI §3.4.1 at entry,
    §3.2.1 across calls, the contracts);
  - Kraken's scalar SSE semantics, which are `lean-hardware-float`'s
    default-environment functions, as part of trusting Kraken;
  - `lean-hardware-float` itself, whose C view and x86 functions both
    semantics use (PLAN.md: "shared by both semantics");
  - the frontend's float-literal conversion and static folding, both
    parts of trusted elaboration;
  - until R5, the assumption that no `FENV_ACCESS ON` pragma is in force;
- `docs/C-SEMANTICS.md`:
  - a *Floating point* section (sections 2 to 5 of this note, with the
    citations);
  - *Restrictions*: F8 and the `__int128` rejection;
  - a note that `fesetround` to a non-default mode is `envBad`.

Kraken's `Effects` has no floating-point fault, since exceptions are
masked: `cvttsd2si` of a NaN gives the integer indefinite value, and
division by zero gives an infinity. The only new way to fault is an
alignment `#GP` from a packed SSE memory operand, which the subset
excludes.

## 11. Proof obligations and the lemma inventory

| Obligation | Pass or proof | What it rests on |
|---|---|---|
| F→integer is UB exactly where `toInt*?`/`toUInt*?` is `none` or out of range | C semantics tests (SemTests), not a proof | the C view's partial conversions |
| `lower` refines C for float expressions | `Proof/Lower` | the relational `fbin` steps choose the same `r` as the source; conversions match the C semantics clause for clause |
| linearisation, block→flat bridge | unchanged in shape; new chunk cases | integer-byte lemmas reused (F11) |
| `select`: each Mx float rule produces a result the Cfg step permits | `Proof/Select` | `Double/Single.x86_permitted`, `BinOp.eval_permitted`, `convertEval_permitted`, `UnOp.eval_permitted` (all in `lean-hardware-float` `6e4f0bc5`, `C/Permitted.lean`) |
| comparison flags | `Proof/Select` or `Proof/Emit` | `Theory/Compare.lean`: `ucomi_zf`, `ucomi_pf`, `ucomi_cf`, `Cmp.rflags_*`, `cmp_swap`, `lt_iff`, `le_iff`; plus a short bridge from the API's `F64.cmpRflags a b = BitVec.ofNat 64 (cmp a b).rflags` to the `Bits` statements (to write here) |
| truncating conversions agree where defined | `Proof/Emit` | `Theory/ToIntBasic.lean`: `C.Double.cvtt32_of_toInt32?`, `cvtt64_of_toInt64?`, and the `Single` ones (exist) |
| unsigned conversions | `Proof/Emit` (port) | `X86Float.Consumer.*` (exist); `lean-verified-asm` `Builtin/Convert.lean` (exists, unpinned) |
| stepping each selected instruction | `Proof/Emit` | **missing in Kraken**: Kraken has the semantics (`MachineData.sseScalar`, `movScalar`, `AvxRegOrMem.interpScalar`) and `sseScalar_mono` only. There are no `RegZmms` get/set lemmas and no stepping lemmas. `lean-verified-asm` has register-form lemmas (`X86Asm/Builtin/SseStep.lean`: `ucomiss`, `ucomisd`, `scalar`, `movScalar`, `cvtsi2ssq`/`sdq`, `cvttss2siq`/`sdq`, `orps`; `Feasibility/Float.lean`: `take_get_xmm`, `setLegacyLow`), but none for memory sources, the 32-bit conversion forms or `movd`/`movq` (request R1) |
| f32 vregs stay zero-extended | `Proof/Emit` | `movScalar`'s load case (`zeroExtend`), the `movOut` 32-bit case |
| the lifting reads what the classifier assigns | `classify_scalar_agrees` (new) | `X86Asm.Call.Properties` (exists, unpinned) |
| no MXCSR or x87 control write | by construction | the subset (section 9). Kraken has no such instruction |
| the main theorems | statements change only through `AbiVal`/`AbiSlot` | statement-deps goldens updated in the TRUSTED commit |
| totality | `lower` rejects only by the F16 predicates; `select` and `emit` total | the subset is encodable (`lean-verified-asm` M3: every SSE operation over every `%xmm` and memory form) |

## 12. Test plan

**Differential testing** (`tests/difftest`; PLAN.md, *Testing* 1). This
needs `gen_slice1.py` features `+float` and `+double`, and a bump of
`GENERATOR_VERSION`.
- **Program shapes:** float and double locals, globals with
  initialisers, parameters, results and arrays. Mixed int/float
  expressions exercise every usual arithmetic conversion, `?:` with
  float operands, float conditions in `if`/`while`/`&&`/`||`/`!`,
  compound assignment and `++`/`--` on floats, and casts in every
  direction of section 5.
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
  a range test, `(d > -2147483649.0 && d < 2147483648.0) ? (int)d : 0`,
  so that generated programs stay defined. The guard's own comparisons
  exercise the unordered cases.
- **Observation:** a `rt.c` helper `dt_obs_f64(double)` and its `f32`
  twin print the exact bits, plus `dt_obs_bits(unsigned long)` after a
  `memcpy`. Exact equality applies except for NaN results of
  arithmetic, sqrt and conversions, where the harness checks membership:
  the result is a quiet NaN. (The NaN of `0.0/0.0` is not unique
  either: GCC folds static data to `+NaN` but computes `-NaN` at run
  time; section 13.) Results computed from signalling-NaN operands are
  excluded from comparison. Copies, `-x` and `fabs` of a known NaN are
  compared exactly.
- **References:**
  - `gcc -O0` and `-O2`, with `-std=c11 -ffp-contract=off
    -fexcess-precision=standard -fno-fast-math` (SSE2 is the x86-64
    default);
  - the frontend interpreter, once repinned after #41.

  The interpreter's x86-deterministic NaNs are one member of the
  permitted set.
- **Corpora:**
  - c-testsuite's floating-point programs;
  - `lean-c-frontend`'s float programs (`tests/emitc/progs`);
  - Csmith with its floating-point option once the slice lands, with
    the same membership comparison.

**ABI interop** (`tests/abi`; PLAN.md, *Testing* 2). `gen_abi.py`
gains `float`/`double` parameters and results, and float callbacks.
- **Signatures:** INTEGER and SSE arguments are interleaved in random
  order, up to 6 + 8. All-SSE signatures with exactly 8 SSE arguments
  are included. When stack arguments arrive, 9 or more SSE arguments,
  and an exhausted SSE bank with INTEGER registers left.
- **`abi_clobber` and `probe.c`:**
  - put garbage in bits 32–127 (`float`) or 64–127 (`double`) of every
    SSE argument register, and in all of `%xmm8`–`%xmm15`, before each
    call. This catches a callee that reads the upper bits;
  - return `float` results with garbage above bit 31 of `%xmm0`. This
    catches a caller that skips the `movd` normalisation;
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
- floating division by zero: Cerberus reports UB045a, while we follow
  F.3 under `__STDC_IEC_559__`;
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
- `-x` against `0 - x` at `+0`.

Mutation blocks (appended at the end of `mutation_check.py`), each
killed by a named test:
- the range bound of float→`int` off by one;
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
   entry for Kraken's SSE is stale.
2. **Kraken's packed `addps`/`subps` still compute with Lean's native
   `Float32`** (`sseBinOp`, `Kraken/X64/Semantics.lean`), whose logical
   model has one NaN. The scalar forms use `lean-hardware-float`. The
   compiler never selects the packed forms, but the decoder can produce
   them from bytes, and their semantics rests on an opaque native type
   (request R2).
3. **Kraken has no MXCSR**, and `X64/SysV.lean` says "TODO: vector
   arguments and results, and the callee-saved control bits of MXCSR
   and the x87 control word". The compiler's own lifting covers vector
   arguments (section 8), and MXCSR becomes a trust assumption
   (section 3).
4. **The frontend ignores `#pragma STDC FENV_ACCESS ON`** (section 3;
   R5).
5. **The frontend predefines `__STDC_IEC_559__` 1** (`Predefined.lean`)
   while PROFILE.md keeps ordinary C's undefined float→integer overflow
   (F8). Strictly, F.4 then says the result is unspecified with
   "invalid" raised, rather than undefined. The frontend interpreter
   reports UB (`float-to-int-overflow`, `Interp/Eval.lean`), and so does
   Cerberus (UB017). So all three agree, but the choice is a
   restriction against Annex F and must be listed as one (Q1).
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
   `double`** except 128-bit integer conversions (R4). The C view,
   `Permitted` with its evaluation and congruence theorems, the
   comparison-flag theory, the truncation theorems and the consumer
   sequences are all at `6e4f0bc5`, the commit Kraken pins.

## 14. Cross-repository requests (not filed)

Each is written to be filed as an issue, with the label `cross-repo`.
The repository and title come first. No existing issue duplicates them:
the open and closed issues of the three repositories were checked on
2026-12-14.

**R1, to `kim-em/lean-verified-asm` (owner of the Kraken fork).**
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

**R2, to `kim-em/lean-verified-asm` (Kraken fork).**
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
> records this as a trust assumption.
>
> **What:** `Kraken/X64/SysV.lean` has the TODO "the callee-saved
> control bits of MXCSR and the x87 control word". Kraken has no MXCSR,
> and its scalar SSE semantics are the default-environment functions of
> `lean-hardware-float`. Please document, next to `SysV.Call`/`Ret` and
> in `docs/KRAKEN.md`, that the scalar SSE semantics are exact only when
> the MXCSR control bits are `0x1F80`'s, and that `Call`/`Ret` assume
> foreign code keeps them (psABI §3.2.1). If MXCSR is ever modelled, add
> a control-bits field to `MachineData` that is preserved by `Ret`. The
> core would then cite your statement instead of its own assumption.
>
> This is AI-generated (Claude Code).

**R4, to `kim-em/lean-hardware-float`.**
Title: `[from lean-verified-c-compiler] C view: conversions between 128-bit integers and binary32/binary64`

> **From:** `lean-verified-c-compiler`. This blocks `__int128 ↔
> float/double` conversions in its floats slice (milestone 4). They are
> rejected until then. The rest of the slice is not blocked.
>
> **What I need**, in `X86Float.C.Double`/`Single` (and the `F32`/`F64`
> API, if natural):
> - `ofInt128 (n : BitVec 128) : T` and `ofUInt128 (n : BitVec 128) : T`,
>   correctly rounded to nearest even. For binary32 the unsigned
>   values above `FLT_MAX` round to `+∞` (Annex F). Say whether you
>   consider that range undefined in ordinary C (C11 6.3.1.4p2), since
>   the core must decide whether it is UB;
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

**R5, to `kim-em/lean-c-frontend`.**
Title: `[from lean-verified-c-compiler] Reject (or record) #pragma STDC FENV_ACCESS ON`

> **From:** `lean-verified-c-compiler`. The floats slice of its
> milestone 4 can proceed with a trust assumption until this lands.
>
> **What:** `elabPragma` (`CFrontend/Elab/Types.lean`) accepts every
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

**R6, to `kim-em/lean-hardware-float`.**
Title: `[from lean-verified-c-compiler] Confirm the floating-point entries of the shared target profile (docs/PROFILE.md v0)`

> **From:** `lean-verified-c-compiler`. It needs these agreed before
> the floats slice of its milestone 4 is reviewed.
>
> **What:** PLAN.md (*Shared decisions*) makes you the owner of three
> entries, proposed in our `docs/PROFILE.md` (version 0): the C
> dialect, MXCSR, and NaN results. Please confirm or correct each,
> wording included:
> 1. **C dialect:** `FLT_EVAL_METHOD == 0`; `float` binary32, `double`
>    binary64, in SSE at their own precision; no x87 for them;
>    `FP_CONTRACT` off; `FENV_ACCESS` not supported.
> 2. **MXCSR:** the control bits are the default (`0x1F80`) at every
>    point of every covered execution, and the status flags are
>    unobservable.
> 3. **NaN results:** each producing operation may yield exactly the
>    bit patterns your C view's `Permitted` predicates allow, and loads,
>    stores, copies, `memcpy`, `signbit`, `-x`, `fabs`, `copysign` and
>    the ABI preserve them.
>
> Also confirm one reading we rely on: a signalling-NaN operand permits
> any result (C11 F.2.1), and that is not undefined behaviour.
>
> This is AI-generated (Claude Code).

Also, not a new issue: comment on **kim-em/lean-verified-asm#6** (ours,
still open) that scalar SSE is on its `main` at `5f42cf0`, and ask for
it to be closed.

## 15. Open questions for the human

- **Q1. Float→integer out of range: UB (6.3.1.4p1) or F.4's
  unspecified value?** The frontend predefines `__STDC_IEC_559__` 1,
  so F.4 strictly governs, and it makes the conversion unspecified, not
  undefined. PROFILE.md proposes UB. **Recommendation: keep UB**, and
  list it under *Restrictions* in `docs/C-SEMANTICS.md` with both
  citations:
  - the frontend interpreter already reports it as UB, so its soundness
    proof needs no change;
  - Cerberus agrees (UB017);
  - GCC's optimiser treats it as UB;
  - the alternative is cheap for the baseline compiler (every selected
    sequence yields some value), but it is a profile change across
    two repositories, and it buys little.
- **Q2. Unsigned 64-bit conversions: reuse `lean-verified-asm`'s proved
  `Builtin` blocks, or port the sequences?** Recommendation: port, and
  prove them against `X86Float.Consumer` (section 9).
- **Q3. Repin order.** The slice needs `lean-verified-asm` at `e539766`
  or later (Kraken `00992c82d`, `lean-hardware-float` `6e4f0bc5`), and
  the frontend after #41. Recommendation: one repin PR for the asm and
  Kraken pins first, which is independent of #41 and also unblocks the
  shared classifier for the ABI slice. Then a frontend repin when #41
  merges.

## 16. Order of work

1. Repin `lean-verified-asm` and Kraken (Q3), then the frontend after
   #41. Update `STATUS.md`.
2. C semantics: values, chunk, rules, conversions, tests and mutations.
   This is TRUSTED and needs review.
3. Target lifting: `AbiVal.sse`, `AbiSlot`, the xmm argument and result
   registers, and `docs/TRUST.md`. This is TRUSTED, and the goldens
   change.
4. IR types, `Expr`, `Instr`, `lower` and its proof.
5. The bridge's chunk cases.
6. `Mx`, `select` and `emit`, with the sequences, the stepping lemmas
   (R1, or local ones) and `classify_scalar_agrees`.
7. Difftest and ABI generators, the Cerberus probes, and the exit
   criteria (a number of seeds with zero disagreements, all four ABI
   combinations green).
