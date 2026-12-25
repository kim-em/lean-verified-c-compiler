# Target profile

**Version 0 (proposed).** One versioned target profile, shared by the four
repositories (PLAN.md, *Shared decisions*). Each decision has a single
owning repository; the owner's documentation is authoritative, and this file
records what this compiler relies on. Version 0 is this repository's
proposal. Each entry becomes *agreed* when its owner confirms it, through
the cross-repository issue named in the entry. A change to an agreed entry
bumps the profile version.

Target: x86-64 Linux, System V AMD64 psABI, ELF, LP64, little-endian.

## Floating point

| Decision | Owner | Proposal | State |
|---|---|---|---|
| C floating-point dialect | `lean-hardware-float` | `FLT_EVAL_METHOD == 0`; `float` is IEEE binary32 and `double` binary64, evaluated in SSE at their own precision; no x87 for `float`/`double`; `FP_CONTRACT` off (no fused multiply–add unless written as `fma`); `#pragma STDC FENV_ACCESS` not supported. No claim of Annex F conformance: the policy is that `__STDC_IEC_559__` (C11 F.1; `__STDC_IEC_60559_BFP__` in C23) is not predefined (with GCC on glibc it comes from `<stdc-predef.h>` and follows `__GCC_IEC_559`, so the `__GCC_IEC_559*` macros are to be 0). Both preprocessing paths follow it by default: the driver selects lean-c-frontend's profile without Annex F, and passes the host preprocessor `__GCC_IEC_559*` 0 (docs/C-SEMANTICS.md, *Floating point*) | agreed (lean-hardware-float#47) |
| MXCSR | `lean-hardware-float` | the **control** bits are at their default (round to nearest, all exceptions masked, FTZ and DAZ off; `0x1F80` with the status flags clear) at every point where compiled code has control; compiled code never changes a control bit, and foreign code that changes one must restore it before control returns. The sticky **status** flags change freely (an inexact operation sets PE) and are never observable | agreed (lean-hardware-float#47) |
| NaN results | `lean-hardware-float` | each producing operation may yield exactly the bit patterns `lean-hardware-float`'s C view allows for it (its `Permitted` predicates are the contract); an arithmetic operation (`+ - * /`) or a conversion between the formats with a signalling-NaN operand may yield any result, which is not undefined behaviour (C11 F.2.1, the library's reading; comparisons, truth values, `-x`, `fabs`, `copysign` and same-format conversions stay exact, and a conversion to an integer type other than `_Bool` is undefined as for any NaN, while `(_Bool)NaN` is 1, C11 6.3.1.2); loads, stores, copies, `memcpy`, conversions to the same format, and passing through the ABI preserve every bit, signalling NaNs included; unary minus, `fabs` and `copysign` change only the sign bit (the payload and the quiet bit kept, so a signalling NaN stays signalling), and `signbit` reads it (an integer, not a floating encoding) | agreed (lean-hardware-float#47) |
| Out-of-range float→integer conversion | `lean-verified-c-compiler` | ordinary C: undefined behaviour (C11 6.3.1.4p1), not Annex F's unspecified value with FE_INVALID; the Annex F behaviour is available only through builtins whose semantics say so (`C.fltToInt` is `none`, as the library's `toInt?`) | agreed (lean-hardware-float#47) |
| Floating point at external calls | `lean-verified-c-compiler` (with `lean-verified-asm` for the ABI facts) | MXCSR control bits and the x87 control word are preserved across calls (psABI: callee-saved); status flags are not observable; at every transfer of control into compiled code (process entry, a return from foreign code, a callback) the MXCSR control bits and the x87 control word are at their defaults; this is a premise on concrete executions, not a contract restriction, and an execution that violates it (for example a callback entered with a changed rounding mode) is outside the theorems rather than `envBad` | proposed |

## Atomics and TLS

| Decision | Owner | Proposal | State |
|---|---|---|---|
| Lock-free sizes and alignment | `lean-verified-asm` | 1, 2, 4 and 8 bytes lock-free when naturally aligned; 16 bytes lock-free only with `CX16`, which the baseline target does not assume, so 16-byte atomics use the helper ABI | proposed |
| Atomic types and lock-freedom macros | `lean-verified-c-compiler` (through lean-c-frontend's `Target`) | `_Atomic T` has `T`'s size, and alignment equal to its size for sizes 1, 2, 4, 8 and 16, else `T`'s (GCC: `_Atomic __int128` aligned to 16, `_Atomic struct { char c[3]; }` to 1), except that an atomic structure or union type formed while its base is incomplete keeps the base's alignment, also when written again after the completion (GCC and the pinned frontend: `struct S; typedef _Atomic struct S A; struct S { int a, b; };` gives `A` and `_Atomic struct S` size 8 and alignment 4, so not lock-free under the alignment condition above); every `__GCC_ATOMIC_*_LOCK_FREE` macro GCC defines (`BOOL`, `CHAR`, `CHAR16_T`, `CHAR32_T`, `WCHAR_T`, `SHORT`, `INT`, `LONG`, `LLONG`, `POINTER`; none for `__int128`) is 2, `__GCC_ATOMIC_TEST_AND_SET_TRUEVAL` 1, `__atomic_always_lock_free(n, 0)` 1 exactly for n in 1, 2, 4, 8, following the lock-free sizes above; a constant memory order that the operation does not allow (C11 7.17.7) is rejected at compile time; with a non-constant one the pinned frontend makes a `libatomic` call for a load, store, exchange or compare-exchange (its policy: GCC inlines these on a lock-free object as `seq_cst`), and the operation is `seq_cst` for a fetch of a lock-free object, a flag operation (`__atomic_test_and_set`, `__atomic_clear`) or a fence, as GCC does (docs/C-SEMANTICS.md, *Atomics*) | proposed |
| CPU features | `lean-verified-asm` | baseline x86-64 (SSE2); further features (`CX16`, `POPCNT`, `LZCNT`, `BMI1/2`, `SSE4.2`) only by explicit option | proposed |
| Non-lock-free atomics | `lean-verified-asm` | calls to the `libatomic` entry points (`__atomic_load`, `__atomic_store`, `__atomic_exchange`, `__atomic_compare_exchange` and the sized variants) with GCC's argument conventions | proposed |
| TLS access models | `lean-verified-asm` | executables (non-PIC, PIE): local-exec for definitions in the executable, initial-exec otherwise; shared libraries (`-fpic`): general-dynamic, local-dynamic for internal-linkage symbols; TLS descriptors not used | proposed |

## ABI and stack

| Decision | Owner | Proposal | State |
|---|---|---|---|
| Argument classifier | `lean-verified-asm` | one shared classifier, implementing psABI 3.2.3, used by this compiler for every call, definition and `va_arg` | proposed |
| Red zone | `lean-verified-asm` | the 128-byte red zone may be used by leaf frames | proposed |
| Frame layout | `lean-verified-asm` | one declarative frame-layout contract shared by the core and the asm library's frame blocks | proposed |
| VLA stack marks | `lean-verified-asm` (semantics in this repository) | entering a VLA's scope saves a stack mark; leaving it restores the mark, except that the restoration must not release a live `alloca` allocation made after the mark (the `alloca` row; docs/design/HARDENING.md) | proposed |
| `alloca` | `lean-verified-asm` (semantics in this repository) | storage lives until the function returns; an `alloca` made after a VLA mark survives leaving that VLA's scope, so restoring a VLA mark does not release later `alloca` storage | proposed |

## Data model

`char` is signed, 8 bits; `short` 16, `int` 32, `long` and pointers 64,
`long long` 64; `_Bool` 1 byte, whose only values are 0 and 1, every
other byte being a trap (non-value) representation of `_Bool` (System V
AMD64 ABI §3.1.2; C17 6.2.5p2, 6.2.6.1p2 for the implementation-defined
representation, 6.2.6.1p5 for a non-value one; the model's
`Chunk.bool` has no decode for them, docs/C-SEMANTICS.md, *Bytes and the
uninitialised-read rule*); `float` binary32, `double` binary64; `long
double` values are not supported (refused by the verified intake; the
pinned frontend elaborates them). Layouts come
from the frontend's composite table and are never recomputed here.

## Integers

| Decision | Owner | Proposal | State |
|---|---|---|---|
| Out-of-range conversion to a signed integer type (C17 6.3.1.3p3) | `lean-verified-c-compiler` | reduction modulo `2^N` into the type's range, no signal (GCC's choice); `convInt` | proposed |
| Right shift of a negative value (6.5.7p5) | `lean-verified-c-compiler` | arithmetic (floor division by `2^n`), as GCC | proposed |
| Bit-fields: signedness of a plain `int` bit-field (C17 6.7.2p5) | `lean-c-frontend` | signed, as GCC (`BitFieldLayout.signed`); docs/C-SEMANTICS.md, *Bit-fields* | proposed |
| Bit-fields: allowed types (6.7.2.1p5) and allocation (6.7.2.1p11) | `lean-c-frontend` | every integer type, `_Bool` and the enumerated types, as GCC (the semantics covers integer types and `_Bool`; an enumerated bit-field is stuck); allocated in units of the declared type under the System V x86-64 rules, from the least significant bit, a field not crossing a unit of its type in an unpacked structure, and a zero-width bit-field moving the next member, bit-field or not, to the next boundary of its declared type, as GCC (a packed bit-field, in a packed structure or with its own `packed` attribute, is placed at the next bit after any explicit alignment and may cross a unit; the intake refuses packed structures, but accepts a packed bit-field member of an unpacked structure); the layout is the frontend's (`BitFieldLayout`) | proposed |
| Bit-fields: an out-of-range value stored to a signed bit-field (6.3.1.3p3) | `lean-verified-c-compiler` | reduction modulo `2^width` into the field's range, as for other signed types (GCC's choice); `bfWrap` | proposed |
| Narrow (`char`, `short`, their signed and unsigned forms) arguments | `lean-verified-asm` (classifier) | the caller extends each to 32 bits (sign- or zero-, by the type), as GCC and Clang do; the callee does not rely on any bit above the type's width (psABI 3.2.3 leaves them unspecified), so it re-extends each on entry | proposed |
| Narrow results | `lean-verified-asm` (classifier) | only the bits of the result type's width are guaranteed (psABI 3.2.3 leaves the others unspecified; the theorems observe a result at its type's width, `AbiVal`). The code `lean-cc` emits returns the value zero-extended from its width (a `signed char` −1 comes back as `0x000000ff` in `eax`), and GCC may leave any bits there (it can return `signed char f(int x) { return x; }` as a copy of `edi`); neither extends to 32 bits by the type. A caller compiled by `lean-cc` does not rely on the bits above the width and extends the result itself; a caller that relies on a sign or zero extension to 32 bits (Clang's) may misread a narrow result of either | proposed |
| `_Bool` arguments and results | `lean-verified-asm` (classifier) | bit 0 is the value and bits 1 to 7 are zero (psABI 3.2.3); the bits above 7 are unspecified, as for `unsigned char`. `lean-cc` passes a `_Bool` argument as 0 or 1 zero-extended to 32 bits (as GCC does) and returns a `_Bool` result as 0 or 1 zero-extended from 8 bits; it reads only the low byte of a `_Bool` result. A `_Bool` argument or result from the environment whose low byte is not 0 or 1 is a contract violation (`OfAbi.bool`, `Beh.envBad`). Definitions with a `_Bool` parameter are outside the intake (docs/design/SLICES.md), so `lean-cc` never receives a `_Bool` argument | proposed |

`tests/abi/narrow/` checks the two narrow rows and the `_Bool` row
against gcc: narrow arguments with garbage above their width, narrow and
`_Bool` results with garbage above theirs, and the unit's outgoing
narrow and `_Bool` arguments, which foreign callees (`ext.S`) check are
extended to 32 bits by their type (a `_Bool` as 0 or 1).

## Structures and unions

| Decision | Owner | Proposal | State |
|---|---|---|---|
| Layout of structures and unions | `lean-c-frontend` (composite table) | System V AMD64 (psABI 3.1.2): members at increasing offsets, each aligned to its type's alignment, the size rounded up to the alignment; a union's members at offset 0; computed once by the frontend, never recomputed here | proposed |
| Padding bytes | `lean-verified-c-compiler` | a member store writes the member's bytes only, so the padding keeps its bytes: an implementation choice, since 6.2.6.1p6 leaves the padding's values unspecified after such a store; the padding of a static object, and a union's bytes beyond its initialised member, start as zero, and an initialised automatic structure or union, or array of them, is zeroed whole before its initialiser's steps (`Step.initAgg`), so its padding starts as zero too | proposed |
| Union type punning (6.5.2.3p3, footnote 97) | `lean-verified-c-compiler` | defined: a member read reinterprets the bytes last stored; effective types (6.5p7) are not enforced, and the compiler does no type-based alias analysis | proposed |
| Alignment of a structure or union object | `lean-verified-c-compiler` | its table entry's (at most 16); an array of them of at least 16 bytes, global or automatic, 16 if that is more (psABI 3.1.2, as the frontend gives a global array). Any other alignment, an `_Alignas` of a structure or union object or of a member included (a member must be placed at its type's own alignment, `Slice.memberOk`), is outside the intake | proposed |
| Structures and unions by value at calls (psABI 3.2.3) | `lean-verified-asm` (classifier, `X86Asm.Call.classify`) | not yet in the intake: INTEGER-class aggregates of at most 16 bytes, then MEMORY class with the hidden pointer, are the next steps; mixed SSE classes come with the floats slice | proposed |

## Volatile

| Decision | Owner | Proposal | State |
|---|---|---|---|
| What constitutes an access to a volatile object (C17 6.7.3p8, N2176; N1570's 6.7.3p7) | `lean-verified-c-compiler` | one access of the object's full width per lvalue conversion of a volatile-qualified scalar lvalue and per simple assignment to one, each an event with its address, width and value (`C.VolStep`, docs/C-SEMANTICS.md, *Volatile accesses*); a discarded volatile lvalue (`v;`, `(void)v;`) is read, as GCC reads it (the frontend gives it an lvalue conversion); the event's value is an integer's bits, a floating value's bit pattern or a pointer's address, which the event does not expose; initialising a volatile automatic scalar or array of scalars, including binding a volatile parameter, is a volatile write of each scalar, in initialiser list order (an initialiser with a designator is refused there on the source path, `Driver/VolInit.lean`, which an AST given to `--compile-frozen` does not go through: GCC 11 at `-O0` can change the order, width and number of the writes of a designated volatile initialisation, as in its one 8-byte store for `volatile int a[2] = { [1] = 2, [0] = 1 };` where the model has two 4-byte writes; GCC 11.5 makes one 8-byte store for the undesignated `{1, 2}` as well, so the access width differs from the model's there too; and what a volatile access is, is implementation-defined, C17 6.7.3p8); in a volatile automatic structure or union object's initialisation, a write into the object makes an event for a scalar subobject whose own type is volatile and for one volatile only through the enclosing object, its inherited qualifier (`C.inheritVol`, `C.volAbove`; `C.Step.initVol`, `C.Step.initZeroVol`: `volatile struct S s = {1};` with `struct S { int x; }` writes `x` by a volatile write, docs/C-SEMANTICS.md, *Volatile accesses*), except a complex or `nullptr_t` subobject, which keeps its plain write, and a structure or union zeroed whole by one plain write (`C.Step.initZero`, issue #1498); the initialiser's own volatile reads are events as anywhere; the initialisation of a static volatile object is not an event (its bytes are in the startup memory, before the trace starts); a volatile read returns the object's bytes in the modelled memory (the last value the units or the environment's modelled writes stored, with a pointer's provenance): changes outside the modelled steps (memory-mapped devices updated asynchronously, other threads, signal handlers) are outside the model for now (docs/TRUST.md). a compound assignment or `++`/`--` of a volatile integer lvalue with an integer computation type, or `+=`, `-=`, `++` and `--` on a volatile pointer lvalue (pointer arithmetic: `p += 2`, `p++` on `int *volatile p`), is one read and then one write of the object's full width, two events in that order (`C.VolRMW`, as GCC loads, computes in a register and stores), the read made after the right operand's evaluation (the order GCC makes; C17 leaves them unsequenced); a compound assignment and a prefix `++`/`--` yield the stored value, not read again (GCC does not read it again), and a postfix `++`/`--` the value read, with no second read; one with a floating computation type (`v *= 1.5` on a volatile `int`) is not yet covered | proposed |
