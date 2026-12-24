/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc
import VerifiedCCSpec.C.Libc.Stdio
import VerifiedCCSpec.C.Libc.Alloc
import VerifiedCCSpec.C.Libc.Library
import VerifiedCCSpec.C.Libc.Glibc.Headers

/-!
# The glibc contract library

The contract library (`Libc.Library`) of the pinned glibc (glibc 2.34 on
x86-64 Linux, decision 43): its header unit is `<stdio.h>`, `<stdlib.h>`
and `<string.h>` as the pinned frontend elaborates them from the host's
headers, hashed (decision 64; `Glibc.header`,
`VerifiedCCSpec/C/Libc/Glibc/Headers.lean`, which
`scripts/libc/headers.py` writes and checks). Each entry's type is
checked against that unit's declaration (`Library.check`; the `libc` area
of `tests/run.sh` checks `glibc.check` with `decide`).

Its entries:

* `putchar`, the contract `Libc.putchar` (`VerifiedCCSpec/C/Libc.lean`),
  whose type `int putchar(int)` names no structure type.
* `malloc` and `free`, the contracts `Libc.malloc` and `Libc.free`
  (`VerifiedCCSpec/C/Libc/Alloc.lean`), whose types `void *malloc(size_t)`
  and `void free(void *)` name no structure type. What C17 asks of
  their calls (7.22.3.3p2, 7.22.3.4) the contracts check themselves
  (`free`'s provenance and liveness check is its `pre`), so, unlike the
  stdio functions below, they need no per-call condition outside the
  contract (no `CallsOK` clause). They rely on the runtime premises
  their module states (memory enough, `malloc(0)` returning null, the
  allocator's state and `errno` outside modelled memory, foreign code
  and signals), and `free`'s check relies on `malloc`'s contract being
  the one installed for every call of `malloc` (`mallocLive` reads the
  blocks of `malloc`'s responses off the trace).
The stdio functions `printf`, `puts` and `fputs` are not entries.
Their contracts (`VerifiedCCSpec/C/Libc/Stdio.lean`) judge the bytes a
call passes but not the types of its arguments, the volatility of its
strings or the length of what `printf` renders, which C17 asks of the
caller (7.21.6.1p8-9, 6.7.3p7); they are sound only with those
conditions, which the tracker's sample theorems state of every call
(`TrackerTheorems/Statements.lean`, `CallsOK`). An entry would let
`Libc.build` install them without the conditions. And `fputs`'s
contract, `Libc.fputs so`, takes the address `so` of the object
`stdout`, which an entry's contract cannot. Their types
(`printfEntry`, `putsEntry`, `fputsEntry`) are checked against the
header like an entry's, and `fputs`'s is rebased like one
(`Library.rebase`); the tracker's sample theorems install the contracts
themselves (docs/design/TRACKER-THEOREMS.md section 3.1).

The further entries of #238 (`calloc`, `memset`, `strlen`, `exit`) are
added by the PRs that state them; PLAN.md's milestone 14 (*Contract
libraries*) lists the glibc library they complete.
docs/design/TRACKER-THEOREMS.md section 4.8 discusses `memset` and
`strlen`, and section 4.7 names `calloc` only as an origin of blocks
`free` refuses; `exit` is so far the hosted caller's top-level response
(`Libc.hostedTop`).
-/

namespace VerifiedCC.C.Libc.Glibc

open LeanCFrontend LeanCFrontend.Ast

/-- **The glibc contract library** (module documentation). -/
def lib : Library where
  header := header
  entries := [{ sym := "putchar", ty := putcharTy, contract := { Libc.putchar with type := none } },
    { sym := "malloc", ty := mallocTy, contract := { Libc.malloc with type := none } },
    { sym := "free", ty := freeTy, contract := { Libc.free with type := none } }]

/-- **`printf`'s type as an entry** (module documentation): no contract. -/
def printfEntry : Entry := { sym := "printf", ty := printfTy, contract := {} }

/-- **`puts`'s type as an entry** (module documentation): no contract. -/
def putsEntry : Entry := { sym := "puts", ty := putsTy, contract := {} }

/-- glibc's `struct _IO_FILE`, `FILE`, as the header's table numbers it. -/
def ioFile : Nat := 6

/-- `fputs`'s type, `int fputs(const char *restrict, FILE *restrict)`
(C17 7.21.7.4p1), in the library's table: `FILE` is `struct _IO_FILE`,
entry `ioFile`. The parameters' own `restrict` is not part of the
function type (6.7.6.3p15). -/
def fputsTy : FunType :=
  .mk (.mk (.int .int) {} none) [.mk (.pointer (.mk (.int .char) { const := true } none)) {} none,
    .mk (.pointer (.mk (.composite ioFile) {} (some "FILE"))) {} none] false true

/-- The type of glibc's object `stdout` (`FILE *stdout;`, with external linkage and no definition, in its
`<stdio.h>`; C17 7.21.1p3 gives the expression `stdout` the type
`FILE *`), in the library's table. -/
def stdoutTy : CType := .pointer (.mk (.composite ioFile) {} (some "FILE"))

/-- **`fputs`'s type as an entry** (module documentation): rebased into a
home unit's tables with `Library.rebase`, its contract given where it is
installed. -/
def fputsEntry : Entry := { sym := "fputs", ty := fputsTy, contract := {} }

end VerifiedCC.C.Libc.Glibc
