/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc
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

The further entries of #238 (`malloc`, `calloc`, `free`, `memset`,
`strlen`, `exit`, and the stdio functions; docs/design/TRACKER-THEOREMS.md
sections 4.2 to 4.8) are added by the PRs that state them.
-/

namespace VerifiedCC.C.Libc.Glibc

/-- **The glibc contract library** (module documentation). -/
def lib : Library where
  header := header
  entries := [{ sym := "putchar", ty := putcharTy, contract := { Libc.putchar with type := none } }]

end VerifiedCC.C.Libc.Glibc
