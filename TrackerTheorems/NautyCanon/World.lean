/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common

/-!
# nauty-canon16's world (TRUSTED)

The library functions its sample theorems install: `putchar`, which the driver
writes with, and `malloc`, which nauty allocates its work arrays with (`MAXN` 0:
`DYNALLOC1`, nauty.h). There is no `stdin`, and the program is started at
`int main(void)`.

nauty's other library calls are not listed: `alloc_error`'s `fprintf` to `stderr`
and `exit`, after a `malloc` that returns a null pointer, and `DYNALLOC1`'s `free`
of an array it grows. `malloc`'s contract has memory enough (a request of a
positive size returns a block; `Libc.malloc`), and the driver calls `densenauty`
twice on graphs of the same size, so no array grows. `Common.CallsOK` covers only
the calls an execution makes, so the theorems show that no execution makes these.
-/

namespace TrackerTheorems.NautyCanon

/-- **The world**: `putchar` and `malloc`, with their contracts; no `stdin`; a
hosted program's caller, calling in at `main` only. -/
def world : Common.World := { libc := [.putchar, .malloc] }

end TrackerTheorems.NautyCanon
