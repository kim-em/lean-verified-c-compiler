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
`int main(void)`. `nauty` reads glibc's `stdout` (nauty.c:393, its fallback for a
null `outfile`), so the object is modelled (`stdoutModelled`: `putchar` gets
`Libc.putcharS`, the startup `Libc.hostedTopS`), and the start-up is the plain
hosted one (`Common.Startup.plain`): its call of `main` performs no store at all,
not even of a byte's own value (`Libc.noEntryWrite`; the loader's relocations are
not such stores), so
nauty's external objects (`dispatch_graph`, `bit`, `bytecount`, `leftbit`,
`nauty_kill_request`, ...) hold their initial values when `main` starts.

nauty's other library calls are not listed: `alloc_error`'s `fprintf` to `stderr`
and `exit`, after a `malloc` that returns a null pointer; the `fprintf` and `exit`
of `nauty`'s checks of its arguments and of the dispatch vector (`naugraph_check`),
which pass for this driver's arguments and `dispatch_graph`'s initial value; and
`DYNALLOC1`'s `free` of an array it grows. `malloc`'s contract has memory enough (a request of a
positive size returns a block; `Libc.malloc`), and the driver calls `densenauty`
twice on graphs of the same size, so no array grows. `Common.CallsOK` covers only
the calls an execution makes, so the theorems show that no execution makes these.
-/

namespace TrackerTheorems.NautyCanon

/-- **The world**: `putchar` and `malloc`, with their contracts; no `stdin`;
`stdout` modelled; a hosted program's caller, calling in at `main` only and storing
to no object of the program. -/
def world : Common.World := { libc := [.putchar, .malloc], stdoutModelled := true, startup := .plain }

end TrackerTheorems.NautyCanon
