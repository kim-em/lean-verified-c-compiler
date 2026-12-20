/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env

/-!
# Contracts of the C library and of a hosted program's caller

Contracts in the format of `C.Contract` and `C.EnvSpec.topLevel`
(`VerifiedCCSpec/C/Env.lean`), for the environment of a whole program
(docs/C-SEMANTICS.md, *External contracts*). The main theorems mention
none of them: they quantify over every environment `E`. The tracker's
sample theorems (docs/TRACKER.md, *Theorems*) are stated in an
environment with these, so a reader of those theorems trusts these
definitions as part of their statements.

* `putchar`, C17 7.21.7.8 (with `putc`, 7.21.7.7, and `fputc`, 7.21.7.3;
  C99 7.19.7.9, 7.19.7.8, 7.19.7.3, the same for both editions).
* `hostedTop`, the top-level caller of a hosted program: the startup that
  calls `main` once (C17 5.1.2.2.1) and the `exit` that returning from it
  is (5.1.2.2.3, 7.22.4.4).
-/

namespace VerifiedCC.C.Libc

/-- No operation of `ops` is a read (`EnvOp.read`): of the units' memory,
or of the environment's own allocations, which a read lists too. The
top-level caller's responses make none (`hostedTop`), so none has a
read's placement failure (`EnvPlaceFail`; an allocation over a placed
block whose lifetime overlaps the new one's is still a violation,
`EnvBadOps.allocBad`: a freed block's address may be reused). -/
def NoReads (ops : List EnvOp) : Prop := ∀ op ∈ ops, ∀ a v, op ≠ .read a v

/-- `EOF` (C17 7.21.1p3: a negative `int`), `-1` with glibc. -/
def eof : BitVec 32 := -1

/-- `putchar`'s type, `int putchar(int)` (C17 7.21.7.8p1), in unit 0
(it names no structure type, so the unit is immaterial). -/
def putcharTy : LeanCFrontend.Ast.FunType :=
  .mk (.mk (.int .int) {} none) [.mk (.int .int) {} none] false true

/-- **`putchar`'s contract** (C17 7.21.7.8p2, 7.21.7.3p2, p3:
`putchar(c)` writes `c` converted to `unsigned char` to the stream
`stdout` and returns it; on a write error it returns `EOF`): for an
`int` argument `c` (`AbiVal.mk 32 c`, `int` on x86-64 Linux), the call
returns, and either it wrote the byte (`EnvOp.output 1`) and returns it
as an `unsigned char` converted to `int`, or it returns `EOF` after
writing that byte or nothing (whether the byte went out before the error
is not said, 7.21.7.3p3). No other response is allowed: no operation on
the units' memory, no callback, no termination, no operation before the
return (`envStep`), and it does not compute for ever (`diverge`, which
the semantics does not check).

*What the output operation stands for.* `EnvOp.output 1 v` here is the
byte `v` written to the stream `stdout` (file descriptor 1 standing for
it), which is what `putchar` does in C (7.21.7.3p2): not its
transmission to the host file, which the stream's buffering may delay
to a later call, to a flush, or to `exit` (7.21.3p3, 7.22.4.4p4). So a
buffered C library, glibc's with `stdout` a pipe or a file, keeps this
contract with the byte listed at the call that wrote it to the stream,
not at the `write` system call that later transmits it. So the output
operations of `putchar`'s responses record, call by call, the bytes each
call wrote to the stream: not what reaches the file, which a later write
error may lose with the stream's buffer (glibc's `putchar('\n')` failing
with `EPIPE` drops an `A` an earlier call wrote and returned).
That the environment's listed operations are its
real ones is assumed (docs/TRUST.md, the environment's operations); this
reading is of `putchar`'s responses only. An output to descriptor 1 in
another response (the startup's, or `exit`'s) is the environment's own
write, and says nothing of the stream.

*Premises on `stdout` and the process.* The precondition is `True`:
every `int` argument is valid, with `stdout` open and of byte or no
orientation, as at program startup (7.21.3p7, 7.21.2p4), and its buffer
the library's own storage, not memory the operations model. A buffer
`setvbuf` supplied is excluded: with a non-null `buf`, `setvbuf(stdout,
buf, mode, size)` lets the library use the array `buf` points to
instead of a buffer it allocates (7.21.5.6p2, defined C17), and when
that array is the program's (a unit's object) or one the environment
announced, `putchar` writes it, so the call's writes would be
operations on modeled memory, which the contract does not allow: such a
program is outside the contract, and the guarantee ends at that call.
And the call returns: a
signal that ends the process during the call (`SIGPIPE`, at its default
action, writing to a pipe whose reader has closed; 7.14) is outside the
contract, and the guarantee ends there. A program that closes `stdout`,
makes it wide-oriented or gives it a buffer first (`fclose`, `fwide`,
`setvbuf`, through calls to the environment this contract does not
cover) is outside it; the programs it is used with call no other
function of the library.

*Foreign code inside the library's startup, `putchar` and `exit`.*
Code that is not the library's may run inside the hosted startup and
`exit` (a constructor, an `atexit` handler, a signal handler), and the
contracts hold, provided it
1. reads no modeled memory (lists no `EnvOp.read`: `NoReads`, which
   `hostedTop` asks of the operations of both its responses);
2. enters no unit (calls no function of the units: `hostedTop` allows
   one call in, with the empty trace, and no other after it);
3. changes neither the exit value nor how the process ends
   (`hostedTop`'s `.exit` response carries `main`'s value, and it
   allows no `.abort` and no `exit` before `main` returns: an `atexit`
   handler's `_Exit(7)`, 7.22.4.5p2, or `abort()`, 7.22.4.1p2, is
   outside the contract, and the guarantee ends there).
An `atexit` handler that, say, writes a line to a file or frees storage
of its own keeps these; its operations need only be ones the
environment may make (`Mem.EnvOps`: they start no thread, among
others). The toolchain's own startup and exit hooks keep them too: the
C runtime objects an ordinary link brings in (GCC's `crtbegin.o`
`frame_dummy` in `.init_array`, `__do_global_dtors_aux` in
`.fini_array`), which call no function of the units, return control,
and have only private effects.
Inside a call of `putchar` the premise is stricter, because the
contract lists the call's response exactly: code that runs during the
call (a signal handler, or the callbacks of a stream that replaced
`stdout`, glibc's `fopencookie`) makes no operation the model lists (no
read or write of modeled memory, no allocation or free, no input or
output: a POSIX `SIGPIPE` handler writing to descriptor 2, then
returning, is outside it), enters no unit, does not end the process,
and does not change the call's return value. This is the requirement
the buffer premise above states for the library's own code: its writes
to a buffer `setvbuf` supplied would be such operations. These premises
stand beside the signal premise, which is independent of them (the
kernel ends the process on `SIGPIPE` at its default action with no
handler run).
The rest of the library's state that `putchar` reads or writes is its
own, outside the memory the operations model: the stream's control
object (glibc's `_IO_2_1_stdout_`, which a unit could declare and read)
and its error indicator (C17 7.21.1p2, 7.21.7.3p3), and its buffer when
no `setvbuf` supplied one (above). A unit reaches that state only
through the library: by a name of it (`stdout`, or a reserved
identifier, 7.1.3p1), or by a call this contract does not cover. A
unit that defines or uses it (references a declaration of it, so that
it is one of the unit's symbols, `C.unitSyms`) makes it modeled memory,
and is outside the contract. An unused declaration does not (C17
6.9p5): fib's unit declares glibc's `stdout`, through `<stdio.h>`, and
never refers to it. That argument is about names only: it does not
cover a buffer the program hands to `setvbuf`, which the library then
uses with no name of its own, so that exclusion is the buffer premise's.

*Type.* The contract gives `putchar`'s type (`putcharTy`), so a call is
checked against it (`ExtDefOK`): a unit that declares `putchar` with
an incompatible type (`unsigned putchar(unsigned)`) has no definition
of it to call (C17 6.2.7p2, 7.1.4p2). Its argument is a value, not a
pointer, so no clause looks at the shared view (the memory the units
have exposed). -/
def putchar : Contract where
  allowed _ _ args _ _ ev := ∃ c : BitVec 32, args = [.mk 32 c] ∧ ∃ r ops, ev = .extRet (some (.mk 32 r)) ops ∧
    ((r = (c.truncate 8).zeroExtend 32 ∧ ops = [.output 1 (c.truncate 8)]) ∨
      (r = eof ∧ (ops = [] ∨ ops = [.output 1 (c.truncate 8)])))
  diverge _ _ _ _ := False
  type := some (0, putcharTy)

/-- **The top-level caller of a hosted program** (`EnvSpec.topLevel`):
its first response, with the empty trace, calls a function of the units
with no arguments; with a trace whose last event is the return of that
call with a 32-bit ABI value (`retOut` of `.mk 32 s`: its width and
bits, not its C type or signedness, which the contract does not check),
its only allowed response is the event `.exit s` with those bits. For a
program whose only function with no parameters the environment can
call is `int main(void)` (below), they are `main`'s `int` value, the argument to `exit` (C17
5.1.2.2.3: returning from the initial call of `main` is equivalent to
calling `exit` with its value; the status the host then observes is
implementation-defined, 7.22.4.4p5: on Linux its low 8 bits); the
contract would equally accept the bits of another 32-bit result, such as
an exported `unsigned f(void)`'s, which is no startup of `main`. Neither
response lists a read of memory the operations model (`NoReads`, a
premise, below). No other response is allowed: no second call in, no
`abort`, no `exit` before the call returns, and no other value.

*A single-entry, no-argument startup.* The contract does not name the
function called: it is any function the environment can call, one the
units export or whose address escaped (otherwise the call in is the
environment's violation, `EnvViolation`, when its operations are
admissible, `Mem.EnvBadOps` or `Mem.EnvOps`; one with a read that
disagrees with memory before any violation in its operations has no
step). It is the startup of
`main` (5.1.2.2.1) for a program whose only such function with no
parameters is `int main(void)` (a sample theorem shows this of its
program: `TrackerTheorems.Fib.callIn_main`); `int main(int, char **)`,
called with arguments, is not covered. The operations of the two
responses are otherwise unconstrained, but for `NoReads`, which is a
premise on the environment: startup and `exit` list no read
(`EnvOp.read`) of memory the operations model, such as a buffer the
environment announced (an `atexit` handler reading one, C17 7.22.4.2p2,
7.22.4.4p2, is outside the contract, so the guarantee ends there). The
library's private state, which no operation lists (its own counters and
buffers, say), is not modeled, and its exit processing may read it. What
startup and `exit` write to files is not said. Foreign code may run
inside them only as `putchar`'s contract, *Foreign code*, says: it
reads no modeled memory, enters no unit, and changes neither the exit
value nor how the process ends (so the `.exit` response records
`main`'s value), and no signal ends the process
during startup or `exit` (`SIGPIPE` when `exit` flushes `stdout` to a
pipe whose reader has closed, at its default action): that too is
outside the contract. The `.exit` event is the environment's response,
not a promise that the process ends: `exit`'s processing may block (its
flush of `stdout` to a full pipe nobody reads), and the environment may
not respond at all; the open semantics' waiting state after the return
is final, so a behaviour may end at the return with no `.exit` (the
environment stopped). Neither event depends on the shared view: startup
passes no argument, and `exit` reads no memory of the units. -/
def hostedTop (log : List Event) (_ : SharedView) : Event → Prop
  | .callIn _ args ops _ _ => log = [] ∧ args = [] ∧ NoReads ops
  | .exit s ops => (∃ pre sn, log = pre ++ [.retOut (some (.mk 32 s)) sn]) ∧ NoReads ops
  | _ => False

end VerifiedCC.C.Libc
