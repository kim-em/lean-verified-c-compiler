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
* `getcharFrom inp`, C17 7.21.7.6 (with `getc`, 7.21.7.5, and `fgetc`,
  7.21.7.1; C99 7.19.7.6, 7.19.7.5, 7.19.7.1, the same for both
  editions), reading the fixed bytes `inp` from `stdin`.
* `hostedTop`, the top-level caller of a hosted program: the startup that
  calls `main` once (C17 5.1.2.2.1) and the `exit` that returning from it
  is (5.1.2.2.3, 7.22.4.4).
* `hostedTopAt fm`, the same caller with the entry's address fixed to
  `fm`, which is a parameter: a statement that installs it ties `fm` to
  `main`'s block (5.1.2.2.1p1: the function called at program startup is
  named `main`).
* `noEntryAlloc T`, the caller `T` with no allocation in its call in,
  for the programs whose sample theorems reserve address space for an
  exposure (docs/design/TRACKER-THEOREMS.md, section 3.5).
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
not memory the operations model (a block of the semantics' memory: a
unit's object, an object of foreign code that the units' memory
includes, such as one a unit's symbol reaches, or storage the
environment announced, `EnvOp.alloc`). A buffer supplied with
`setvbuf` or `setbuf` can be such memory: on the open stream, before
any other operation on it but an unsuccessful `setvbuf`,
`setvbuf(stdout, buf, mode, size)` with a non-null `buf` pointing to a
writable array of at least `size` bytes that lives until the stream
is closed (footnote 277; or `setbuf(stdout, buf)`, the same
with `_IOFBF` and `BUFSIZ`, 7.21.5.5p2) is defined C17, and may have the
library use that array as the stream's buffer (7.21.5.6p2: whether it
does is the library's choice). When that array is modeled memory, the
accesses of `putchar` to it (storing the new byte, or reading bytes
stored before to flush them, 7.21.3p3) are reads and writes
(`EnvOp.read`, `EnvOp.write`) of modeled memory, which the contract does
not allow: from the first call that makes one, the run is outside the
contract, and the guarantee ends there. A buffer that is not modeled
(the library's own, or foreign storage the units' memory does not
include) meets this premise, whoever installed it. And the call
returns: a
signal that ends the process during the call (`SIGPIPE`, at its default
action, writing to a pipe whose reader has closed; 7.14) is outside the
contract, and the guarantee ends there. A program that closes `stdout`
or makes it wide-oriented first (`fclose`, `fwide`, through calls to
the environment this contract does not cover) is outside it; the
programs it is used with call no other function of the library (no
`setvbuf` or `setbuf` either).

*Foreign code inside the library's startup, `putchar` and `exit`.*
Code that is not the library's may run inside the hosted startup and
`exit` (a constructor, an `atexit` handler, a signal handler), and the
contracts hold, provided it
1. reads no modeled memory (lists no `EnvOp.read`: `NoReads`, which
   `hostedTop` asks of the operations of both its responses, the reads
   of `exit`'s flush included);
2. enters no unit (calls no function of the units: `hostedTop` allows
   one call in, with the empty trace, and no other after it);
3. changes neither the exit value nor how the process ends, as the
   contract sees them: the only response after the call in is `.exit`, once `main` has returned,
   with `main`'s value (`hostedTop`: no `.abort`, no `exit` before
   `main` returns). Outside the contract, so the guarantee ends there:
   a constructor's `_Exit`; a handler's `_Exit` with a value other than
   `main`'s (7.22.4.5p2); an `abort()` that ends the process abnormally
   (7.22.4.1p2). Within it: a handler's `_Exit` with `main`'s value,
   which skips the remaining handlers (whether it flushes the streams
   is implementation-defined, 7.22.4.5p2; glibc's does not): the
   response is still `.exit` with that value, which the contract
   accepts when its operations meet 1 and the paragraph below, so the
   theorems do not require what the skipped handlers or flush would
   have written.

Its operations must also be ones the environment may make
(`Mem.EnvOps`, as for any response: it starts no thread and does not
end the main thread while the process goes on, `EnvBadOps`). An
`atexit` handler keeps these, whatever it writes to files, when its
operations, those of any flush its writes trigger included, read no
modeled memory and are admissible. So do the toolchain's
own startup and exit hooks in an ordinary link of the programs these
contracts are used with: the C runtime objects it brings in (GCC's
`crtbegin.o`, `crtbeginS.o` in a position-independent executable, or
`crtbeginT.o` in a static one:
`frame_dummy` in `.init_array`, `__do_global_dtors_aux` in
`.fini_array`), which call no function of the units and return
control; any code they dispatch (a destructor `__cxa_finalize` runs) is
foreign code under the same premise.

Inside a call of `putchar` the premise is stricter, because the
contract lists the call's response exactly: foreign code that runs
during the call (a signal handler, or the callbacks of a stream that
replaced `stdout`, glibc's `fopencookie`) adds no operation the model
lists to the call's own (no read or write of modeled memory, no
allocation announced or freed, no input or output: a POSIX `SIGPIPE`
handler writing to descriptor 2, then returning, is outside it), enters
no unit, does not end the process, and changes neither the call's
return value nor the byte it writes. The contract sees only the
response, which must be one it allows (the argument's byte written and
returned, or `EOF` with that byte written or nothing). This is the
requirement the buffer premise above states for the library's own code:
its accesses to a modeled buffer would be such operations. These
premises stand beside the signal premise, which is independent of them
(the kernel ends the process on `SIGPIPE` at its default action with no
handler run).

The rest of the library's state that `putchar` reads or writes is its
own, outside the memory the operations model: the pointer object
`stdout` (glibc's, which `<stdio.h>` declares), the stream's control
object it points to (on glibc, `_IO_2_1_stdout_` at startup) and its
error indicator (C17 7.21.1p2, 7.21.7.3p3), and its buffer under the
premise above. A call of `putchar` that accesses that state while it
is modeled memory is outside the contract. It is modeled while a block
of the semantics' memory covers it: from startup, when a unit uses a
declaration of it (`stdout`; or, on glibc, of the reserved identifier
`_IO_2_1_stdout_`, 7.1.3p1), referencing it so that it is one of the
unit's symbols (`C.unitSyms`); or from the point the environment
announces it (`EnvOp.alloc`; a pointer foreign code hands a unit has a
block only where one covers its address). An unused declaration does not (C17 6.9p5): fib's
unit declares glibc's `stdout`, through `<stdio.h>`, and never refers
to it. That argument is about the units' accesses only: it does not
cover a buffer that `setvbuf` or `setbuf` supplied, which the library
itself then accesses, so that exclusion is the buffer premise's.

*Type.* The contract gives `putchar`'s type (`putcharTy`), so a call is
checked against it (`ExtDefOK`): a unit that declares `putchar` with
an incompatible type (`unsigned putchar(unsigned)`) has no definition
of it to call (C17 6.2.7p2, 7.1.4p2). Its argument is a value, not a
pointer, so no clause looks at the shared view (the memory the units
have exposed). -/
def putchar : Contract where
  allowed _ _ args _ _ _ ev := ∃ c : BitVec 32, args = [.mk 32 c] ∧ ∃ r ops, ev = .extRet (some (.mk 32 r)) ops ∧
    ((r = (c.truncate 8).zeroExtend 32 ∧ ops = [.output 1 (c.truncate 8)]) ∨
      (r = eof ∧ (ops = [] ∨ ops = [.output 1 (c.truncate 8)])))
  diverge _ _ _ _ := False
  type := some (0, putcharTy)

/-- `getchar`'s type, `int getchar(void)` (C17 7.21.7.6p1), in unit 0
(it names no structure type, so the unit is immaterial). -/
def getcharTy : LeanCFrontend.Ast.FunType :=
  .mk (.mk (.int .int) {} none) [] false true

/-- One event of the scan behind `doneCalls f`: with `pend` the names of
the pending external calls, innermost first, and `n` the count so far,
an `extCall` of `g` makes `g` the innermost pending call, and an
`extRet` answers the innermost one, counted when it is a call of `f`.
Every other event leaves both: a callback (`callIn`) and its return
(`retOut`) leave the pending calls as they are, so a call made inside a
callback is paired with its own `extRet`; and an `asm` block's events
pair among themselves, since with a block innermost an `extRet` is no
return (`EnvViolation`) and no contract is asked after it. -/
def doneStep (f : String) : List String × Nat → Event → List String × Nat
  | (pend, n), .extCall g _ _ => (g :: pend, n)
  | (g :: pend, n), .extRet _ _ => (pend, if g = f then n + 1 else n)
  | s, _ => s

/-- **The number of completed calls of `f` in the trace `log`**: the
`extCall`s of `f` that have their matching `extRet` in `log`
(`doneStep`). A call still pending at the end of `log` is not counted,
whatever event ends `log`: `ContractOK` asks a pending call's contract
about each response during it, so the trace it passes may end with an
`envStep` of that call or with a callback's return in it, not only with
the call's own `extCall`. On a trace that continues (each response in
it allowed), the calls of `f` it counts are those that returned, and a
call made inside a callback, of a pending call or of a pending `asm`
block, is counted once its own `extRet` answers it. For the installed
`getcharFrom` the trace a response to a call of `getchar` is asked about
ends with that call's own `extCall`: its contract allows the return
alone, so on an admissible prefix no `envStep` or callback of the call
comes before it, and `doneCalls` is then the number of earlier calls of
`getchar` that returned. -/
def doneCalls (f : String) (log : List Event) : Nat := (log.foldl (doneStep f) ([], 0)).2

/-- **`getchar`'s contract, reading the fixed input `inp`** (C17
7.21.7.6p2, 7.21.7.1p2, p3; docs/design/TRACKER-THEOREMS.md section
4.6: `getchar()` is `getc(stdin)`, which reads the next byte from the
stream `stdin` as an `unsigned char` converted to `int` and returns it,
or returns `EOF` at the end of the file or on a read error): with `k`
the number of earlier calls of `getchar` in the trace that returned
(`doneCalls`), the call, which passes no argument, returns, and
* if `k < inp.length`, it returns `inp[k]` as an `unsigned char`
  converted to `int` (zero-extended, so `0xff` returns 255, not `EOF`),
  with the one operation `EnvOp.input 0 inp[k]`;
* otherwise it returns `EOF` with no operation, however many times it is
  called (7.21.7.1p3: the stream is at end-of-file, which sets its
  end-of-file indicator, and while the indicator is set `getc` returns
  `EOF`; under the premises below nothing clears it, as `clearerr`, a
  successful `fseek`, `rewind` or a successful `ungetc` on `stdin` would,
  7.21.10.1p2, 7.21.9.2p5, 7.21.9.5p2, 7.21.7.10p4, and the file does
  not grow).
No other response is allowed: no other byte, no `EOF` before the end of
`inp`, no operation on the units' memory, no output, no callback, no
termination, no operation before the return (`envStep`), and it does
not compute for ever (`diverge`, which the semantics does not check).
The statements that install it are about one input, "on this input":
a response that differs from it is outside the contract
(docs/design/TRACKER-THEOREMS.md section 4.9: an input failure is a
premise, not a case of the theorem).

*What the input operation stands for.* `EnvOp.input 0 v` here is the
byte `v` the stream `stdin` delivered to the call (file descriptor 0
standing for it), not a host `read`: glibc fills the stream's buffer
with one `read` and serves later calls from it (C17 7.21.3p3), and the
operation is listed at the call the byte is delivered to. That the
environment's listed operations are its real ones is assumed
(docs/TRUST.md, the environment's operations).

*End of file and read errors.* After the last byte of `inp`, a read
error returns the same `EOF` as the end of the file (7.21.7.1p3), and
the trace cannot tell them apart: the contract accepts both, so a fact
about a program's output after `EOF` holds whichever it was. A read
error before the end of `inp` is excluded (below).

*Premises on `stdin` and the process.* The precondition is `True` (the
call has no argument). The contract describes a process whose `stdin`
is open for input and of byte or no orientation, as at program startup
(7.21.3p7, 7.21.2p4-5), positioned at the start of a file whose bytes
are exactly `inp` (a regular file, or a pipe whose writer writes `inp`
and closes it), read as the file's bytes unchanged (`stdin` is a text
stream, whose characters an implementation may translate, 7.21.2p2;
glibc on Linux does not), and from which nothing but the units' calls of
`getchar` takes bytes: the startup and foreign code read none, and the
program calls no other function of the library on `stdin` (no `ungetc`,
`scanf` or `fread`, no `fclose` or `freopen` of it; the programs it is
used with call none, and the sample theorems' `CallsOK` proves that
every call is to a function the world lists). Nor does anything but
those calls change the position from which `stdin` reads, which would
change the bytes successive calls deliver without taking one: the open
file description of descriptor 0 is shared with no stream open for
writing and no other handle (a write through a descriptor that shares
it, such as descriptor 1 made a duplicate of descriptor 0, moves the
shared offset even when it leaves the file's bytes as they were),
nothing seeks it, and nothing replaces descriptor 0, from startup on.
Each call returns: no
read error before the end of `inp`, no read that blocks for ever, and
no signal that ends the process during the call. A run outside these
premises (a file of other bytes, one that grows after its end was read,
a terminal, a position moved by another handle or a seek, an input
error) is outside the contract, and the guarantee ends at the first
call of `getchar` whose real response then differs from it. The
stream's buffer is not memory the operations model, as for `putchar`'s (a buffer supplied
with `setvbuf(stdin, …)` or `setbuf(stdin, …)` that is modeled memory,
which the library would then write, is outside the contract; the
programs call neither).

*Foreign code, and the library's own state.* `putchar`'s premises on
foreign code inside the library's startup, `exit` and a call apply to
`getchar` too: foreign code that runs during the call adds no operation
the model lists to the call's own (no access to modeled memory, no
other input, no output), enters no unit, does not end the process, and
changes neither the call's return value nor the byte it delivers. The
rest of the library's state that `getchar` reads or writes is its own,
outside the memory the operations model: the pointer object `stdin`
(glibc's, which `<stdio.h>` declares), the stream's control object (on
glibc, `_IO_2_1_stdin_` at startup), its end-of-file and error
indicators and its buffer. The contract admits no read of it, so it
must not be modeled memory: a world that installs this contract refuses
a link in which a unit uses a declaration of `stdin` (or of
`_IO_2_1_stdin_`), so that it is one of the unit's symbols
(`C.unitSyms`), or defines one (`TrackerTheorems.Common.StdinFits`, a
conjunct of `WorldFits`); an unused declaration, through `<stdio.h>`,
does not make it modeled (C17 6.9p5). Storage of that state the
environment announces (`EnvOp.alloc`) is outside the contract, as for
`putchar` and `stdout`. The stream `stdin` is fully buffered, as glibc
buffers a regular file or a pipe (C17 7.21.3p7: standard input is fully
buffered if and only if it can be determined not to refer to an
interactive device; the program calls no `setvbuf` or `setbuf`, which
the world does not list), so that
glibc's refill of its buffer does not take the path it takes for
unbuffered or line-buffered input, which reads the pointer `stdout` and
the state of that stream and may flush it (C17 7.21.3p3: characters are
transmitted to the host environment when input is requested on such a
stream). A run with `stdin` unbuffered or line buffered is outside the
contract.

*Type.* The contract gives `getchar`'s type (`getcharTy`), so a call is
checked against it (`ExtDefOK`): a unit that declares `getchar` with an
incompatible type has no definition of it to call (C17 6.2.7p2,
7.1.4p2). It has no argument, so no clause looks at the shared view. -/
def getcharFrom (inp : List (BitVec 8)) : Contract where
  allowed _ log args _ _ _ ev := args = [] ∧
    ev = match inp[doneCalls "getchar" log]? with
      | some c => .extRet (some (.mk 32 (c.zeroExtend 32))) [.input 0 c]
      | none => .extRet (some (.mk 32 eof)) []
  diverge _ _ _ _ := False
  type := some (0, getcharTy)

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
`main`'s value), with operations the environment may make, and no
signal ends the process
during startup or `exit` (`SIGPIPE` when `exit` flushes `stdout` to a
pipe whose reader has closed, at its default action): that too is
outside the contract. The `.exit` event is the environment's response,
not a promise that the process ends: `exit`'s processing may block (its
flush of `stdout` to a full pipe nobody reads), and the environment may
not respond at all; the open semantics' waiting state after the return
is final, so a behaviour may end at the return with no `.exit` (the
environment stopped). Neither event depends on the shared views: startup
passes no argument, and `exit` reads no memory of the units. -/
def hostedTop (log : List Event) (_ _ : SharedView) : Event → Prop
  | .callIn _ args ops _ _ => log = [] ∧ args = [] ∧ NoReads ops
  | .exit s ops => (∃ pre sn, log = pre ++ [.retOut (some (.mk 32 s)) sn]) ∧ NoReads ops
  | _ => False

/-- **The top-level caller of a hosted program, entering at `fm`**:
`hostedTop`, with the call in's address fixed to `fm`. The definition
does not say what `fm` is; a statement that installs it (the tracker's
sample theorems, docs/design/TRACKER-THEOREMS.md section 3.1) ties `fm`
to `main`'s block (C17 5.1.2.2.1p1: the function called at startup is
`main`), so that the startup calls `main` and no other function, even
one of the same parameter shape that the units export or whose address
escaped (a `static int helper(void)` reached through an exported
pointer). A call in at another address is refused, like any response
`hostedTop` refuses; it is then the environment's violation when its
arguments have the shapes the target's definition reads
(`CallInShape`) and its operations are admissible (`EnvViolation`).
Otherwise the responses are `hostedTop`'s: at the first wait, one call
in with no arguments and no reads; after the return of a 32-bit value,
only `.exit` with its bits and no reads; and the environment may stop at
either wait. -/
def hostedTopAt (fm : Nat) (log : List Event) (V₀ V : SharedView) : Event → Prop
  | .callIn fa args ops lo top => fa = fm ∧ hostedTop log V₀ V (.callIn fa args ops lo top)
  | ev => hostedTop log V₀ V ev

/-- No operation of `ops` is an allocation (`EnvOp.alloc`): the
environment announces no storage. -/
def NoAllocs (ops : List EnvOp) : Prop := ∀ op ∈ ops, ∀ a n, op ≠ .alloc a n

/-- **A top-level caller whose call in allocates nothing**: the caller
`T` (`hostedTopAt fm`, or `hostedTopS fm so`), with no `EnvOp.alloc` in
the operations of a call in (`NoAllocs`); its other responses (the
`.exit` after the return, with whatever operations `T` admits there) are
`T`'s.

*Why* (docs/design/TRACKER-THEOREMS.md, section 3.5): a block the units
allocate after the entry (an automatic object of `main`) has no address
until a step reveals it (its exposure at a call, `Mem.Reveal.fresh`, or a
conversion of a pointer into it to an integer, among others), and an
allocation of the environment's keeps a bounded placement only of the
blocks that exist when it is made, and only when they had one
(`Mem.KeepsBound`). So an allocation
in the call in could take the address-space interval that such a reveal
needs later, which is then undefined (`Step.callUB` at a call of the
environment, `Step.exprUB` at a conversion). A sample theorem whose
program may expose a block (`TrackerTheorems.Common.Exposes`) quantifies
over startups that leave such an interval
(`TrackerTheorems.Common.Headroom`), with this caller, so that the call in
cannot take it.

*Premise on the environment.* The startup announces no storage to the
units before `main` (no `EnvOp.alloc` in the call in). This is an
assumption about the modelled hosted startup, not a fact proved of
glibc: the storage the units can reach at startup is taken to be the
startup memory's (a library object a unit names, as `stdout`,
`C.InitBlock.objEnv`, or the environment's other static storage,
`C.EnvStatic`), and foreign code run before `main` (glibc's startup,
or a hook) to make only responses this contract admits. Foreign code
that announces storage before `main` (a constructor that allocates a
buffer and stores its address in an object a unit can read) is outside
this contract, so the guarantee ends there: the contract rejects the
response, which is then the environment's violation when it also has
the shape `main`'s definition reads and admissible operations
(`CallInShape`, `EnvViolation`, as for any caller). C17 5.1.2.2.1 says nothing of this: it is a premise on
the supported startup, not a property of every hosted implementation. -/
def noEntryAlloc (T : List Event → SharedView → SharedView → Event → Prop) (log : List Event)
    (V₀ V : SharedView) : Event → Prop
  | .callIn fa args ops lo top => T log V₀ V (.callIn fa args ops lo top) ∧ NoAllocs ops
  | ev => T log V₀ V ev

/-- No operation of `ops` stores to memory: neither a write of the
environment (`EnvOp.write`) nor one of the dynamic loader
(`EnvOp.loaderWrite`). -/
def NoWrites (ops : List EnvOp) : Prop :=
  ∀ op ∈ ops, (∀ a v, op ≠ .write a v) ∧ ∀ sym off v, op ≠ .loaderWrite sym off v

/-- **A top-level caller whose call in stores nothing**: the caller `T`
(`hostedTopAt fm`, `hostedTopS fm so`, or either under `noEntryAlloc`),
with no write in the operations of a call in (`NoWrites`: no
`EnvOp.write` and no `EnvOp.loaderWrite`); its other responses (the
`.exit` after the return) are `T`'s.

*Why.* `hostedTop` lets the call in write any byte the environment may
write (`Mem.EnvOps.write`: a byte of a shared writable block, such as
an object with external linkage), so that each such object is, when
`main` starts, whatever the environment stored (a private static object
whose address has not escaped is not shared, and keeps its initial
value under `hostedTop` too). A program whose result depends on the
initial values of its external objects (nauty's dispatch vector
`dispatch_graph`, a table of bit masks, a flag that aborts the search)
has then no fixed result at the entry. Under this caller every object of
the program holds its initial value when `main` starts (C17 5.1.2p1
gives the initialization before startup; that nothing stores after it,
before `main`, is this caller's premise, below).

*Premise on the environment.* The startup performs no store at all in
the call in of `main`: no `EnvOp.write` and no `EnvOp.loaderWrite`, by
the environment's code or by the dynamic loader. Even a store of the
value a byte already holds (a constructor that sets an already-zero flag
to 0) is outside the contract and ends the guarantee. The loader's
relocations are not such stores: in a position-independent executable
`ld.so` writes, before `e_entry`, each `R_X86_64_RELATIVE` field (a
function's address in an initialiser, as in nauty's `dispatch_graph`)
with the bias plus its addend (docs/TRUST.md, *Position-independent
executables*), so that the bytes hold the addresses the startup memory's
pointer fragments stand for (`C.InitBlock`, `C.initBytes`: the
initialisers' modelled values, at the link addresses plus the bias);
they are how the model's initial memory comes about, not operations of
the call in. This is an assumption about the hosted startup,
not a fact proved of glibc or of the toolchain's startup code; foreign
code run before `main` (a constructor, `.init_array`, a preloaded
library) that writes an object of the units is outside this contract, so
the guarantee ends there: the contract rejects the response, which is
then the environment's violation when it also has the shape `main`'s
definition reads and admissible operations (`CallInShape`,
`EnvViolation`, as for any caller). It forbids loader writes too, so a
link whose loader writes one of its objects before the handoff
(`EnvOp.loaderWrite`, `Linked.loaderObjs`) has no call in under it. -/
def noEntryWrite (T : List Event → SharedView → SharedView → Event → Prop) (log : List Event)
    (V₀ V : SharedView) : Event → Prop
  | .callIn fa args ops lo top => T log V₀ V (.callIn fa args ops lo top) ∧ NoWrites ops
  | ev => T log V₀ V ev

end VerifiedCC.C.Libc
