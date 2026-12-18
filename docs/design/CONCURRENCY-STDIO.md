# Concurrency: the stdio stream model

Status: **design note, the planned next increment after Part B of
docs/design/CONCURRENCY.md** (PR #149, merged). The coordinator's round-139 ruling moved the stream model out
of Part B: under the first concurrency profile, `Intake` refuses every
stream operation of a unit (CONCURRENCY.md 2.6). This note keeps the
model that lifts that refusal, as Part B had it at round 138: each
stream's lock as an environment channel key, the calls that take it,
the intake refusals that remain once streams are admitted, the timing
of a stream call's accesses to caller objects, the corollary's
exclusions, and the trusted premises. Section references are to
CONCURRENCY.md unless stated. When this lands, it replaces 2.6's stdio
refusal (and 3.1's "units make no stream call") with section 2, adds section 1's key to 2.2, adds section 3 to the sections it names (its restrictions to 3.1 as well as 6.2), replaces TRUST's stdio-at-exit sentence that units make no stream call (its hand-over sentence stays, restated by section 5's stdio-internals item, and so do its terminal rules), and moves sections 4 and 5's
text into the files they name.

## 1. The `stream s` key (to join 2.2's keys)

- `stream s`, for one opening of a stream (the round-131 stdio ruling):
  the generation `s` is fresh at each successful opening (the standard
  streams' at startup), a successful `freopen` keeps it, and `fclose`, `pclose` (whatever the child's status),
  or a `freopen` that fails and leaves the stream closed, retires it, so
  a `FILE` address that a later opening reuses inherits nothing. A handle value is bound to the opening it was returned for: a stream call whose `FILE *` designates no live opening at entry (a copy kept past `fclose`, whatever opening now has its bits, 7.21.3p4), or whose opening is retired while it waits for the lock, is undefined (the handle is indeterminate, 7.21.3p4, an invalid argument, 7.1.4p1), `wrong`, or `envWrong` when a foreign call retired it; `fflush(NULL)` takes no handle. Every
  admitted call on a stream (every function that references a `FILE *`
  object, POSIX.1-2017 `flockfile`, so `clearerr` and `feof` too) takes
  the stream's lock exactly where the pinned glibc does (7.21.2p7–8,
  decision 43): it performs `syncAcq` on
  the key at entry, selecting every release on it, and `syncRel` at
  exit, and holds the stream in between, as a lock holds its mutex, so
  another thread's acquire on that key waits for the release. An input call that reaches the pinned glibc's read from the file on an unbuffered or line-buffered stream, past its early returns (not one on a stream whose end-of-file indicator is set or that is not open for reading; `fgetc` on an unbuffered `stdin` whose buffer is empty, or on a stream a unit set `_IONBF`), also acquires and releases `stdout`'s key, and only `stdout`'s, whatever `stdout`'s buffering (it flushes `stdout` only when `stdout` is line-buffered), an edge 6.2 does not witness (7.21.3p3 only intends the transmission, and its support is implementation-defined); after `fclose(stdout)` it takes the lock of the closed standard-stream object, which the runtime keeps: an internal key no unit call can name (7.21.3p4), so it orders only such underflows with each other, again unwitnessed. The lock
  is recursive (7.21.2p7): a call by the thread that already holds the
  stream (a foreign `flockfile` around a call into a unit) neither waits
  nor acquires or releases; the outermost holder's operations do. **The
  calls the pinned glibc completes without the lock perform neither**:
  `fileno`, a zero-size
  `fread` or `fwrite`, `fgets` with `n` at most 1,
  `ungetc(EOF, s)`, and `perror` on its temporary-stream path (with
  `stderr` unoriented it writes through its own temporary stream; with
  `stderr` oriented, or that stream's setup failed, it writes to
  `stderr` and takes its lock). `fileno`, and `perror`'s temporary-stream path for `stderr`, read the stream's descriptor and flags without the lock, so one unordered with a call that changes them on that stream (`freopen`, `clearerr`) is a race on the stream, `wrong`, or `envWrong` with a foreign call. *Less defined than C17 (7.21.2p8), where one of
  the calls listed above as taking no lock reads or writes the stream (a transfer with `size` or `nmemb` zero and `ungetc(EOF, s)` leave it unchanged, 7.21.8.1p3, 7.21.8.2p3, 7.21.7.10p4; `fileno`
  has no 7.21.2p8 edge): blocking* #422
  (`docs/C-SEMANTICS.md`'s less-defined table). Its
  accesses to caller objects are not ordered by the key (2.6). A foreign component's own calls on a stream a unit uses
  perform the same operations where the pinned runtime takes or releases the lock (a foreign `fwide` query, or `fwide` on an already-oriented stream, takes none), as its allocation calls do (below). The
  lock's internals are a `docs/TRUST.md` premise, not modelled;

## 2. Stream calls (to replace 2.6's stdio refusal)

- **streams.** The stdio contracts give their POSIX/C17 results, except the locking of section 1's lock-free calls, which follows the pinned glibc against POSIX's `flockfile` (decision 43; `fileno` included), and
  the lock is 2.2's `stream s` key, its internals a premise in
  `docs/TRUST.md`. **`Intake` refuses a unit that calls `flockfile`, `ftrylockfile` or `funlockfile`, or a stdio function whose name ends in `_unlocked` (`getc_unlocked`, `putc_unlocked` and the like), or GNU `__fsetlocking`, which can turn a stream's locking off, or takes their address** (the 2026-12-17 narrowing ruling), a completeness gap. **`Intake` also refuses a unit that calls, or takes the address of, `fwide` or a wide-oriented stream function: `fgetwc`, `getwc`, `fgetws`, `fputwc`, `putwc`, `fputws`, `fwprintf`, `fwscanf`, `vfwprintf`, `vfwscanf`, `getwchar`, `putwchar`, `wprintf`, `wscanf`, `vwprintf`, `vwscanf` and `ungetwc`** (the round-136 ruling), so a unit byte-orients streams only, by byte I/O, and never requests or queries orientation (the pinned glibc's tracking differs from 7.21.2p4–5; `perror` keeps its orientation-dependent path, 2.2); a completeness gap; so every stream call a unit makes takes the stream's lock where the pinned glibc does (7.21.2p7–8), 2.2's `stream s` key with its exceptions (#422); `fflush(NULL)` takes the streams' keys one at a time, acquiring, flushing and releasing each (7.21.5.2p3), while holding the runtime's stream list, an abstract key that the walk holds from its start to its end and that every opening and closing (`fopen`, `fdopen`, `popen`, `tmpfile`, `fclose`, `pclose`, `freopen`) also acquires and releases (no 6.2 witness), so a second traversal, or an opening or closing, waits for a walk (a foreign `flockfile` holder whose unit calls `fflush(NULL)`, or opens or closes a stream, while another walk waits on that stream waits forever, an execution the model has); exit's flushing walks the streams likewise, on the exiting thread, acquiring each stream's key and releasing it where the pinned runtime does (its backport locks every stream at exit), edges 6.2 does not witness. **`Intake` also refuses a unit that calls `setbuf`, or `setvbuf` with a buffer argument that is not a null pointer constant, or the POSIX and GNU functions that put a stream over or buffer it in caller storage (`fmemopen`, `setbuffer`) or publish its own growing buffer through caller objects on a flush or close (`open_memstream`, `open_wmemstream`), or takes their address** (the same ruling's principle, rounds 121 and 124), so no stream buffer is program storage the race check sees; a completeness gap. **`Intake` also refuses, by call or address: the `<stdio_ext.h>` stream-state functions (`__fpurge`, `__fpending`, `__fbufsize`, `__freading`, `__fwriting`, `__freadable`, `__fwritable` and `__flbf`, which the pinned glibc runs without the lock, and the rest, `_flushlbf` included); a call that resolves to a fortified stream function (`__fgets_chk`, which for `n` of 1 locks and returns a null pointer, `__fprintf_chk`, which can abort on a `%n` in a writable format, and the other `__*_chk` stream entries); GNU `fcloseall`, which flushes and unbuffers every stream and closes none; the functions 2.6's gate names that write a stream implicitly (`psignal`, `psiginfo`, `getpass`, `argp`, `error`, `error_at_line` and the `<err.h>` family); the address of every stream function, so each admitted stream call is a direct call of its resolved symbol, which selects its contract; `getline`, `getdelim`, and a formatted input call whose format is not a string literal or has a `%m` conversion, or, on a call that resolves to a legacy entry (not `__isoc99_`), an `%as`, `%aS` or `%a[` conversion, which hand the caller allocator ownership; `fopencookie` and `register_printf_function` (and its kin), whose hooks would run unit code inside a stream call; and an `fopen`, `freopen`, `fdopen` or `popen` whose mode is not a string literal free of GNU extensions (`,ccs=` wide-orients the stream)**; and `Intake` refuses a unit that modifies `stdin`, `stdout` or `stderr` or takes its address (7.21.1p3 does not make them modifiable lvalues), so a stream call's implicit fetch of one races with no unit write; a completeness gap. Every refusal and contract in this section matches the resolved symbol after header redirects, fortification and `__asm__` labels (`__isoc99_fwscanf`, `__fgets_unlocked_chk`), as 2.6's do, and covers each function's large-file alias (`fopen64`, `freopen64`, `tmpfile64`). This increment's new refusals (from the `<stdio_ext.h>` functions to the standard streams) are the concurrency profile's: the sequential intake is unchanged (it refuses no stdio call by name; every entry keeps its slice's existing checks, which reject variadic calls and string-literal expressions), and section 6 names each as a later lift. **`Intake` also refuses a unit that forms an lvalue of type `FILE` or converts a `FILE *` to another object pointer type, `void *` included** (round 134), so no unit reads or writes a stream's control object, which is the runtime's (7.21.3p6); a completeness gap. **A stream a foreign component creates over storage a unit can reach** (`fmemopen` on a unit's buffer, say), or whose flush or close writes, through a destination installed in the stream, objects a unit can reach (a foreign `open_memstream` given a unit's size slot; the calling thread's `errno` is no such destination), is outside that premise, and so is one whose locking a foreign component turned off (`__fsetlocking`): a unit's stream call that reaches it, `fflush(NULL)` and `exit`'s flushing included, is `envBad` (`docs/TRUST.md`).
  **A stream call's accesses to caller objects are not ordered by the
  key**: the string `fputs` or `puts` reads, `fread`'s buffer and the
  `int` of `%n` race as ordinary accesses with any access not otherwise
  ordered with the call, since the pinned glibc makes some of them
  outside the lock (`fputs` reads its string before it locks). A stream call's access to the calling thread's `errno` is one of them, its slot private or shared (2.3). They
  are recorded when they occur, on the calling thread's clock without
  the key's acquire, whose import takes effect at the call's exit, and
  the key's release publishes the thread's clock at the call's entry joined with what the call's acquires on stream keys before that release imported (its own, and for `fflush(NULL)`, exit's flushing or an underflow the earlier phases'), so each key passes on what it carried, as a mutex does, and
  neither orders them; the code after the call is ordered after them by
  program order. This is
  sound wherever glibc makes them, and which side of the lock each
  function's accesses fall on is not modelled. *Less defined than C17
  (7.21.2p7–8): blocking* #420 (`docs/C-SEMANTICS.md`'s less-defined
  table).

## 3. The witness and the corollary

- **3.1's witnessed edges** add exactly 6.2's stream edges (next bullet; no foreign call's, as for every channel), 7.21.2p7–8, which order the accesses before and
  after the calls, not the calls' own caller-object accesses (section
  2). A stream call's acquire selects every release on its `stream s`
  key, as a mutex lock does (section 1).
- **6.2's C17 witnesses** add a locking stream call's `syncRel` on its
  `stream s` key before a later call's `syncAcq` on it, ordered through the key's chain of locking calls (Part B's transitive witness, so an intervening `feof` breaks nothing), both endpoint calls ones
  that read, write, position or query the position of the stream and each C17-defined on that stream on that path (not a POSIX-only `fflush` of an input stream, 7.21.5.2p2, nor `pclose`; nor the underflow's `stdout` edge, section 1)
  (7.21.2p7–8: not a `fileno`, which takes no lock and has no 7.21.2p8
  edge; not for their caller-object accesses, section 2, and not
  `fflush(NULL)`'s phase on a stream 7.21.5.2p2 does not require it to
  flush, which is unwitnessed).
- **6.2's stated restrictions** add a race or lifetime violation (6.2.4p2) on a stream call's
  caller-object access that the stream's lock would order, #420; and one
  in which restoring the 7.21.2p8 edges of the calls section 1 lists as
  taking no lock would change its set of violating pairs or their
  classification (by 3.3's attribution), an atomic read's eligible writes, or the coherence of
  a modification order, #422.
- **2.3's `errno`**: a stream call's accesses to the calling thread's
  private `errno` slot take section 2's clock and recording rule for
  caller-object accesses (#420), private or shared; a later output that
  depends on `errno`, such as `perror`'s, is constrained by the bytes of the read that occurred: `tlsPriv`'s, or after `tlsShare` the checked read of the shared slot.
- **2.5's lift**: a locking stream call's `stream s` operations are
  among those that make a call take its C4c contract in place of the
  lifted one.
- **12's decision-72 follow-ups** add: the 7.21.2p8 edge for the stream
  calls the pinned glibc completes without the lock (#422, section 1);
  stream-call caller-object accesses ordered by the stream's lock where
  glibc makes them under it (#420, section 2), which lifts the
  restriction only for those: an access glibc makes before it locks
  (`fputs`'s string read) stays unordered, so #420's blocker needs, for
  that remainder, a tested refusal or the semantic fix. The increment that enables streams (not C6, whose profile refuses them) lists
  #420 and #422 among its decision-72 blockers.

## 4. The less-defined rows (to join `docs/C-SEMANTICS.md` and `docs/design/C17-PROFILE.md`)

| Threads (planned, milestone 10) | 7.21.2p7–8 | blocking: #420. A stream call's accesses to caller objects are not ordered by the stream's lock; the pinned glibc makes some of them under the lock (CONCURRENCY-STDIO.md 2) |
| Threads (planned, milestone 10) | 7.21.2p8 | blocking: #422. The stream calls the pinned glibc completes without the lock (a zero-size `fread` or `fwrite`, `fgets` with `n` at most 1, `ungetc(EOF, s)`, `perror` on its temporary-stream path) neither acquire nor release the stream's lock, so where a 7.21.2p8 edge from one of them would remove a violating pair or change its classification, the pair takes 3.3's verdict by its accesses' origins (`prog` and `env`, with 3.3's step-wide precedence); a modification order that edge would forbid is allowed; and an atomic read whose eligible writes it would narrow may return an older value (CONCURRENCY-STDIO.md 1; `fileno` also takes none, but 7.21.2p8 gives it no edge); and `perror`'s temporary-stream path reads `stderr`'s descriptor and flags without the lock, so it races with an unordered `freopen` or `clearerr` of `stderr` |

The matching `docs/design/C17-PROFILE.md` bullets name the same two
restrictions, blocking on #420 and #422.

## 5. Premises, completeness and sources

**`docs/TRUST.md`**, in the environment premises' runtime-internal list
(Part B keeps its exit-time flushing clause and its terminal callback and effect rules, which stay):

  - **stdio internals**: no open stream, whether or not a unit operates on it (`fflush(NULL)` and exit-time flushing reach every one), is backed by storage a
    unit can reach, has a hook (`fopencookie`'s) that accesses an object a unit can reach, or writes objects a unit can reach on a flush or close through a
    destination installed in the stream (a foreign `fmemopen` on a unit's buffer, or `open_memstream` given a
    unit's size slot, is `envBad`; the calling thread's `errno` is no such destination);
    each stream's internal lock is the acquire and release on its
    `stream s` key, which a stream call performs exactly where the pinned
    glibc locks (the calls that complete without the lock are listed at
    CONCURRENCY.md 2.2's `stream s` key, #422)
    (the units call no `_unlocked` one and install no buffer of their own,
    CONCURRENCY.md 2.6), and makes those calls' accesses to the stream's
    own state race-free with each other (7.21.2p7–8), except that `perror`
    reads `stderr`'s orientation without the lock, and its temporary-stream path reads `stderr`'s descriptor and flags and sets its error indicator without it, and `fileno` reads the stream's descriptor and flags without it (section 1 gives those reads' races); their accesses to
    caller objects are not ordered by it (CONCURRENCY.md 2.6, #420); a foreign
    component's own calls on a stream a unit uses take the same lock
    exactly where the pinned glibc does, recursively (a foreign `flockfile` held across a call into a unit
    is the outermost hold, CONCURRENCY.md 2.2);
    every stream a unit's call reaches keeps that locking, a foreign-supplied
    one included (a foreign `__fsetlocking` that turns it off is `envBad`); no foreign component wide-orients a stream a unit operates on or reports to a unit an orientation that differs from 7.21.2p4–5's (CONCURRENCY.md 2.6's wide-stream refusal; doing so is `envBad`); foreign code hands a unit no pointer to a stream function or a function section 2 refuses, to `stdin`, `stdout` or `stderr` themselves, or into a stream's control or buffer storage (a live `FILE *` stays a handle; in any form, as TRUST's hand-over sentence says; `envBad`); no open stream runs a unit function inside a stream call (`fflush(NULL)` reaches every one; a foreign `fopencookie` hook or `printf` handler that calls one); no foreign access to a stream's state that bypasses its lock (`__fpurge` and its `<stdio_ext.h>` kin, an `_unlocked` call by a thread not holding the stream) conflicts with a unit's stream call on the same stream unordered (`envBad`); no foreign component registers a `printf` specifier, modifier or type (`register_printf_specifier`, `register_printf_function`, `register_printf_modifier`, `register_printf_type`), which would change a contracted formatting call's result (`envBad`); and no foreign component assigns `stdin`, `stdout` or `stderr` while a unit thread runs; the lock's
    internals (the stream-list lock, `freopen`) are the runtime's own;
    exit-time flushing and closing attempts to write out each stream's pending
    bytes, the output being what the host accepts, and removes the files that `tmpfile` created (7.22.4.4p4; a runtime that unlinks such a file when creating it meets this);


**`docs/COMPLETENESS.md`**: section 2's refusals replace the single
stdio refusal with: calls to `flockfile`, `ftrylockfile` and
`funlockfile` and to the stdio functions whose names end in
`_unlocked`, and their addresses (POSIX.1-2017's `flockfile` family and
unlocked character I/O, and the GNU extensions such as
`fread_unlocked`), and GNU `__fsetlocking`; `fwide` and the
wide-oriented stream functions (C17-defined); `setbuf`, `setvbuf` with
a buffer that is not a null pointer constant, POSIX `fmemopen` and
`open_memstream`/`open_wmemstream` and GNU `setbuffer` (C17 7.21.5.5,
7.21.5.6 define the first two); the `<stdio_ext.h>` functions, the fortified `__*_chk` stream entries, `fcloseall`, `fopencookie` and `register_printf_function` and its kin (GNU); `getline` and `getdelim` (POSIX); `psignal` and `psiginfo` (POSIX) and `getpass`, `argp`, `error`, `error_at_line` and `<err.h>` (GNU); formatted input whose format is not a string literal (C17-defined where the format is valid) or has `%m` (POSIX) or, through a legacy entry, `%as`, `%aS` or `%a[` (GNU); `fopen` and `freopen` (C17-defined where the mode is valid) and `fdopen` and `popen` (POSIX) with a mode that is not an extension-free string literal; the address of any stream function; modifying or taking the address of `stdin`, `stdout` or `stderr` (C17 7.21.1p3 guarantees only expressions of type `FILE *`; the pinned glibc's are variables, so both depend on the expansion); and forming an lvalue of type `FILE`
or converting a `FILE *` to another object pointer type (6.3.2.3p1 and p7
permit it).

**`docs/SOURCES.md`**: the POSIX.1-2017 row's XSH pages of `flockfile`
(with `ftrylockfile` and `funlockfile`), `fmemopen` and
`open_memstream` (with `open_wmemstream`); the glibc row's `_IO_fputs`
(its string's `strlen` at `0x77c64` before the stream lock at
`0x77c90`; `puts` likewise at `0x79213`: #420), and the sections used
for #422 (`fileno`, `fread`/`fwrite`, `fgets`, `ungetc`, `perror`).

## 6. Deferred to implementation (carried from Part B's list)

- Round 136, part 2 #4: section 2's `fflush(NULL)` phases are the pinned runtime's; C17 7.21.5.2p2–3 requires only the output and update streams' flush.
- Round 136, part 2 #13: `docs/COMPLETENESS.md`'s `_unlocked` census names POSIX's four (`getc_unlocked`, `getchar_unlocked`, `putc_unlocked`, `putchar_unlocked`) and the glibc extensions as such.
- The stream increment: an intake test and mutant per refused form (calls, addresses, fortified and `__isoc99_` redirects, `setvbuf(s, NULL, ...)`, byte I/O and `swprintf` as accepted controls asserting acceptance, each refused form asserting its rejection reason; the end-to-end tests wait for the slice's variadic-call and string-literal support, and are predicate-level until then), and contract and litmus tests for section 1's recursion, close and address reuse, the cross-stream flush (its three underflow paths: a read from the file, an early return at end-of-file, a stream not open for reading), `fflush(NULL)`'s phases, both `perror` paths, and the #420/#422 pairs (#430 round 1, P3s 26 and 27).
- Later lifts of section 2's increment-scoped refusals, each with what would admit it: the `<stdio_ext.h>` functions, by contracts with each one's lock behaviour; `__fgets_chk`, by its own `n == 1` result and lock; `getline`, `getdelim` and `%m`, by the allocator's ownership effects in the contract; non-literal input formats, by decoding the format when the call runs and giving each conversion its contract (`%m` its ownership effect, an invalid conversion `wrong`, 7.21.6.2p13); `fopen`-family modes, by giving an undefined C17 mode `wrong` (7.21.5.3p3) and a POSIX mode error (`fdopen`'s `EINVAL`) its result; legacy `%a` allocation, with `%m`'s; the fortified entries, by their checking and terminal effects; `fcloseall`, by its flush-and-unbuffer effect; the implicit-stream diagnostics, by their stream and terminal contracts; stream function addresses, by selecting the contract on an indirect call; extended modes, by orientation tracking; `fopencookie` and `printf` handlers, by a clock rule for unit code inside a stream call; `stdin`, `stdout` and `stderr`, by journalling their implicit fetches as accesses that determine the handle and key (a later `puts` after an admitted `stdout = s` takes `s`'s).
- #430 round 1 P3s: 6, a foreign `__fgets_chk` with `n == 1` takes the lock and returns a null pointer, the array unchanged (section 1's exception is plain `fgets`'s; a unit's is refused, section 2); 12 (the recording tick), 18 (the short paths' 7.21.2p8 obligation is conditional), 22 (`perror`'s temporary-stream error check), 23 (COMPLETENESS's address qualifier covers every refusal), 24 (6.3.2.3p1 and p7 for the `FILE *` conversion) and 25 (`fflush(NULL)`'s update-stream eligibility, 7.21.5.2p2).
- #430 round 2 P3s: 15 (a `%n` store recorded at its phase, before a later block, with its tick, and the replay test cut before the scan returns), 28 (`docs/SOURCES.md`: the pinned RPM's changelog entries for exit locking and stdio flushing, and the observations of exit locking and the underflow's early returns), 31 (`fflush(NULL)`'s update-stream boundary in section 2's operative bullet).
- Round 138, part 2 #13: `docs/SOURCES.md`'s glibc row lists `fileno`, `fread`/`fwrite`, `fgets`, `ungetc` and `perror` among the sections used, for #422.
