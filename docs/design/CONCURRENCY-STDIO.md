# Concurrency: the stdio stream model (draft, unreviewed)

Status: **draft design note, the planned next increment after Part B of
docs/design/CONCURRENCY.md** (PR #149), stacked on it and not yet
reviewed. The coordinator's round-139 ruling moved the stream model out
of Part B: under the first concurrency profile, `Intake` refuses every
stream operation of a unit (CONCURRENCY.md 2.6). This note keeps the
model that lifts that refusal, as Part B had it at round 138: each
stream's lock as an environment channel key, the calls that take it,
the intake refusals that remain once streams are admitted, the timing
of a stream call's accesses to caller objects, the corollary's
exclusions, and the trusted premises. Section references are to
CONCURRENCY.md unless stated. When this lands, it replaces 2.6's stdio
refusal with section 2, adds section 1's key to 2.2, and moves section 5's
text into the files it names.

## 1. The `stream s` key (to join 2.2's keys)

- `stream s`, for one opening of a stream (the round-131 stdio ruling):
  the generation `s` is fresh at each successful opening (the standard
  streams' at startup), a successful `freopen` keeps it, and `fclose`,
  or a `freopen` that fails and leaves the stream closed, retires it, so
  a `FILE` address that a later opening reuses inherits nothing. Every
  admitted call on a stream (every function that references a `FILE *`
  object, POSIX.1-2017 `flockfile`, so `clearerr` and `feof` too) takes
  the stream's lock exactly where the pinned glibc does (7.21.2p7–8,
  decision 43): it performs `syncAcq` on
  the key at entry, selecting every release on it, and `syncRel` at
  exit, and holds the stream in between, as a lock holds its mutex, so
  another thread's acquire on that key waits for the release. The lock
  is recursive (7.21.2p7): a call by the thread that already holds the
  stream (a foreign `flockfile` around a call into a unit) neither waits
  nor acquires or releases; the outermost holder's operations do. **The
  calls the pinned glibc completes without the lock perform neither**:
  `fileno`, a zero-size
  `fread` or `fwrite`, `fgets` with `n` at most 1,
  `ungetc(EOF, s)`, and `perror` on its temporary-stream path (with
  `stderr` unoriented it writes through its own temporary stream; with
  `stderr` oriented, or that stream's setup failed, it writes to
  `stderr` and takes its lock). *Less defined than C17 (7.21.2p8), for
  those that read or write the stream (all but `fileno`,
  which 7.21.2p8 does not cover): blocking* #422
  (`docs/C-SEMANTICS.md`'s less-defined table). Its
  accesses to caller objects are not ordered by the key (2.6). A foreign component's own calls on a stream a unit uses
  perform the same operations where the pinned runtime takes or releases the lock (a foreign `fwide` query takes none), as its allocation calls do (below). The
  lock's internals are a `docs/TRUST.md` premise, not modelled;

## 2. Stream calls (to replace 2.6's stdio refusal)

- **streams.** The stdio contracts give their POSIX/C17 results, and
  the lock is 2.2's `stream s` key, its internals a premise in
  `docs/TRUST.md`. **`Intake` refuses a unit that calls `flockfile`, `ftrylockfile` or `funlockfile`, or a stdio function whose name ends in `_unlocked` (`getc_unlocked`, `putc_unlocked` and the like), or GNU `__fsetlocking`, which can turn a stream's locking off, or takes their address** (the 2026-12-17 narrowing ruling), a completeness gap. **`Intake` also refuses a unit that calls, or takes the address of, `fwide` or a wide-oriented stream function: `fgetwc`, `getwc`, `fgetws`, `fputwc`, `putwc`, `fputws`, `fwprintf`, `fwscanf`, `vfwprintf`, `vfwscanf`, `getwchar`, `putwchar`, `wprintf`, `wscanf`, `vwprintf`, `vwscanf` and `ungetwc`** (the round-136 ruling), so a unit byte-orients streams only, by byte I/O, and never requests or queries orientation (the pinned glibc's tracking differs from 7.21.2p4–5; `perror` keeps its orientation-dependent path, 2.2); a completeness gap; so every stream call a unit makes takes the stream's lock where the pinned glibc does (7.21.2p7–8), 2.2's `stream s` key with its exceptions (#422); `fflush(NULL)` takes the streams' keys one at a time, acquiring, flushing and releasing each (7.21.5.2p3). **`Intake` also refuses a unit that calls `setbuf`, or `setvbuf` with a buffer argument that is not a null pointer constant, or the POSIX and GNU functions that put a stream over or buffer it in caller storage (`fmemopen`, `setbuffer`) or publish its own growing buffer through caller objects on a flush or close (`open_memstream`, `open_wmemstream`), or takes their address** (the same ruling's principle, rounds 121 and 124), so no stream buffer is program storage the race check sees; a completeness gap. **`Intake` also refuses a unit that forms an lvalue of type `FILE` or converts a `FILE *` to another object pointer type, `void *` included** (round 134), so no unit reads or writes a stream's control object, which is the runtime's (7.21.3p6); a completeness gap. **A stream a foreign component creates over storage a unit can reach** (`fmemopen` on a unit's buffer, say), or whose flush or close writes, through a destination installed in the stream, objects a unit can reach (a foreign `open_memstream` given a unit's size slot; the calling thread's `errno` is no such destination), is outside that premise, and so is one whose locking a foreign component turned off (`__fsetlocking`): a unit's stream call on it is `envBad` (`docs/TRUST.md`).
  **A stream call's accesses to caller objects are not ordered by the
  key**: the string `fputs` or `puts` reads, `fread`'s buffer and the
  `int` of `%n` race as ordinary accesses with any access not otherwise
  ordered with the call, since the pinned glibc makes some of them
  outside the lock (`fputs` reads its string before it locks). A stream call's access to the calling thread's `errno` is one of them, its slot private or shared (2.3). They
  are recorded when they occur, on the calling thread's clock without
  the key's acquire, whose import takes effect at the call's exit, and
  the key's release publishes the thread's clock at the call's entry, so
  neither orders them; the code after the call is ordered after them by
  program order. This is
  sound wherever glibc makes them, and which side of the lock each
  function's accesses fall on is not modelled. *Less defined than C17
  (7.21.2p7–8): blocking* #420 (`docs/C-SEMANTICS.md`'s less-defined
  table).

## 3. The witness and the corollary

- **3.1's witnessed edges** add the stream lock's release at one
  locking call's exit before its acquire in the next, when that call
  obtains the lock, 7.21.2p7–8, which orders the accesses before and
  after the calls, not the calls' own caller-object accesses (section
  2). A stream call's acquire selects every release on its `stream s`
  key, as a mutex lock does (section 1).
- **6.2's C17 witnesses** add a locking stream call's `syncRel` on its
  `stream s` key before the next call's `syncAcq` on it, both calls ones
  that read, write, position or query the position of the stream
  (7.21.2p7–8: not a `fileno`, which takes no lock and has no 7.21.2p8
  edge; not for their caller-object accesses, section 2, and not
  `fflush(NULL)`'s phase on a stream 7.21.5.2p2 does not require it to
  flush, which is unwitnessed).
- **6.2's stated restrictions** add a race on a stream call's
  caller-object access that the stream's lock would order, #420; and one
  in which restoring the 7.21.2p8 edges of the calls section 1 lists as
  taking no lock would change its set of violating pairs or their
  classification, an atomic read's eligible writes, or the coherence of
  a modification order, #422.
- **2.3's `errno`**: a stream call's accesses to the calling thread's
  private `errno` slot take section 2's clock and recording rule for
  caller-object accesses (#420), private or shared; a later output that
  depends on `errno`, such as `perror`'s, is constrained by `tlsPriv`'s
  read bytes.
- **2.5's lift**: a locking stream call's `stream s` operations are
  among those that make a call take its C4c contract in place of the
  lifted one.
- **12's decision-72 follow-ups** add: the 7.21.2p8 edge for the stream
  calls the pinned glibc completes without the lock (#422, section 1);
  stream-call caller-object accesses ordered by the stream's lock where
  glibc makes them under it (#420, section 2), which lifts the
  restriction only for those: an access glibc makes before it locks
  (`fputs`'s string read) stays unordered, so #420's blocker needs, for
  that remainder, a tested refusal or the semantic fix. C6's gate lists
  #420 and #422 among its decision-72 blockers.

## 4. The less-defined rows (to join `docs/C-SEMANTICS.md` and `docs/design/C17-PROFILE.md`)

| Threads (planned, milestone 10) | 7.21.2p7–8 | blocking: #420. A stream call's accesses to caller objects are not ordered by the stream's lock; the pinned glibc makes some of them under the lock (CONCURRENCY-STDIO.md 2) |
| Threads (planned, milestone 10) | 7.21.2p8 | blocking: #422. A program whose set of violating pairs or their classification, or whose modification-order coherence, depends on a 7.21.2p8 edge from a stream call that reads or writes the stream and that the pinned glibc completes without the lock (a zero-size `fread` or `fwrite`, `fgets` with `n` at most 1, `ungetc(EOF, s)`, `perror` on its temporary-stream path) is `wrong`, and an atomic read whose eligible writes that edge would narrow may return an older value: those calls neither acquire nor release the stream's lock (CONCURRENCY-STDIO.md 1; `fileno` also takes none, but 7.21.2p8 gives it no edge) |

The matching `docs/design/C17-PROFILE.md` bullets name the same two
restrictions, blocking on #420 and #422.

## 5. Premises, completeness and sources

**`docs/TRUST.md`**, in the environment premises' runtime-internal list
(Part B keeps only the exit-time flushing clause):

  - **stdio internals**: no stream a unit operates on is backed by storage a
    unit can reach, or writes objects a unit can reach on a flush or close through a
    destination installed in the stream (a foreign `fmemopen` on a unit's buffer, or `open_memstream` given a
    unit's size slot, is `envBad`; the calling thread's `errno` is no such destination);
    each stream's internal lock is the acquire and release on its
    `stream s` key, which a stream call performs exactly where the pinned
    glibc locks (the calls that complete without the lock are listed at
    CONCURRENCY.md 2.2's `stream s` key, #422)
    (the units call no `_unlocked` one and install no buffer of their own,
    CONCURRENCY.md 2.6), and makes those calls' accesses to the stream's
    own state race-free with each other (7.21.2p7–8), except that `perror`
    reads `stderr`'s orientation without the lock, and its temporary-stream path sets `stderr`'s error indicator without it; their accesses to
    caller objects are not ordered by it (CONCURRENCY.md 2.6, #420); a foreign
    component's own calls on a stream a unit uses take the same lock
    exactly where the pinned glibc does, recursively (a foreign `flockfile` held across a call into a unit
    is the outermost hold, CONCURRENCY.md 2.2);
    every stream a unit operates on keeps that locking, a foreign-supplied
    one included (a foreign `__fsetlocking` that turns it off is `envBad`); no foreign component wide-orients a stream a unit operates on or reports its orientation to a unit (CONCURRENCY.md 2.6's wide-stream refusal; doing so is `envBad`); the lock's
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
7.21.5.6 define the first two); and forming an lvalue of type `FILE`
or converting a `FILE *` to another object pointer type (6.2.6.1p4
permits it).

**`docs/SOURCES.md`**: the POSIX.1-2017 row's XSH pages of `flockfile`
(with `ftrylockfile` and `funlockfile`), `fmemopen` and
`open_memstream` (with `open_wmemstream`); the glibc row's `_IO_fputs`
(its string's `strlen` at `0x77c64` before the stream lock at
`0x77c90`; `puts` likewise at `0x79213`: #420), and the sections used
for #422 (`fileno`, `fread`/`fwrite`, `fgets`, `ungetc`, `perror`).

## 6. Deferred to implementation (carried from Part B's list)

- Round 136, part 2 #4: section 2's `fflush(NULL)` phases are the pinned runtime's; C17 7.21.5.2p2–3 requires only the output and update streams' flush.
- Round 136, part 2 #13: `docs/COMPLETENESS.md`'s `_unlocked` census names POSIX's four (`getc_unlocked`, `getchar_unlocked`, `putc_unlocked`, `putchar_unlocked`) and the glibc extensions as such.
- C6 or its successor: intake test plus mutant for the wide-stream refusal (section 2).
- Round 138, part 2 #13: `docs/SOURCES.md`'s glibc row lists `fileno`, `fread`/`fwrite`, `fgets`, `ungetc` and `perror` among the sections used, for #422.
