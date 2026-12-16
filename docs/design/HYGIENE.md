# Proof hygiene

PLAN.md (*Testing*, item 11) asks for four proof-hygiene checks on the main
theorems. All of them read the list of main theorems from
`scripts/main-theorems.txt` (one `MODULE NAME` per line, parsed by
`scripts/main-theorems.sh`), so adding a theorem there brings it under
every check. Until milestone 3 states the refinement and totality theorems
in `VerifiedCCSpec/Correctness.lean`, the list holds the spike's end-to-end theorems
`spike_correct`, `spike_no_stuck` and `tiny_spike_correct`
(`VerifiedCC/Spike/EndToEnd.lean`). Each check has a self-test that shows
it can fail. Times are on the development machine, after `lake build`.

| Check | Script | Runs | Time |
|---|---|---|---|
| Axioms | `scripts/check-axioms.sh` | CI, nightly | about 20 s |
| Independent kernels | `scripts/kernel-check.sh` | nightly (`kernel` job) | about 2 min, 2.5 min with `--paranoid` |
| Statement dependencies | `scripts/statement-deps.sh` | CI, nightly | about 30 s |
| Native primitives | `docs/TRUST.md`, section 1 | review | not yet needed |

## Axioms

`scripts/CheckAxioms.lean` imports the theorems' modules and runs Lean's
`collectAxioms` on each: only `propext`, `Classical.choice` and
`Quot.sound` are allowed, so `sorryAx` and `Lean.ofReduceBool`
(`native_decide`) are refused. The self-test uses a probe module with a
standard-axiom theorem, a theorem using a declared axiom, a `native_decide`
theorem and a missing name. `scripts/audit.sh` checks the same over every
tracked module, and nanoda (below) refuses any other axiom in the exported
closure, independently of Lean's `collectAxioms`.

## Independent kernels

`scripts/kernel-check.sh`:

1. exports the declaration closure of the main theorems with the
   toolchain's `leanexport` (`leanexport MODULES -- NAMES`, NDJSON format
   3.1.0). The closure is every declaration the theorems mention,
   transitively: definitions, inductive types with their constructors and
   recursors, axioms, the theorems used in the proofs and the statements
   themselves (about 14,500 declarations, 134 MB, 8 s);
2. checks the export with
   - **nanoda** (`nanoda_bin`, a kernel written in Rust, with the Nat and
     String extensions), configured to permit only the three standard
     axioms with a hard error on any other, and to pretty-print each main
     theorem back from the export; the script requires each to be printed
     and the "no errors" line (about 8 s);
   - **lean4lean** (`lean4lean --import`, a kernel written in Lean,
     independent of the C++ kernel) (about 60 s);
   - **Lean's own kernel**, replaying the export into a fresh environment
     (`leanchecker --from-export`) (about 27 s), and with `--paranoid` also
     `leanchecker-paranoid` (about 40 s);
3. self-tests on a probe module: each kernel accepts a good theorem
   (`12345678901 + 1 = 12345678902 := rfl`) and rejects the same export
   with the statement's literal changed to `12345678903` (with `--paranoid`
   the paranoid checker too, so the nightly run shows that it rejects a
   bad export; PR 10's third review); nanoda rejects a
   theorem proved by a declared axiom, and the script notices a theorem
   missing from the export.

All the tools ship with the pinned toolchain; their upstream commits are
in `docs/TOOLCHAIN.md`, *Proof checkers*. The script checks the nanoda
version and the export format, and stops if they change. Nothing is
fetched, so there is no `tests/MANIFEST` record. The check runs nightly
because of its cost; it can run in `ci.yml` too if that becomes
worthwhile.

What it establishes: every one of the kernels accepts the exported
closure, so the main theorems hold unless every kernel is unsound, or the
export misrepresents the environment (`leanexport` is trusted;
`docs/TRUST.md`, section 1).

`lake check --paranoid` runs the same tools, but builds and exports the
whole project inside a `bwrap` sandbox meant for untrusted code. The code
here is the repository's own, the export of the default targets is far
larger than the theorems' closure, and `bwrap` is not on every runner, so
the script invokes the tools directly, with the configuration Lake uses.

## Statement dependencies

PLAN.md (*The correctness theorems*) requires a CI script that lists the
constants the statements depend on and fails if the set changes.
`scripts/StatementDeps.lean` (run by `lake env lean --run`, so no Lake
target) computes, for each main theorem, the closure of its *type* under:

- a definition or opaque constant: the constants of its type and body;
- an inductive type: its type, its constructors and its mutual block; a
  constructor or recursor: its type and its inductive type;
- an axiom or `Quot` primitive: its type.

The list starts with the theorem itself, `NAME statement FINGERPRINT
MODULE`, fingerprinting its universe parameters and type only, never its
proof: a statement change over the same constants (an added hypothesis
identical to the conclusion, say) changes it (PR 10, second review).
Other theorems are not followed or listed: by proof irrelevance no proof changes
what a statement means, so the list is stable under proof refactoring.
Each constant is listed as `NAME KIND FINGERPRINT MODULE`, sorted by name.
The fingerprint is the SHA-256 digest (64 hex digits; SHA-256 written in
Lean in `scripts/StatementDeps.lean`, checked against the FIPS 180-2
examples by `--selftest`, which the script runs) of a canonical structural
encoding of the constant: its kind, universe parameters, type and body,
and for inductives and constructors their mutual block, constructor list
and arities. Expressions are encoded with constants by name and universe
levels, binder types and binder info, de Bruijn indices, literals in full
and projections, in post-order with references to equal subterms already
encoded, so the encoding is linear in the size of the term's DAG and a
decoder could rebuild the term from it. A changed definition body is
therefore a change even when the names stay the same. Until PR 10's third
review the fingerprint was Lean's `hash Expr`, a cached 32-bit hash: on
the pinned toolchain the definitions `116525` and `190205` (with theorems
`probeK = 116525` and `probeK = 190205`) gave byte-for-byte identical
listings; the self-test now checks that they differ. Binder names and
metadata are not encoded (sharing is decided by `Expr.equal`, which does
compare binder names, so a renamed binder may change a fingerprint: a
false alarm, on the safe side). Proofs inside
definition bodies (termination arguments, subtype witnesses) do, so such a
change is reported too: a false alarm, on the safe side.

### Statements not yet proved

The milestone-3 theorems are stated in `VerifiedCCSpec/Correctness.lean` as
definitions of their statements (`TotalStatement`, `RefinesStatement`,
`NoStuckStatement`, `SafeStatement`), until the lanes' lemmas prove them
(PLAN.md forbids a placeholder theorem). `scripts/main-statements.txt`
lists them (same format as `main-theorems.txt`), and only
`statement-deps.sh` reads it: for a definition whose type ends in `Prop`,
`StatementDeps.lean` starts the closure from its type and value (the
definition itself is not listed), so their dependencies are tracked from
now on, with golden files like the theorems' (self-tested: a statement
definition's changed dependency is reported). Each takes the compiler as
a parameter (`compile : Compiler`, in `LinkedFrom compile …` or
`compile o p = .ok obj`), so no compiler constant is in their closure
and nothing is elided. When a statement is proved, the
theorem is listed in `scripts/main-proved.txt` (`MODULE NAME STATEMENT`),
which `check-axioms.sh` and `kernel-check.sh` read, and its statement
stays in `main-statements.txt`: `statement-deps.sh` does not start from
the theorem, whose type is the statement applied to the compiler
(`scripts/main-compiler.txt`: `Compile.compileObj`), whose body is not
the statement's. `check-axioms.sh` checks that each listed
theorem's type is its statement constant applied to that compiler
(`scripts/CheckStatementType.lean`), so the statement tracked is the one
proved, of the compiler the driver runs: `compileObj` is exactly
`compileUnit` with `Obj.toObject`, the driver's `CUnit.compileProgram`
returns `compileUnit`'s object unchanged (`CUnit.compileProgram_eq`,
whose type is the committed statement, of the committed shape), the
driver's `CUnit.emitText` prints that object (`emitText_eq`), and the
`main` of the lakefile's `lean-cc` reaches the compiler only through
`compileProgram`, with its emission path `compileToAsm` reaching
`emitText` (docs/TRUST.md, *The compiler the theorems are about*; PR
#96's first and second reviews). Its self-test refuses a listed theorem with a
non-standard axiom, one whose type is the statement unfolded, one of
another statement, a statement that is not a `Prop`, and, with a
compiler, a theorem about another compiler, a statement that is no
predicate of a compiler, a compiler that is not exactly its entry point
forgotten, a driver theorem of another type, a driver that mentions the
entry point but returns another result, a driver statement whose right
side does not use the entry point or whose left side is not the driver,
a driver theorem with a non-standard axiom or missing, a driver
statement with an impossible hypothesis, an unused `let` or arguments
not forwarded, an emission statement about another function, an
executable that runs the entry point besides the driver (directly or in
a `partial def`), never reaches the driver or the emission path, or runs
a check not allowed, an emission path that does not reach the emission,
an exe line that does not match the lakefile's executable, a
`lakefile.lean` beside `lakefile.toml`, a root module without `main`, a
decoy (the root's `main` does not compile, a helper of the same module
does), and malformed compiler files (incomplete, a key twice, an
unknown key);
each refusal must be for its expected reason, which it prints. The
probes are compiled in a private scratch directory, with their own
lakefile, not in the checkout. One
probe pins a known gap: an emission path that runs the emission aside
and writes other text passes (no data flow is checked). It also cross-checks the
lists (PR 21's second review): `main-proved.txt` is not empty, every
proved row's statement is listed in `main-statements.txt` (so
`statement-deps.sh` tracks the statement proved, not an older one), and
every statement of `main-statements.txt` has a proved theorem or is
listed in `scripts/main-unproved.txt` (intentionally unproved, then not
proved; `TotalStatement` for now). A new statement is added to
`main-unproved.txt` until it is proved. Its self-test refuses an empty
proved list, an untracked proved statement, an uncovered statement, a
proved statement listed as unproved, and an unproved entry that is no
statement.

### Elided bodies

The statements of `spike_correct` and `spike_no_stuck` mention the code
generator only in the hypothesis `compile (...) globalAddr = .ok out`: they
hold of whatever it computes. Following its body would make every
code-generator change a statement change. So
`tests/statement-deps/elided.txt` names, per theorem (`THEOREM CONSTANT`
lines), constants listed with kind `elided`, by name and type fingerprint
only, whose bodies are not followed; for these two theorems,
`Codegen.compile`. The types they mention (`Prog`, `Output`, ...) are
still followed. An elided constant may occur only in the statement itself,
or in a *statement wrapper* that elides it too: a tracked statement (a
definition named in `elided.txt`) of which the statement is an
application, the wrapper occurring only as the head (or one such wrapper
is, in turn; `StatementDeps.wrapped`), and used by no listed definition
that is not a wrapper (PR #43's first review: `¬ S`, or `S` reached
through a semantic predicate, is not a wrapper path). Each wrapper may
occur exactly once in the listing, as the head of the value of the
statement or of the wrapper before it: an occurrence in an argument, a
binder type or another definition is refused (PR #43's second review;
self-tested with two wrapper levels, `probeMid (¬ probeStmt …)`, and a
binder type). The wrappers are only those up to the last that elides
something the statement elides: a statement that elides nothing lists
every body and inherits nothing, so it is not refused. An inherited
elided constant (one a wrapper elides) may not occur directly in the
statement, nor in a wrapper before the first that elides it: such a use
is semantic, so the listing is refused (PR #43's third review:
`Top := Inner (fun _ => impl 0 = 0)`, self-tested). The retained type of
an elided definition is checked the same way: a wrapper there is a use
outside the wrapper path (PR #43's fourth review, self-tested). If any other
listed definition uses it, its body matters and the listing fails
(self-tested, also for the semantic arguments of a wrapper, which are
followed). The wrapper case is a statement that unfolds to another
(issue #27; self-tested: a nested statement's elided body may change;
without the inner statement's own elision the listing is refused). The
milestone-3 statements used it until they took the compiler as a
parameter (`TotalIntakeStatement compile := TotalStatement compile …`);
they elide nothing now. So `tiny_spike_correct` elides nothing: its statement is
about `CodegenProof.tinyOut`, the code `compile` produces for `tinyProg`,
and its list includes the whole code generator. The elision list is part
of what the reviewer reviews: eliding a semantic definition would hide
it. Whether `compile ... = .ok out` can hold is the totality theorem's
concern (and, for the spike, `tiny_spike_correct`'s).

`ConstProp.transfProg` is *not* elided, although it is a compiler pass:
`spike_correct` also uses it outside the success hypothesis, in
`Bridge.InitRel (ConstProp.transfProg fm P) ...`, where its body matters
(the relation reads the transformed program's globals). So a change to
constant propagation is, for now, a statement change. Milestone 3's
statements should use the compiler only inside the success hypothesis,
and then elide its entry point alone.

### The golden files

The lists are committed as `tests/statement-deps/<NAME>.txt` (the
statement and 2,664, 2,664 and 2,829 constants, from Lean core, `Std`, Kraken and this
repository's semantics).
`scripts/statement-deps.sh` recomputes them and fails on any difference,
printing the changed lines and the reason a change needs human review
(PLAN.md, *Ground rules*, "Changes that wait for the human"): update the
documentation of the trusted base to match, run
`scripts/statement-deps.sh --update`, commit the golden files with the
change, and label the PR `needs-human-review`. `--update` writes each
golden file at its exact path and fails if that path is a directory (PR
10's third review: `cp` into it used to succeed) or a symlink, or if the
golden directory itself is a symlink (PR 10's fourth review: `cp -T`
followed the link and wrote outside the golden directory). A toolchain or Kraken bump
that changes a definition in the closure fails the check too, which is
intended: the reviewer sees exactly which trusted definitions changed.
The self-test runs the listing on probe modules and checks that a changed
semantic definition, a new dependency, an added hypothesis over the
same constants, a changed literal whose 32-bit hash collides and a
changed binder info are reported, that a changed
proof and a changed elided body are not, and that an elided constant used
by a listed definition is refused.

### Renames

A rename of trusted definitions (the intake's "…1" names, say) changes
every golden file it reaches: the names, the module column, and the
fingerprint of every constant that refers to a renamed one, since names
are part of the encoding. Such a diff cannot be reviewed line by line.
`scripts/rename-equiv.sh OLD_REV MAP` reviews it as a rename instead: it
extracts `OLD_REV` (the tree before the rename) into a private scratch
directory, builds its main theorems' modules there, lists its statements
with this tree's `StatementDeps.lean` and the map applied (`--rename=MAP`)
and requires exactly this tree's golden files: the same files, byte for
byte, and the same elisions. The map (lines `name OLD => NEW`,
`module OLD => NEW`, `string OLD => NEW`; `StatementDeps.lean`, *The
rename map*) renames constants by name prefix, so a namespace's auxiliary
constants follow it, the module column likewise, and substrings of string
literals (a diagnostic id, a message): a string rule changes text the
definitions compute with, so it is part of what the reviewer reads, with
the map itself. A map that gives two different names one name is
refused, across everything listed together: the statements, the
constants of all their listings and the elisions (PR #124's first
review), and before any file is written; so is a rule whose name does not
read back as itself (`.`, `a..b`). The golden `elided.txt` must be there,
each row `THEOREM CONSTANT`. So the reviewer of a rename reads the map, and `rename-equiv.sh`
shows that the trusted base changed by nothing else. Its self-test
(`--selftest`, run by tests/run.sh) builds probe libraries in a scratch
directory and checks that a rename (names, auxiliary constants, module,
strings) passes and that the unrenamed tree, a planted change of a
definition body, a string the map does not rename, a map missing a rule
or merging two constants, a malformed map (with `.` or `a..b` as a name
too), changed, missing or malformed elisions, a golden file without a
renamed counterpart (or the reverse), and two independent statements, or
constants of two independent listings, renamed to one name fail, each for
its reason.

## Native primitives

The fourth item, the inventory of native primitives reachable from the
compiler executable, is not needed yet: the executable does not run the
verified code generator (`docs/TRUST.md`, section 1). It is added when it
does, in milestone 3.
