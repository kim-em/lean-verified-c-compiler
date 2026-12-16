# Mutation checks of the semantics

PLAN.md (*Validation*) asks for mutation testing of the semantics and the
target lifting: deliberate bugs, injected one at a time, that the
regression tests must catch. `scripts/mutation-check.sh` does this.

## How it runs

For each mutation the script copies the repository (tracked files,
untracked files that are not ignored, and `.lake`) to a scratch directory,
replaces a short distinctive piece of text in one definition, runs
`lake build` of the module holding the named regression test, and reports:

* `KILLED`: the build fails with an error inside the named test (the only
  passing result);
* `ELSEWHERE`: the build fails, but not in the named test (something
  upstream, typically a proof, rejects the mutant first, so the test is
  never reached);
* `SURVIVED`: the build succeeds;
* `NOPATCH`: the text to replace does not occur exactly once (the
  definition changed; update the mutation);
* `COPYFAIL`: the mutant's scratch copy could not be made of private
  files (see below);
* `NOSPAN`: the named test's span cannot be determined (see below;
  normally refused as a setup error before any mutant runs).

The copies share no file with the working tree or with each other: the
baseline copy and every mutant's copy of it are made with every symlink
copied through, as the real files and directories it points to. A
symlinked `.lake` or `.lake/build` (e.g. pointing at a shared build
cache) therefore becomes a private writable build directory, and a
mutant's `lake build` cannot write its outputs into the shared target,
the baseline or another mutant (twenty-first review). A dangling or
cyclic symlink is refused with a clear error (exit 2 for the baseline),
and each copy is checked to contain no symlink.

"Inside the named test" means inside its span: from the line declaring it
(after any attributes and modifiers such as `@[simp] private`, at any
indentation) to the next line, outside block comments and string
literals, that starts a command. Lean ignores indentation between
commands, so two kinds of line end a span:

* a line in column 0 that is not a continuation of the declaration (a `|`
  match arm, `where`, `termination_by`, `decreasing_by`, a `deriving`
  clause, `with`, `by`, `:=`, a closing bracket, a `--` comment or a
  plain `/-` comment). Any other column-0 line starts a command
  (`opaque`, `axiom`, `instance`, `#guard`, a doc comment, `namespace`,
  `set_option`, a modifier, `macro`, ...), so no list of commands is
  needed there (twenty-first review; before it, a list of commands missed
  `opaque` and others, and `/--` doc comments);
* an indented line whose first token, after any `@[...]` attributes and
  modifiers, is a keyword that only starts a command: `theorem`, `def`,
  `opaque`, `axiom`, `instance`, `example`, `structure`, `namespace`,
  `section`, `end`, `mutual`, `variable`, `universe`, `attribute`,
  `macro`, `syntax`, `notation`, `elab`, `deriving instance`, ...
  (`COMMAND` in the script). No term, tactic or clause of a declaration
  starts with one (twenty-second review: an indented `opaque` after the
  named theorem used to stay in its span, so an error there was
  `KILLED` instead of `ELSEWHERE`).

No list of commands is complete (twenty-fourth review: an indented
`register_option` was not in it, so an error there was credited to the
named test). So an indented line inside the span whose first token is
shaped like a command keyword (ASCII lowercase letters and `_`, possibly
ending in `!`, `?` or `%`, as every command of Lean, its standard library
and this project begins, if it does not begin with one of the ambiguous
tokens below; the project declares no command syntax) is refused unless
the word is a known term or tactic word (`CONT_WORDS`: `have`, `simp`,
`exact`, `fun`, ..., none a command keyword) or is followed on the line
by an operator, a closing bracket or `:=` (`s = ...`, `h ▸ ...`,
`forall_eq]`, `aux := 0`), which no command keyword is followed by.
Identifiers with an uppercase letter, a digit, a dot or a subscript
(`X64.Step`, `letI`, `ret32_plain`) are never command keywords. A word not
known is not guessed at: the span is refused (setup error, `NOSPAN`) and,
if the word is not a command, it is added to `CONT_WORDS` by hand. The
first token is a maximal run of identifier characters (letters, digits,
`_`, `'`, `!`, `?`, `%`, `#`, `.`): any other character ends it, a comment
delimiter (`/-`, `--`) or an operator written directly after the word
included (twenty-fifth review: `run_cmd/- c -/` was taken as one token,
not shaped like a keyword, so the line was accepted), and what follows
is then judged like any other following character. A
command beginning in the middle of a line, after another token, is not
detected; the test files begin every command on its own line.

A line is judged by its first token after any leading plain block
comments (nested, possibly several, possibly closing on a later line),
as if that token began the line: in column 0 if the line where the
comments began does, indented otherwise. So `/- note -/ opaque other`
ends the span (twenty-third review: before it, such a line was read as a
comment, a continuation, and an error in `other` was `KILLED`); a line
that is only comments continues it. A span that runs into a block
comment (or string) never closed by the end of the file has no
determinable end and is refused like an ambiguous line.

An indented line that may start either a command or a part of the
declaration (`open ... in` and `set_option ... in`, which are also
tactics and terms; a `/--` or `/-!` comment, `@[...]` or a modifier
alone, which may begin a structure field; a `#` command such as
`#guard`, which may also be a tactic) is not guessed at: if one occurs
inside a named test's span, or the test's name is declared more than
once or not at all, the script refuses to run (setup error, exit 2,
before any mutant is built), and a mutant's classification reports
`NOSPAN`. The test files are written so that this does not happen (none
of the current named tests needs it). An error in the following
declaration, whatever it is, is thus never attributed to the named test.
`tests/mutation_check_test.py`, run by `tests/run.sh`, tests the span
classifier (an `opaque` after the named theorem, in column 0 and
indented; every kind of command, in column 0 and indented; the
continuations, comments and strings; commands, continuations and
ambiguous tokens after leading block comments; the refused ambiguous
lines, duplicate names and unterminated comments; indented uncommon
commands such as `register_option`, `declare_syntax_cat`, `add_decl_doc`,
`initialize`, `builtin_initialize`, `run_cmd` and `#check`, also with a
comment delimiter or other non-identifier character written directly
after the word (`run_cmd/- c -/`, `run_cmd-- c`), and the
tactic, term and identifier lines that continue a span) and the private copies (a symlinked `.lake/build`, a
dangling symlink).

Before the mutations, the unmutated copy must build every test module
(`BASELINE`). The working tree is never modified. `--full` also runs a
full `lake build` of each mutant and lists the other files with errors;
`--list` lists the mutations; `-j N` sets the number of mutants built in
parallel (default 4); `--keep` keeps the scratch directory and build logs;
mutation identifiers as arguments select a subset.

It is not part of `tests/run.sh`. On a built tree it takes about 75
seconds with `-j 4` on a developer machine (each X64 mutant named against
`Guard.lean` rebuilds the codegen proofs, about 30 seconds), and about 3.5
minutes with `--full`.

CI runs it nightly: the `mutation` job of `.github/workflows/nightly.yml`
(hosted `ubuntu-latest`, on `schedule` and `workflow_dispatch` only, with
read-only permissions) sets up elan and the Lake cache as `ci.yml` does,
runs `lake build`, then `scripts/mutation-check.sh -j 4`. Expect a few
minutes for the mutations on a hosted runner's four slower cores, after a
`lake build` that takes a few minutes with a warm cache and much longer
with a cold one; the job's timeout is 60 minutes.

## Where the tests live

The bridge proofs (`Spike/Bridge/*`) reject nearly every change to the
source definitions, so a test behind them (`Spike/Examples.lean` imports
`Bridge.Proof`) is never reached by a source mutant: in a first run every
source mutation named against `Examples.lean` was `ELSEWHERE`. The tests
the source mutations name are therefore in `Spike/SemTests.lean`, which
imports only `Spike.Lang`, and checks the definitions directly. Likewise
`Spike/TargetTests.lean` imports only `Target.X64`. The machine-level
guard checks of `CodegenProof/Guard.lean` sit behind the codegen proofs,
which survive the X64 mutations named against them.

A mutation must keep the mutated file itself compiling: `Spike/Mem.lean`
proves `reveal_of_consistent` from `Consistent` and `ValidAddr`, so a
change to one of their clauses that this proof does not survive (for
example making overlapping live blocks need not be disjoint) is rejected
by Mem.lean itself, and is replaced here by a change the proof survives
(`mem-lifetime`), or by the same change to both definitions (`mem-nowrap`,
`mem-nonzero`).

## Mutations and results

Run of 2026-12-12 (`scripts/mutation-check.sh -j 4`): 22/22 killed by
their named test, in 50 s. The last column comes from `--full` runs (210 s
for the first 19; the three review-7 mutations were run with `--full`
separately). The
last column is what else rejects the mutant in a full build: "none" means
only the named test (and the tests in the same file) catches it, so the
test is the only thing standing between that bug and the semantics.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mem-align` | Mem | `blockAlign` 8 → 1: blocks need no alignment | SemTests `one_byte_no_alias` | Bridge/Invariant, CodegenProof/Bnd |
| `mem-nowrap` | Mem | `Consistent`, `ValidAddr`: a block may run past `2 ^ 64` | SemTests `huge_unplaceable` | Bridge/Ops |
| `mem-nonzero` | Mem | `Consistent`, `ValidAddr`: a block may be at address 0 | SemTests `no_block_at_zero` | Bridge/Ops |
| `mem-lifetime` | Mem | `lifetimesOverlap`: a dead block overlaps nothing | SemTests `dead_block_constrains` | Bridge/Ops |
| `mem-constraints` | Mem | `Consistent`: recorded comparisons do not constrain it | SemTests `observed_eq_constrains` | Bridge/Ops |
| `mem-observe` | Mem | `observe` records nothing | SemTests `observed_eq_constrains` | Bridge/Proof |
| `lang-scope` | Lang | `Step.scope`: placement premise weakened to `… ∨ True` | SemTests `huge_scope_only_ub` | Bridge/Proof |
| `lang-readok` | Lang | `ReadOK`: read need not see the source's byte (`… ∨ True`) | SemTests `env_read_sees_byte` | Bridge/Access |
| `mem-commit` | Mem | `commit` records no pick (review 7) | SemTests `amb_copy_sub_only_ub` | none |
| `mem-bumpamb` | Mem | `bumpAmb`: casts get no fresh ambiguity identifier (review 7) | SemTests `amb_recast_sub` | none |
| `lang-ret-order` | Lang | `Step.retTop`: objects die before the value is converted (review 7) | SemTests `ret_local_top` | Bridge/Proof, ConstPropProof |
| `x64-stackop` | X64 | `StackOp`: an operation that accesses memory away from its operands (`movs`, `stos`; until review 18 also `btc [m], r`) is a stack access (until review 15: every operation other than the listed ones, killed by `add_not_stackInstr`) | TargetTests `nonOperand_not_stackInstr` | none |
| `x64-onstack` | X64 | `OnStack`: any base register | Guard `load_guard_stuck` | TargetTests |
| `x64-call-explicit` | X64 | `ImplicitStackFault`: any fault of `call` | Guard `callMem_load_stuck` | none |
| `x64-ret-implicit` | X64 | `ImplicitStackFault`: no `ret` case (review 6) | Guard `ret32_load_guard` | none |
| `x64-pop-addr` | X64 | `ImplicitStackFault`: any fault of `pop` | TargetTests `popMem_store_not_stack` | none |
| `x64-push-addr` | X64 | `ImplicitStackFault`: any fault of `push` | TargetTests `pushMem_load_not_stack` | none |
| `x64-first-unmapped` | X64 | `FirstUnmappedInGuard`: earlier bytes need not be mapped | Guard `load_below_guard_stuck` | TargetTests |
| `x64-guard-lo` | X64 | `FirstUnmappedInGuard`: no lower bound `guardLo` | TargetTests `unmapped_below_guard` | CodegenProof/Steps |
| `x64-fault-kind` | X64 | `GuardFault`: every fault kind | TargetTests `only_unmapped_faults` | none |
| `x64-exec-hi` | X64 | `Image.canExec` (`Image.perms` until review 14): exec bound `codeHi` dropped | TargetTests `exec_refuses_past_codeHi` | CodegenProof/Compile |
| `x64-exec-wrap` | X64 | `Image.canExec` (`Image.perms` until review 14): exec span may wrap (`lower ≤ upper` dropped) | TargetTests `exec_refuses_wrap` | CodegenProof/Compile |

Seventh review, target side (`scripts/mutation-check.sh -j 4 --full` on
these four: 4/4 killed, 86 s; the whole list without `--full`: 23/23
killed, 80 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-callmem-stack` | X64 | `StackOp`: no memory forms of `call` and `jmp` (since review 15 in `Operation.memOperands`: `call` with a memory target has `none`, `jmp` no operand) | Guard `callRsp_load_guard` | TargetTests |
| `x64-jmpmem-stack` | X64 | `StackOp`: no memory form of `jmp` (since review 15: `Operation.memOperands` gives `jmp` no operand) | TargetTests `jmpRsp_stackInstr` | none |
| `x64-extcall-slot` | X64 | `Step.extCall`: no mapped return slot needed (the premise saving the return address becomes `True`, so the address is also unconstrained; since review 12 the constructor keeps its arity) | TargetTests `extCall_needs_return_slot` | CodegenProof |
| `lift-one-choice` | Lift | `Out.undefined`: only the choice `from_hash 0` (with `Out.exists` and `Out.all_of` adjusted so `Lift.lean` builds) | TargetTests `undefined_all_choices` | CodegenProof/Wp, Target/Loaded |

Eighth review, source side (`scripts/mutation-check.sh -j 4 --full
mem-ptrwhole`: 1/1 killed, 53 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mem-ptrwhole` | Mem | `Decode`: the premise `wholePtr bs = none` of `ptrInts` weakened to `… ∨ True`, so a whole pointer may also be reloaded as a fresh integer-to-pointer cast (until review 12: `ptrWhole` removed, which changed the constructors) | SemTests `held_reload_sub_only_ub` | Bridge/Access |

Eighth review, target side (`scripts/mutation-check.sh -j 4 --full
x64-extret-reload x64-extcall-slot`: 2/2 killed, 33 s; the whole list
without `--full`: 27/27 killed, 75 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-extret-reload` | X64 | `Step.extRet`: resume at the address the slot holds after the environment's accesses, not the one saved at the call (the semantics before review 8; since review 22, which dropped the slot premise, the mutant resumes at `(load64 m' sv.rsp).getD ra`) | TargetTests `extRet_resumes_saved` (until review 22 `extRet_slot_rewritten`) | CodegenProof |

Ninth review, source side (`scripts/mutation-check.sh -j 4 --full
lang-call-indet lang-ret-indet`: 2/2 killed, 37 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lang-call-indet` | Lang | `Step.call`: the premise `∀ v ∈ vs, ¬ v.Indet` weakened to `∀ v ∈ vs, True` (an uninitialised argument may be passed into the unit; until review 12 the premise was deleted, changing the arity) | SemTests `call_undef_arg_only_ub` | Bridge/Proof, Progress |
| `lang-ret-indet` | Lang | `Step.ret`: the premise `¬ v.Indet` weakened to `True` (an indeterminate result may be returned into the unit; until review 12 the premise was deleted, changing the arity) | SemTests `ret_mixed_only_ub` | Bridge/Proof, Progress |

Ninth review, target side (`scripts/mutation-check.sh --full
x64-extcall-above-top`: killed, 33 s; the whole list without `--full`:
29/29 killed, 76 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-extcall-above-top` | X64 | `Step.extCall`: `rsp + 8 ≤ top` becomes `True` (arity kept since review 12), so a return slot above the stack over mapped data (a global) is accepted, and the free stack of the environment's return reaches above `top` (the semantics before review 9) | TargetTests `extCall_needs_stack_slot` | CodegenProof |


Tenth review, target side (`scripts/mutation-check.sh -j 4 --full
lift-read-unchecked lift-write-unchecked`: 2/2 killed, 10 s; the whole list
without `--full`: 33/33 killed, 81 s). The spike's
`Image.perms` grants every read and write, so before these tests nothing
checked that `Out` consults the read and write permissions; the tests use
permissions that refuse them. The "also rejected" files only fail to match
the changed arity of the mutated constructor in their proofs (as
`Lift.lean`'s own proofs would, adjusted by the mutation); no other proof
or test rejects the change of meaning. Since review 12 the premise is
replaced by `True` instead of removed, so the arity is kept, `Out.exists`
passes `trivial` and `Out.all_of` is unchanged; a `--full` run then finds
no other file that rejects these mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lift-read-unchecked` | Lift | `Out.readOk`: the `P.read span` premise becomes `True`, so a refused read may also continue (`Out.exists` passes `trivial`) | TargetTests `read_refused` | none (before review 12, when the premise was removed: CodegenProof/Wp, Target/Loaded, on arity only) |
| `lift-write-unchecked` | Lift | `Out.writeOk`: the `P.write span` premise becomes `True`, so a refused write may also continue (`Out.exists` passes `trivial`) | TargetTests `write_refused` | none (before review 12, when the premise was removed: CodegenProof/Wp, Target/Loaded, on arity only) |
Tenth review, source side (`scripts/mutation-check.sh -j 4 --full
lang-ptrcond-ub lang-ptrcond-dangling lang-ptrcond-null lang-scope-zero
lang-no-retout-ub`: 5/5 killed, about 40 s each). `lang-no-retout-ub` is
named against the source progress theorem (`Spike/Progress.lean`
`progress`, which imports only `Spike.Lang` and the memory part of the
bridge, not `Bridge.Proof`): a missing UB rule leaves a stuck source state,
which progress rejects.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lang-ptrcond-ub` | Lang | `Mem.ptrTruth`: a pointer with provenance has no truth value, so `if (p)` on a live pointer is UB (the semantics before review 10) | SemTests `ite_live_ptr_only_true` | Bridge/Proof, Progress |
| `lang-ptrcond-dangling` | Lang | `Mem.ptrTruth`: a pointer to a dead object is true instead of UB | SemTests `loop_dangling_ptr_only_ub` | Bridge/Proof, Progress |
| `lang-ptrcond-null` | Lang | `Mem.ptrTruth`: the null pointer is true | SemTests `ite_null_only_false` | Bridge/Proof, Progress |
| `lang-scope-zero` | Lang | `MemOpUndefined` for `scope`: the disjunct `n = 0` becomes `n = 0 ∧ False`, so a zero-size scope has no step (stuck, the semantics before review 10; until review 12 the mutation restored `0 < n ∧ ...`, changing the shape of the definition) | SemTests `scope_zero_only_ub` | Bridge/Proof, Progress |
| `lang-no-retout-ub` | Lang | `Step.retOutUB` disabled (its premise becomes `… ∧ False`): a value that cannot be converted for the environment is stuck, not UB (until review 12 the constructor was removed) | Progress `progress` | Bridge/Proof |

Not mutated: `null + 0` in `PtrAdd` (the rule was removed in review 6; `addr_add_no_result` covers it).

Eleventh review, target side (`scripts/mutation-check.sh -j 2 --full
tgt-fetch-wrapped lift-exec-unchecked`: 2/2 killed, 11 s; the whole list
without `--full`: 40/40 killed, 82 s). `tgt-fetch-wrapped` puts back the
bug the review found: Kraken computes the end of a fetch span modulo
`2^64`, so a directive of size `2^64` has an empty span that execute
permission grants, and its step returns to the same state. `Exec.lean`
rejects it only because `fetch_at` proves the unwrapped bound from the
layout (the proof no longer matches the mutated statement); no other
proof or test rejects the change of meaning. `lift-exec-unchecked`
completes the tenth review's read and write pair for execute permission.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-wrapped` | X64 | `Fetch`: the directive's end computed modulo `2^64` (`(pc + size).toNat ≤ codeHi`) instead of on naturals, so the wrapped NOP at `0x1000` is fetched and `Step.exec` takes Kraken's self-loop (the semantics before review 11, in effect) | TargetTests `wrapNop_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |
| `lift-exec-unchecked` | Lift | `Out.execOk`: the `P.exec span` premise becomes `True`, so a refused fetch may also continue (`Out.exists` passes `trivial`) | TargetTests `exec_refused` | none (before review 12, when the premise was removed: CodegenProof/Wp, Target/Loaded, on arity only) |

Twelfth review, source side. The review found that `lang-call-indet` and
`lang-ret-indet` deleted a constructor argument, so their named tests
failed on the arity ("too many variable names provided", unknown `hdet`),
not on the meaning. A mutation must change the meaning while keeping
every constructor and its arity, so that the named test fails because the
semantics changed. Every source-side mutation was run with `--keep`, and
the first error in its named test inspected (`scripts/mutation-check.sh
-j 4 --keep` on the 19 `mem-*` and `lang-*` mutations). Three more did not
keep the shape: `mem-ptrwhole` removed the constructor `ptrWhole`
("unknown constant", "invalid alternative name"), `lang-scope-zero`
turned a disjunction into a conjunction (`.inl` unknown), and
`lang-no-retout-ub` removed `Step.retOutUB` ("unknown constant"). All
five now weaken or disable a premise in place (rows above). After the
change: 19/19 killed, 34 s; `--full` on the five changed ones: 5/5, 53 s.

The kinds of failure are:

* *unsolved goal*: a case the test closed by computation or contradiction
  is now open, because the mutated definition admits it;
* *tactic failure*: `omega` or `decide` cannot prove the fact the test
  needs (the arithmetic of the placement changed);
* *mismatch*: the evidence the test supplies no longer has the type the
  mutated rule asks for. It can no longer prove a premise the mutation made
  stronger (`∧ False`, a changed memory). Or a hypothesis the mutation
  made weaker (`True`, `… ∨ True`) no longer yields the contradiction or
  equality the test drew from it. In every such case the types differ in
  the mutated proposition, not in the number or names of arguments.

| Mutation | Failure in the named test |
|---|---|
| `mem-align` | tactic failure: `omega` cannot rule out a 1-aligned placement |
| `mem-nowrap` | tactic failure: `omega` finds a placement past `2 ^ 64` |
| `mem-nonzero` | tactic failure: `omega` (and `decide` on `¬ 0 ≤ 0`) cannot exclude address 0 |
| `mem-lifetime` | unsolved goal `False` from a valid address overlapping the dead block |
| `mem-constraints` | mismatch: the recorded constraint is now `… ∨ True`, which yields no equality |
| `mem-observe` | unsolved goal: the comparison is not among the constraints |
| `lang-scope` | mismatch: unplaceability no longer refutes the weakened premise `… ∨ True` |
| `lang-readok` | unsolved goal: the read of 6 from a byte holding 5 is accepted (`True`) |
| `mem-commit` | unsolved goal: the copy's `norm` is still ambiguous, so `q - 1` steps into `A` |
| `mem-bumpamb` | mismatch: the second cast gets identifier 0, not a fresh 1 |
| `lang-ret-order` | mismatch: the conversion now needs the object dead, the test's proof has it alive |
| `mem-ptrwhole` | unsolved goal: the `ptrInts` case (a fresh cast of a whole pointer) is open |
| `lang-call-indet` | mismatch: `hdet` gives `True`, not the contradiction `¬ True` |
| `lang-ret-indet` | mismatch: `hdet` gives `True`, not the contradiction `¬ True` |
| `lang-ptrcond-ub` | mismatch: `evalCond` on a live pointer is no longer `some true` |
| `lang-ptrcond-dangling` | mismatch: `evalCond` on a dangling pointer is no longer `none` |
| `lang-ptrcond-null` | mismatch: `evalCond` on null is no longer `some false` |
| `lang-scope-zero` | mismatch: the UB disjunct is `0 = 0 ∧ False`, which `rfl` cannot prove |
| `lang-no-retout-ub` | mismatch (in `progress`): `Step.retOutUB` now asks for `… ∧ False` |

There is no mutation for the twelfth review's source decision
(environment accesses resolve no ambiguity, docs/design/MEMORY-SPIKE.md):
committing at an environment access is not a small textual change of
`EnvAccesses`. `env_write_upper_keeps_amb` pins it.

Twelfth review, target side (`scripts/mutation-check.sh -j 3 --full
x64-extcall-slot x64-extcall-above-top lift-read-unchecked
lift-write-unchecked lift-exec-unchecked tgt-fetch-instr-unsized`: 6/6
killed, 91 s; the whole list without `--full`: 41/41 killed, 81 s).
`tgt-fetch-instr-unsized` puts back the bug the review
found: Kraken runs every directive at `pc` in order, each on its span
`[pc, pc + size)`, so a zero-size relative jump by `0` placed before a
one-byte NOP at the same address executes on the empty span (which
execute permission grants) and returns to `pc`, while a `Fetch` that only
asks for *some* sized directive at `pc` accepts the address. `Exec.lean`
rejects it only because `fetch_at` proves the instruction bound from the
layout (the proof no longer matches the mutated statement).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-instr-unsized` | X64 | `Fetch`: an instruction at `pc` need not be sized (`… → 0 < d.size` becomes `… → True`), so the zero-size jump before the NOP at `0x1000` is fetched and `Step.exec` takes Kraken's self-loop (the semantics before review 12) | TargetTests `jmp0_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |

The review also asked that the named test reject each target-side mutant
on its meaning, not on the shape of a constructor: a mutation that removes
a premise of a constructor changes its arity, and a test that names the
constructor's arguments (`cases h with | extCall _ _ _ _ _ _ _ hhi`) then
fails with "Too many variable names provided" whatever the semantics. Such
mutations now replace the premise by `True` (`x64-extcall-slot`,
`x64-extcall-above-top`, `lift-read-unchecked`, `lift-write-unchecked`,
`lift-exec-unchecked`); `x64-extret-reload` adds only an implicit binder
(since review 22 none: it changes only the resumed address),
and `lift-one-choice` keeps the binder `a` of `Out.undefined`. The
failure of the named test in each mutant, from
`scripts/mutation-check.sh -j 4 --keep` on the 22 target-side mutations
(22/22 killed, 70 s; no log contains an arity error):

| Mutation | Failure of the named test |
|---|---|
| `x64-stackop` | `add_not_stackInstr`: unsolved goal `False` (the `add` is now a stack access) |
| `x64-onstack` | `load_guard_stuck`: unsolved goals (the `mov` fault through `rbx` now has a guard step) |
| `x64-call-explicit` | `callMem_load_stuck`: unsolved goals (the load fault of `call [rax]` now counts) |
| `x64-ret-implicit` | `ret32_load_guard`: `rfl` fails, the `ret` fault is no longer a stack fault |
| `x64-pop-addr` | `popMem_store_not_stack`: type mismatch at `rfl` and unsolved goals (the store fault now counts) |
| `x64-push-addr` | `pushMem_load_not_stack`: type mismatch at `rfl` and unsolved goals (the load fault now counts) |
| `x64-first-unmapped` | `load_below_guard_stuck`: `omega` fails (a later unmapped byte now faults) |
| `x64-guard-lo` | `unmapped_below_guard`: `omega` fails (no lower bound left to contradict) |
| `x64-fault-kind` | `only_unmapped_faults`: unsolved goal `False` |
| `x64-exec-hi` | `exec_refuses_past_codeHi`: `decide` evaluates the statement to false |
| `x64-exec-wrap` | `exec_refuses_wrap`: `decide` evaluates the statement to false |
| `x64-callmem-stack` | `callRsp_load_guard`: unsolved goals (`call [rsp - 8]` no longer a stack access) |
| `x64-jmpmem-stack` | `jmpRsp_stackInstr`: unsolved goal `False` |
| `x64-extcall-slot` | `extCall_needs_return_slot`: `rw [hslot]` finds no slot premise (the premise is `True`) |
| `lift-one-choice` | `undefined_all_choices`: type mismatch, the outcome for `true` needs the choice `from_hash 0` |
| `x64-extret-reload` | `extRet_resumes_saved`: `rfl` fails, the resumed `pc` is the slot's value, not `ra` (until review 22 `extRet_slot_rewritten`: type mismatch, the slot's value was a fresh `ra'`) |
| `x64-extcall-above-top` | `extCall_needs_stack_slot`: `omega` fails (no `rsp + 8 ≤ top` left to contradict) |
| `lift-read-unchecked` | `read_refused`: unsolved goal `o = .fault (.noRead span)` in the `readOk` case |
| `lift-write-unchecked` | `write_refused`: unsolved goal `o = .fault (.noWrite span)` in the `writeOk` case |
| `tgt-fetch-wrapped` | `wrapNop_no_step`: unsolved goals (the wrapped extent now fits) |
| `lift-exec-unchecked` | `exec_refused`: unsolved goal `o = .fault (.noExec span)` in the `execOk` case |
| `tgt-fetch-instr-unsized` | `jmp0_no_step`: `simp` makes no progress (the instruction-size premise is `True`) |

Thirteenth review, target side (`scripts/mutation-check.sh -j 3 --full
tgt-fetch-any-sized`: 1/1 killed; the whole list without `--full`: 42/42
killed, 79 s). `tgt-fetch-any-sized` puts back the bug the review found:
`Fetch` asked for *some* sized directive at `pc`, not a sized
instruction, so a one-byte label at `0x1000` before a NOP at `0x1001`
was fetched, and Kraken, which runs a label by moving on to `pc + size`,
stepped silently from the label to the NOP. `Exec.lean` rejects it only
because `fetch_at` proves the instruction conjunct from the layout (the
proof no longer matches the mutated statement). In the `--keep` log the
named test fails on its meaning: `simp` makes no progress on the
hypothesis `True` that replaced "the sized directive is an instruction",
so the goal `False` is left; there is no arity error.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-any-sized` | X64 | `Fetch`: the sized directive at `pc` need not be an instruction (`(∃ i, d.directive = .instr i) ∧ 0 < d.size` becomes `True ∧ 0 < d.size`), so the one-byte label at `0x1000` is fetched and `Step.exec` steps to the NOP at `0x1001` (the semantics before review 13) | TargetTests `sizedLabel_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |

Fourteenth review, target side (`scripts/mutation-check.sh -j 3 --full
--keep` on the three new mutations and the seven whose hunks changed:
10/10 killed, 153 s; the whole list without `--full`: 45/45 killed,
81 s). The review found that `Image.perms` granted every
read and write, so a load or store outside the mapping reached Kraken's
unmapped-memory faults, which no rule classified, and the guard was told
apart only after Kraken's own check. Read and write permission is now the
mapping's (`SpanMapped`: every byte of the span is mapped), so every
access outside the mapping, the code included (the loader leaves it
unmapped, `Loaded.code`), is a refused read or write, and `GuardFault`
classifies refused spans by their first unmapped byte. The mutations put
back the unconditional grants, keeping the structure's fields. In the
`--keep` logs each named test fails on its meaning: the test refutes the
`readOk`/`writeOk` case with the mapping (`hp`/`h` applied to a byte), and
a granted permission `True` is not a function, so the case stays; there
is no arity error. The full build also rejects them in
`CodegenProof/Instr.lean` (the proofs of the access lemmas `wp_read` and
`wp_write` only).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-read-granted` | X64 | `Image.perms`: `read := SpanMapped m` becomes `read _ := True`, so a load from the guard by a non-stack instruction passes the permission check (the semantics before review 14) | TargetTests `guardRead_denied` | CodegenProof/Instr |
| `tgt-read-granted-code` | X64 | the same change, named against the read of the code | TargetTests `codeRead_denied` | CodegenProof/Instr |
| `tgt-write-granted` | X64 | `Image.perms`: `write := SpanMapped m` becomes `write _ := True`, so `push` into the guard is no longer a refused write and has no guard step | TargetTests `pushGuard_faults` | CodegenProof/Instr |

The seven earlier mutations whose hunks were rewritten for the
span-based rules (`x64-call-explicit`, `x64-ret-implicit`,
`x64-pop-addr`, `x64-push-addr`, `x64-first-unmapped`, `x64-guard-lo`,
`x64-fault-kind`) are still killed by the same tests, with the same
"also rejected by" columns as in the first table.

Fifteenth review, target side (`scripts/mutation-check.sh -j 4 --full`
on these five and the three changed rows above, `x64-stackop`,
`x64-callmem-stack`, `x64-jmpmem-stack`: 8/8 killed, 118 s; the whole list
without `--full`: 50/50 killed, 86 s). `StackOp`
listed `mov`, `cmp` and `test` among the operations with memory operands,
so `movzx rax, byte [rsp - 8]` with `rsp` at `stackLo` was stuck instead
of a witnessed exhaustion. It now treats every operation alike, through
`Operation.memOperands`, which lists the memory operands of every one of
Kraken's operations (or `none` for one that accesses memory elsewhere).
Each mutation keeps every constructor and the arity of every match arm,
and its named test fails on the meaning: the guard fault is no longer a
stack access (an unsolved `False` in the `StackFaultAt` premise), or a
classification the test computes comes out the other way.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-movzx-stack` | X64 | `Operation.memOperands`: `movzx` accesses memory away from its operands (`none`), so `movzx rax, byte [rsp - 8]` into the guard is stuck (the semantics before review 15) | TargetTests `movzxGuard_faults` | none |
| `tgt-arith-stack` | X64 | `Operation.memOperands`: `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor` have `none`, so `add [rsp - 8], rax` into the guard is stuck (the semantics before review 15) | TargetTests `addGuard_faults` | none |
| `tgt-onstack-movzx` | X64 | `OnStack`: any base register (as `x64-onstack`), so `movzx rax, byte [rbx]` with `rbx` in the guard faults | TargetTests `movzxRbx_stuck` | Guard |
| `tgt-btc-stack` | X64 | `btc [m], r` counts as accessing its operand `m` itself, though it accesses the word holding bit `r` counted from `m`. Until review 18: `Operation.memOperands` lists `m` (it had `none`); since review 18: `Operation.offsetReg` gives `btc` no word-offset register (`none`), so `StackInstr` holds of `btc [rsp], rax` whatever `rax` (same test, same expectation) | TargetTests `nonOperand_not_stackInstr` | none |
| `tgt-lea-stack` | X64 | `Operation.memOperands`: `lea` and `prefetch` access the memory at their address, so `lea rax, [rsp]` is a stack access | TargetTests `nonOperand_not_stackInstr` | none |

Sixteenth review, target side (`scripts/mutation-check.sh -j 4 --full`
on these four: 4/4 killed, 67 s; the whole list without `--full`: 54/54
killed, 103 s). `StackInstr` refused every explicit operand at an address
size below 64 bits, so `movzx rax, byte [esp - 8]` with `rsp` at `stackLo`,
which reads the same stack byte as the `rsp` form, was stuck. A stack
operation is now a stack access at any address size when each memory
operand's address as Kraken computes it (`opAddr`: `AddrExpr.interp` at
the address size, truncated and zero-extended) is its 64-bit address
(`FullAddr`), with the registers Kraken addresses it with
(`Operation.accessRegs`: `pop` after incrementing `rsp`). And
`undefined_all_choices` checked `Out` on a synthetic tree only; `shl_af_both`
checks that `Step.exec` from a loaded `shl rax, 1` reaches both values of
the adjust flag Kraken leaves undefined. Each mutation keeps every
constructor and the arity of every definition, and its named test fails on
the meaning: a `decide` on the computed addresses comes out the other way,
or the reachable state has `af = from_hash 0` instead of the other value.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-narrow-stack` | X64 | `FullAddr` (`StackAddr` since review 17): also requires the 64-bit address size, so `movzx rax, byte [esp - 8]` with `rsp` at `stackLo` is stuck (the semantics before review 16) | TargetTests `movzxEspGuard_faults` | none |
| `tgt-narrow-trunc` | X64 | `FullAddr` (`StackAddr` since review 17): the truncation is ignored (`aw = aw`), so `movzx rax, byte [esp - 8]` with `rsp = 0x1_0001_1000`, whose truncated address is in the guard but is not `rsp - 8`, faults | TargetTests `movzxEspMoved_stuck` | none |
| `tgt-pop-regs` | X64 | `Operation.accessRegs`: `pop` addresses its destination with `rsp` before the increment, so `pop [esp]` with `rsp = 0xFFFF_FFF8` counts as a stack access | TargetTests `popEsp_accessRegs` | none |
| `tgt-shl-onechoice` | Lift | `Out.undefined`: only the choice `from_hash 0` (the hunks of `lift-one-choice`), so `Step.exec` from `shl rax, 1` reaches one value of the adjust flag | TargetTests `shl_af_both` | CodegenProof/Wp, Target/Loaded |

Seventeenth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 60/60 killed, 132 s). `OnStack` refused every indexed operand,
so `movzx rax, byte [rsp + rcx*8 - 8]` with `rcx = 0`, which reads the
byte of `[rsp - 8]`, was stuck at the guard. A memory operand based on
`rsp` is now a stack access when the address Kraken computes for it is
`rsp + disp` at the 64-bit address size (`StackAddr`, replacing
`FullAddr`). And a hardware fault that is no permitted exhaustion, or an
unimplemented outcome, used to leave the machine without a step, so the
two were the same `stuck` with no reason recorded; they now step silently
to the failed states `failHw` and `unsupported` (`Step.hwFault`,
`Step.unimpl`), which are stuck and are not `fault`. The OnStack
mutations `x64-onstack` and `tgt-onstack-movzx` now replace
`a.base = some (.reg .rsp)` by `a.base ≠ none`, and the tests they name
(`load_guard_stuck`, `movzxRbx_stuck`, ...) now state that the only step
is to `failHw`, not that there is none. Each mutation keeps every
constructor and the arity of every definition and match arm.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-idx-syntactic` | X64 | `OnStack`: an indexed operand is never on the stack (the rule before review 17), so `movzx rax, byte [rsp + rcx*8 - 8]` with `rcx = 0` into the guard is stuck | TargetTests `movzxIdxGuard_faults` | not run with `--full` |
| `tgt-idx-ignored` | X64 | `StackAddr`: compares with the 64-bit address with the index (`{ a with idx := a.idx }`; since review 18 the left side is `opAddrOff I aw a r p off`), so the same load with `rcx = -1`, whose address is in the guard but is not `rsp - 8`, faults | TargetTests `movzxIdxMoved_fails` | not run with `--full` |
| `tgt-hw-as-fault` | X64 | `Step.hwFault`: steps to `fault`, so a divide error counts as stack exhaustion | TargetTests `divZero_failHw` | not run with `--full` |
| `tgt-hw-any` | X64 | `Step.hwFault`: no side condition (`True`), so a permitted guard fault may also be recorded as a failure | TargetTests `movzxIdxGuard_faults` | not run with `--full` |
| `tgt-unimpl-as-hw` | X64 | `Step.unimpl`: steps to `failHw s .divide`, not apart from hardware faults | TargetTests `unimpl_unsupported` | not run with `--full` |
| `tgt-failed-final` | X64 | `lts.final`: `failHw` is final, so a divide error terminates normally | TargetTests `failed_stuck` | not run with `--full` |

Eighteenth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 63/63 killed, 183 s). With `rsp` at `stackLo` and `rcx = 0`,
`btc qword [rsp - 8], rcx` accesses the same eight guard bytes as
`btc qword [rsp - 8], 0`, but went to `failHw`, because
`Operation.memOperands` gave the register form of `btc` no operand
(`none`). It now lists the operand `m`, and the word offset Kraken adds to
its address (`Operation.offsetReg`, `Operation.wordOffset`: the bit index,
signed, divided by the width in bits rounded down, times the width in
bytes) is part of the address `StackAddr` checks (`opAddrOff`). `StackInstr`,
a stack access whatever the registers, requires no word-offset register,
so `tgt-btc-stack` now drops that register (`Operation.offsetReg` gives
`none` for `btc`) and is still killed by `nonOperand_not_stackInstr`;
`tgt-idx-ignored`, `tgt-narrow-stack` and `tgt-narrow-trunc` patch the
new `StackAddr` body (`opAddrOff I aw a r p off = ...`) with the same
expectations. Kraken has no other bit-test operation (`bt`, `bts`,
`btr`). Each mutation keeps every constructor and the arity of every
definition and match arm, and its named test fails on the meaning: the
guard fault is no longer a stack access, or a `decide` on the computed
addresses comes out the other way.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-btc-none` | X64 | `Operation.memOperands`: `btc [m], r` has `none` (the semantics before review 18), so `btc qword [rsp - 8], rcx` with `rcx = 0` into the guard goes to `failHw` | TargetTests `btcGuard_faults` | not run with `--full` |
| `tgt-btc-wordoff` | X64 | `StackAddr`: the displacement is ignored (`opAddrOff I aw a r p 0`), so the same instruction with `rsp = 0x10FF8` and `rcx = 64`, which reads the next word, in the guard, not `rsp - 8`, faults | TargetTests `btcMoved_fails` | not run with `--full` |
| `tgt-btc-bitoff` | X64 | `Operation.wordOffset`: the bit index itself is the byte offset, so with `rsp` at `stackLo` and `rcx = 63`, whose bit is in the word at `rsp - 8`, the access is no stack access and goes to `failHw` | TargetTests `btcGuard_faults` | not run with `--full` |

Nineteenth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 64/64 killed, 123 s). The `btc` tests used the bit indices `0`,
`63` and `64` only, none negative, so dividing the bit index by truncation
toward zero (`Int.tdiv`) instead of rounding down survived. Kraken rounds
down (`b.toInt.fdiv w.bits * w.bytes` in `Operation.interp` of `btc`):
with `rcx = -1` (or `-64`) the bit lies in the word below, so
`btc qword [rsp - 8], rcx` with `rsp` at `stackLo` reads the guard bytes at
`rsp - 16`, not the slot `rsp - 8`, and the step goes to `failHw`
(`btcNeg_fails`). The mutation keeps the arity; the test fails on the
meaning: `decide` on the computed address comes out the other way.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-btc-trunc` | X64 | `Operation.wordOffset`: the bit index is divided by truncation toward zero (`Int.tdiv`), so with `rsp` at `stackLo` and `rcx = -1`, whose bit is in the word at `rsp - 16`, the word offset is `0` and the refused read counts as stack exhaustion | TargetTests `btcNeg_fails` | not run with `--full` |

Twentieth review, target side (`scripts/mutation-check.sh -j 4`, the
whole list: 66/66 killed, 113 s). Neither direction-flag check of the
boundary had a test: `retOut` with DF set, and `extCall` with DF set
(every `extCall` test assumed DF clear). Each mutation replaces the
premise `s.data.df = false` by `True`, keeping the arity; the test then
fails on the meaning: with DF set the `retOut` (`extCall`) case of the
step is no longer refuted.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-retout-df` | X64 | `Step.retOut`: the direction flag need not be clear, so the unit returns to the environment with DF set | TargetTests `retOut_needs_df_clear` | not run with `--full` |
| `tgt-extcall-df` | X64 | `Step.extCall`: the direction flag need not be clear, so the unit calls out with DF set | TargetTests `extCall_needs_df_clear` | not run with `--full` |

Twentieth review, source side (`scripts/mutation-check.sh -j 4`, the
whole list: 65/65 killed, 120 s; `--full` on the new one: 1/1, 43 s). The review found that
a pointer-typed load of bytes that are not one pointer's fragments in order
exposed the fragments' blocks before its integer-to-pointer conversion, so
overwriting one byte of a stored pointer to an unexposed object, without
reading it, and reloading it gave a usable pointer into the object. The
load now only reveals them (`Mem.RevealPtr`, `Mem.RevealFrags`;
docs/design/MEMORY-SPIKE.md, *Twentieth review*). `mem-ptrload-exposes`
puts the exposure back by making `RevealPtr` expose (`Reveal` becomes
`Expose`, same arguments). In the `--keep` log the named test fails on its
meaning: its invariant that no block is exposed does not survive the
load's step, whose result now has the block's `exposed` flag set
(`assumption` finds no fact that the block is unexposed); there is no
arity error. `mem-ptrwhole`'s pattern now names `RevealFrags` (the
premise it weakens is unchanged; still an unsolved goal in the `ptrInts`
case).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mem-ptrload-exposes` | Mem | `RevealPtr`: the `blk` and `amb` rules take `Expose` instead of `Reveal`, so a pointer-typed load of non-whole bytes exposes the fragments' blocks and the reload of a partly overwritten `&X` (`X` unexposed) is `&X[4]` (the semantics before review 20) | SemTests `overwrite_reload_no_access` | Bridge/Ops |

Twenty-first review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 72/72 killed, 126 s; `--full` on the new ones: 5/5, 44 s).
The review found that `Fetch` did not look at the directives Kraken runs
before the instruction at `pc` (a nonempty `byteArray` declared with size
zero passed, and Kraken's step returned `unimplemented`); that `Boundary`
constrained only the labels that resolve (an external with no address, an
exported function with no `envRet`, an exported label at no instruction
were loaded); and that `IntToPtr.two` admitted the same block as both
candidates (a zero-size exposed block). Each mutation replaces the new
condition by `True`, keeping the arity. In the `--keep` logs the named
test fails where it uses the condition: `zData_no_step` and
`entryNoInstr_not_boundary` can no longer refute `Fetch` (the conjunct
they apply is `True`; until review 22 this showed as "Function
expected", since they applied the conjunct to arguments, and since
review 22 they rewrite with the refuting fact, `zData_not_inert` and
`hf`, so the goal `False` stays open: an unsolved goal on the meaning),
`extNoAddr_not_boundary` and
`envNoAddr_not_boundary` derive only `True` from `Boundary` and the goal
`False` stays open, and `zero_block_cast_one` can no longer refute the
ambiguity of the block with itself.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-fetch-inert` | X64 | `Fetch`: a non-instruction directive at `pc` need not be `Inert`, so a one-byte `byteArray` declared with size zero before a NOP is fetched and the step goes to `unsupported` (the semantics before review 21) | TargetTests `zData_no_step` | CodegenProof/Exec (proof of `fetch_at` only) |
| `tgt-bnd-extaddr` | X64 | `Boundary.extAddr`: an external need not have an address | TargetTests `extNoAddr_not_boundary` | CodegenProof/Compile |
| `tgt-bnd-envaddr` | X64 | `Boundary.envAddr`: `envRet` need not have an address when a function is exported, so `callIn` may have no step | TargetTests `envNoAddr_not_boundary` | CodegenProof/Compile |
| `tgt-bnd-entryfetch` | X64 | `Boundary.entryFetch`: an exported function's address need not be fetchable, so the state right after `callIn` may be stuck | TargetTests `entryNoInstr_not_boundary` | CodegenProof/Compile |
| `mem-inttoptr-distinct` | Mem | `IntToPtr.two`: the candidates need not be distinct, so casting the address of the one exposed zero-size block is also `.amb b b` (the semantics before review 21) | SemTests `zero_block_cast_one` | Bridge/Ptr, Progress |

Twenty-second review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 75/75 killed, about 135 s; `--full` on the new ones and the
two reworked ones: 5/5, 46 s). The review found that `Boundary` accepted
an intercepted address in the guard or the stack and externals of more
than six arguments, and that `extRet` required the return slot to still
hold the return address. Each mutation keeps the arity: the two
`Boundary` fields become `True`, and `extRet`'s free stack stops below the
slot again (`sv.rsp + 8` becomes `sv.rsp`). In the `--keep` logs each
named test fails on its meaning: `extGuard_not_boundary` and
`extSeven_not_boundary` are left with the goal `False` (what they obtain
from `Boundary` is `True`, which `simp` cannot refute), and
`extRet_slot_reused` cannot show that the rewritten slot byte, now outside
the free stack, is unchanged (`omega` fails on `sv.rsp < sv.rsp`). The
review also asked that `tgt-fetch-inert` and `tgt-bnd-entryfetch`, killed
until now only by "Function expected", fail on meaning: their tests now
`revert` the fact from `Fetch` (`Boundary`) and close the goal with `simp`
and the refuting lemma, so under the mutants the goal `False` stays open
(unsolved goals in `zData_no_step` and `entryNoInstr_not_boundary`).
`x64-extret-reload` (eighth review) no longer applied (the slot premise it
edited is gone); it now resumes at the slot's value when mapped
(`(load64 m' sv.rsp).getD ra`) and is killed by `extRet_resumes_saved`,
whose `rfl` fails on the resumed address.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-bnd-offstack` | X64 | `Boundary.offStack` (`inCode` since review 23): an intercepted address may lie in the guard or the stack, so an external at `0x10800`, in the guard, is loaded and `extCall` intercepts a jump into the guard (the semantics before review 22) | TargetTests `extGuard_not_boundary` | CodegenProof/Compile, Target/Loaded (`Loaded.offStack`) |
| `tgt-bnd-arity` | X64 | `Boundary.arity`: an external may take more than six arguments, so an image whose external of arity 7 is stuck at its address is loaded (the semantics before review 22) | TargetTests `extSeven_not_boundary` | CodegenProof/Compile |
| `tgt-extret-slot` | X64 | `Step.extRet`: the free stack of the return stops below the return slot, so a callee that pops the return address and reuses the slot has no return | TargetTests `extRet_slot_reused` | CodegenProof (`step_extRet`) |

Twenty-third review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 77/77 killed, about 215 s; `--full` on the new ones and the
reworked one: 3/3, 42 s). The review found that `callIn` still required a
callback's whole return slot below the pending call's `rsp`, although
`extRet` lets the callee pop the return address and reuse the slot, and
that `Boundary.offStack` let `envRet` (or an external) sit in mapped
non-executable data outside the guard and the stack. Each mutation keeps
the arity: `tgt-callin-slot` restores the old `bound` (`sv.rsp.toNat`),
and `tgt-bnd-incode` weakens `Boundary.inCode` back to review 22's
`offStack` condition. In the `--keep` logs each named test fails on its
meaning: `callIn_vacated_slot` cannot show that the callback's slot byte
is outside the free stack, nor that the slot ends at the bound (`omega`
fails twice), and `envData_not_boundary` is left with the goal `False`
(what it obtains from `Boundary` at `0x30000`, outside the guard and the
stack, is true). `tgt-bnd-offstack` no longer applied (the field is now
`inCode`); it now makes `inCode`'s conclusion `True` and is still killed
by `extGuard_not_boundary`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-callin-slot` | X64 | `bound`: inside an external call the environment's stack stops below the call's return slot, so a callback whose return address is pushed into the slot the callee popped has no `callIn` step (the semantics before review 23) | TargetTests `callIn_vacated_slot` | CodegenProof (`step_callIn`) |
| `tgt-bnd-incode` | X64 | `Boundary.inCode`: an intercepted address need only lie outside the guard and the stack, so an image whose `envRet` is at `0x30000`, in data outside the code, is loaded and `retOut` returns from data (the semantics before review 23) | TargetTests `envData_not_boundary` | CodegenProof/Compile |

Twenty-fourth review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 80/80 killed, about 150 s; `--full` on the new ones: 3/3, 52 s). The
review found that `Loaded` did not require the executable's directives
to fit inside the code without wrapping, so a later instruction could
wrap onto an external's stub unseen by `Boundary.stub`, and that
`EnvViolation` ignored the call stack, so an unsolicited `extRet` with a
bad access stepped to `envWrong` from the quiescent state. Each mutation
keeps the arity: `tgt-loaded-extent` weakens `Loaded.extent` to the start
address alone (`start < codeHi`), and `src-envbad-extret` and
`src-envbad-callin` make the new prerequisite `True`. In the `--keep`
logs each named test fails on its meaning: `wrapStub_not_loaded` (and
`wrapNop_not_loaded`) is left with the goal `False` (what it obtains from
`Loaded` is true), `unsolicited_extRet_no_step` with `¬
oneByte.EnvBadAccess [.read 100 0]` (the access is bad, so the
violation now holds), and `callIn_internal_no_step` with the violation
`True ∧ (…)` unrefuted.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-loaded-extent` | X64 | `Loaded.extent`: only the executable's start address need lie in the code, so an image whose oversized directive wraps a later instruction onto an external's stub is loaded (the semantics before review 24) | TargetTests `wrapStub_not_loaded` | CodegenProof |
| `src-envbad-extret` | Lang | `EnvViolation`: a return with a bad access is a violation with no external call pending, so an unsolicited return from the quiescent state steps to `envWrong` (the semantics before review 24) | SemTests `unsolicited_extRet_no_step` | Bridge/Proof, ConstPropProof |
| `src-envbad-callin` | Lang | `EnvViolation`: a call in with a bad access is a violation inside an internal call, where `Step.callIn` has no step (the semantics before review 24) | SemTests `callIn_internal_no_step` | Bridge/Proof, ConstPropProof, Progress |

Twenty-fifth review, semantics (`scripts/mutation-check.sh -j 4`, the
whole list: 82/82 killed, about 160 s; `--full` on the new ones: 2/2, 71 s). The review found that `Loaded` required only the
boundary's labels to resolve, so a taken `jcc` to a missing internal label
passed `Fetch` and continued at Kraken's opaque `unresolvedLabel`, and
that nothing kept the image's addresses canonical. Each mutation keeps
the arity: `tgt-loaded-labels` restricts `LabelsResolve` to references
to external functions (the boundary's labels, as `Boundary.extAddr`
required before), and `tgt-loaded-canonical` replaces `2 ^ 47` by `2 ^
64` throughout `Canonical` (the bounds `Loaded` had before). In the
`--keep` logs each named test fails on its meaning:
`missJcc_not_loaded` is left with the goal `False` given
`missImage.extArity "missing" = none` (the weakened premise holds of the
image), and `highCode_not_loaded` with the goal `False` (the code bound
`2 ^ 47 + 0x1000 ≤ 2 ^ 64` holds).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `tgt-loaded-labels` | X64 | `LabelsResolve`: only labels of external functions need resolve, so an image whose `jcc` targets a missing internal label is loaded and a taken jump continues at Kraken's opaque `unresolvedLabel` (the semantics before review 25) | TargetTests `missJcc_not_loaded` | CodegenProof/Compile (`labels_of_compile`) |
| `tgt-loaded-canonical` | X64 | `Canonical`: the code, the stack and the mapped bytes need only lie below `2 ^ 64`, so an image whose code is at the non-canonical `2 ^ 47` is loaded (the semantics before review 25) | TargetTests `highCode_not_loaded` | Target/Loaded (`Loaded.canonical_star`) |

### Kraken `b20d114`

Moving Kraken to `b20d114` changed the text, not the meaning, of eleven
target mutations: `Instr.regular` has a `lock` flag and `call`/`jmp` a
`notrack` flag (extra `_` in the patterns), `OnStack` also requires no
segment override (`a.seg = none`), and the bit tests `bt`, `bts` and
`btr` share `btc`'s entries in `Operation.memOperands` and
`Operation.offsetReg`. The hunks of `x64-onstack`, `tgt-onstack-movzx`,
`tgt-idx-syntactic`, `x64-call-explicit`, `x64-ret-implicit`,
`x64-pop-addr`, `x64-push-addr`, `x64-callmem-stack`, `x64-jmpmem-stack`,
`tgt-btc-stack` and `tgt-btc-none` follow the new text; `tgt-btc-stack`
and `tgt-btc-none` still change `btc` alone.

Two mutations cover what the move added to the target semantics:

| id | file | mutation | caught by | also |
|---|---|---|---|---|
| `tgt-onstack-seg` | X64 | `OnStack`: the segment override is ignored, so `add fs:[rsp], rax` counts as a stack access | TargetTests `b20d114_stackInstr` | |
| `tgt-bt-offset` | X64 | `Operation.offsetReg`: `bt [m], r` has no word offset, so `bt [rsp], rax` counts as a stack access whatever `rax` | TargetTests `b20d114_stackInstr` | |

### Milestone 3, linking

The linked-program model (`Target/X64/Link.lean`), the linked-image check
(`Target/LinkCheck.lean`) and read-only data in the target semantics
(`Image.readOnly`, `Loaded.readOnly`) are checked by
`Target/LinkTests.lean`, which imports only the two linking modules.
`tgt-write-granted` follows the new text of `Image.perms`' `write`
(mapped and not read-only) and still makes every write granted.
Mutations of `dataDirOk`, `bssOk` and `pieceMapped` are not listed: the
soundness theorem `check_initMem` in the mutated file rejects them.

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
97/97 killed, 216 s; the 18 new ones with `--keep`: 18/18, 39 s). In the
`--keep` logs each named test fails on its meaning: the `decide +kernel`
tests evaluate to `false` ("proved that the proposition … is false"; for
`chk-code-bytes` and `chk-symbol-value` the kernel evaluates the check to
`[]`, and Lean's report, which re-evaluates outside the kernel, prints
"failed to reduce"); `rodata_write_refused` is left with the goal
`¬True` (what it obtains from `write` is `True`), and
`roStack_not_loaded`'s `omega` fails (read-only data on the stack is
loaded).

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `link-weak-wins` | Link | `winner`: the first definition wins, weak or strong | LinkTests `weak_preempted` |
| `link-no-erase` | Link | `erase`: a preempted definition keeps its label | LinkTests `weak_preempted` |
| `link-multi-def` | Link | two strong definitions are no error | LinkTests `strong_twice` |
| `link-undef` | Link | an undefined reference is no error | LinkTests `undefined_ref` |
| `link-overlap` | Link | `wfErrors`: pieces may overlap (bases ordered only) | LinkTests `pieces_overlap` |
| `link-rank` | Link | `wfErrors`: no section order | LinkTests `data_before_text` |
| `link-dup-local` | Link | `wfErrors`: a label may be defined twice | LinkTests `dup_local` |
| `link-instr-data` | Link | `wfErrors`: an instruction may sit outside `.text` | LinkTests `instr_in_data` |
| `link-env-ret` | Link | `envRet` need not be in foreign code | LinkTests `env_not_foreign` |
| `link-no-gap` | Link | `layoutFrom`: gaps between pieces dropped | LinkTests `fixture_addrs` |
| `link-ro-none` | Link | `toImage`: no read-only data | LinkTests `fixture_image` |
| `tgt-ro-ignored` | X64 | `Image.perms`: a mapped read-only span is writable | LinkTests `rodata_write_refused` |
| `tgt-ro-onstack` | X64 | `Loaded.readOnly`: read-only data may lie on the stack | LinkTests `roStack_not_loaded` |
| `chk-code-bytes` | LinkCheck | `instrOk`: code bytes not compared with the encoding | LinkTests `check_wrong_code` |
| `chk-reloc-range` | LinkCheck | `instrOk`: a relocation overflow is ignored | LinkTests `reloc_out_of_range` |
| `chk-symbol-value` | LinkCheck | `symOk`: a symbol's value not compared | LinkTests `check_wrong_symbol` |
| `chk-wx` | LinkCheck | a writable executable section passes | LinkTests `check_text_writable` |
| `chk-outside` | LinkCheck | a section may lie outside the model's range of its kind | LinkTests `check_rodata_writable` |

### PR 10, first review: linking

The fixes of PR 10's first review to the linking model have their own
block at the end of the list (`# --- PR 10 review 1, linking ---`). Two
existing mutations follow the new text: `tgt-loaded-extent` now weakens
the bound `2 ^ 47` of `Loaded.extent` (it was `codeHi`) to the start
address alone, and `tgt-ro-onstack` keeps the new bound `2 ^ 47` of
`Loaded.readOnly` while dropping the stack condition; both are still
killed by the same tests. In the `--keep` logs each new mutant fails on
its meaning: `tgt-extent-codehi` (the bound before the review) makes the
kernel evaluate the extent of `fixture_loaded` to false (the data
directives run past `.text`), so the fixture is not loaded; the two
`decide +kernel` link tests evaluate to false; `roHigh_not_loaded`'s
`omega` fails (read-only data ending above `2 ^ 47` is loaded).

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `tgt-extent-codehi` | X64 | `Loaded.extent`: the whole executable must end by `codeHi` (the semantics before the review) | LinkTests `fixture_loaded` |
| `tgt-ro-noncanonical` | X64 | `Loaded.readOnly`: read-only data need only end below `2 ^ 64` | LinkTests `roHigh_not_loaded` |
| `link-foreign-instr` | Link | `wfErrors`: a foreign piece may hold any directive, an instruction included | LinkTests `foreign_instr` |
| `link-too-high` | Link | `wfErrors`: the image need only end below `2 ^ 64` | LinkTests `piece_too_high` |
| `link-r3-plt` | Link | `ConstExpr.symMods`: a `sym@MOD` is not collected, so `call helper@PLT` links (PR 10's third review; block `PR 10 review 3, linking`) | LinkTests `plt_call_rejected` |
| `link-r3-mods-unchecked` | Link | `wfErrors`: the relocation-modifier errors are not reported | LinkTests `tpoff_word_rejected` |

### Milestone 3, C semantics

The first-slice C source semantics (`VerifiedCC/C/`, docs/C-SEMANTICS.md)
has its own block at the end of the list. Each mutation breaks one rule
the document states, with the clause it follows, and is killed by a
definitions-only test in `VerifiedCC/C/SemTests.lean`; no proof uses the
C semantics yet, so nothing else rejects them. In the `--keep` logs each
named test fails on its meaning (a `decide` evaluating to `false`, a
case analysis left with an open goal, or a constructor whose premise no
longer holds), not on a name or a type. The full run (`-j 4`) kills all
101 mutants in their named tests. (`c-writeclash` was once reported
ELSEWHERE in an earlier run because Lean was killed, exit 143, under
load; it is killed by `assign_clash_ub` alone and in the full run.)

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-signed-overflow` | C/Value | intArith: signed + does not overflow (INT_MAX + 1 is defined) | C/SemTests `signed_add_overflow_ub` | none |
| `c-unsigned-wrap` | C/Value | intArith: unsigned + is not reduced modulo 2^w | C/SemTests `unsigned_add_wraps` | none |
| `c-div-intmin` | C/Value | intArith: a signed quotient that is not representable (INT_MIN / -1) is defined | C/SemTests `int_min_div_ub` | none |
| `c-shift-width` | C/Value | intArith: a left shift by the width is defined | C/SemTests `shift_width_ub` | none |
| `c-shr-logical` | C/Value | intArith: the right shift of a negative signed value is logical, not arithmetic | C/SemTests `shr_negative_arith` | none |
| `c-conv-signed` | C/Value | convInt: an out-of-range value converted to a signed type is kept, not reduced | C/SemTests `conv_signed_wraps` | none |
| `c-truth-indet` | C/Value | truth: an indeterminate value is false, so branching on it is defined | C/SemTests `branch_mixed_ub` | none |
| `c-ptrtoint-range` | C/Value | Conv.ptrToInt: a pointer whose address does not fit the integer type converts | C/SemTests `ptrToInt_out_of_range_ub` | none |
| `c-conflict-rw` | C/Expr | Conflict: a write and a read of one object, unsequenced, do not conflict (only two writes do) | C/SemTests `unseq_write_read_ub` | none |
| `c-conflict-reads` | C/Expr | Conflict: two unsequenced reads of one object conflict | C/SemTests `unseq_reads_step` | none |
| `c-writeclash` | C/Expr | WriteClash: a store unsequenced with an operand's side effect on the same object is defined (i = i++) | C/SemTests `assign_clash_ub` | none |
| `c-align-none` | C/Mem | Mem.Aligned: accesses need no alignment | C/SemTests `misaligned_int_ub` | none |
| `c-align-word` | C/Mem | Mem.Aligned: every access must be 8-aligned, so a byte access at offset 1 is undefined | C/SemTests `byte_access_unaligned_ok` | none |
| `c-store-readonly` | C/Mem | Mem.Store: a read-only (const) object may be written | C/SemTests `store_readonly_ub` | none |
| `c-bool-range` | C/Mem | Mem.Decode.bool: a _Bool holding 2 can be read | C/SemTests `bool_two_ub` | none |
| `c-relcmp-objects` | C/Mem | Mem.SameObj: pointers into different objects compare relationally | C/SemTests `relcmp_distinct_ub` | none |
| `c-env-alloc-unshared` | C/Env | EnvOps.alloc: an object the environment allocates is not shared with it | C/SemTests `env_alloc_shared` | none |
| `c-env-free-owner` | C/Env | EnvOps.free: the environment may free the units' objects | C/SemTests `env_free_unit_rejected` | none |
| `c-contract-extret` | C/Step | Step.extRet: the pending call's contract does not restrict its return | C/SemTests `contract_rejects_ret` | none |
| `c-callin-shared` | C/Step | CallInTarget: the environment may call functions not shared with it | C/SemTests `callIn_unshared_rejected` | none |
| `c-callext-defined` | C/Step | CallStep.external: a call to a function another unit defines is an external call (linking does not make it internal) | C/SemTests `call_add_silent` | none |
| `c-symof-linkage` | C/Program | symOf: every symbol is global, so two units' static objects are one | C/SemTests `resolve_static_distinct` | none |
| `c-fnunit-kind` | C/Program | InitBlock.fnUnit: a function the units define is a function of the environment | C/SemTests `add_block_internal` | none |
| `c-subobject-offset` | C/Step | subobject: array element i is at byte offset i, not i * sizeof(element) | C/SemTests `table_layout` | none |

With the milestone-3 branches together on `main`'s semantics (Kraken
`b20d114`, reviews 24 and 25, linking, C semantics), `scripts/mutation-check.sh
-j 4` on the whole list kills 126/126 mutants by their named tests (about
230 s). The span rules needed `truth`, `subobject`, `check`, `c` and `m`
in `CONT_WORDS` (identifiers that begin continuation lines of the new
tests; none is a command).

### PR 10 review 1, C semantics

The fixes of the first review of the C semantics (PR 10, "Codex review of
408934b") have their own block at the very end of the list, each killed
by a definitions-only test in `VerifiedCC/C/SemTestsR1.lean` on its
meaning: a `decide` evaluating to `false`, or a step or proof whose
premise no longer holds. The span rules needed `stk` and `h` in
`CONT_WORDS`. Two older tests (`unseq_write_read_ub`, `assign_clash_ub`)
now prove their conflicts by `decide` rather than by spelling out the
witness, so that `c-r1-conflict-settled` and `c-r1-writeclash-settled`,
which change the shape of `Conflict` and `WriteClash`, reach their named
tests. The hunks of `c-writeclash` and `c-callext-defined` follow the
new text of `WriteClash` and `CallStep.external`. `scripts/mutation-check.sh
-j 4` on the whole list kills 150/150 mutants by their named tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r1-comma-settle` | C/Expr | Red.commaL: the comma's sequence point does not settle its first operand's accesses | C/SemTestsR1 `seq_point_settles` | none |
| `c-r1-writeclash-settled` | C/Expr | WriteClash: a settled side effect clashes with the store (i = (i++, i) is undefined) | C/SemTestsR1 `assign_after_seq_ok` | none |
| `c-r1-conflict-settled` | C/Expr | Conflict: a settled side effect in one operand does not conflict with an unsettled access in another ((i++, 0) + i is defined) | C/SemTestsR1 `seq_sibling_conflict_ub` | none |
| `c-r1-call-settle` | C/Step | Step.retInternal: the call's sequence point does not settle its operands' accesses (i = f(i++) is undefined) | C/SemTestsR1 `call_return_settles` | none |
| `c-r1-incdec-clash` | C/Expr | Red.incDec: the update is not checked against side effects in the operand (a[a[0]++]++ is defined) | C/SemTestsR1 `incdec_clash_ub` | none |
| `c-r1-ptrincdec-clash` | C/Expr | Red.ptrIncDec: the update is not checked against side effects in the operand | C/SemTestsR1 `ptr_incdec_clash_ub` | none |
| `c-r1-compat-quals` | C/Value | qtCompat: qualifiers are ignored (const int is compatible with int) | C/SemTestsR1 `compat_semantic` | none |
| `c-r1-compat-written` | C/Value | qtCompat: the typedef name a type was written with takes part (int and I differ) | C/SemTestsR1 `compat_semantic` | none |
| `c-r1-call-identical` | C/Step | CallStep.internal: the call's function type must be identical to the definition's (typedef spellings included), not compatible | C/SemTestsR1 `call_add_enters` | none |
| `c-r1-call-frame` | C/Step | CallStep.internal: the callee runs without the caller's internal frame | C/SemTestsR1 `call_add_enters` | none |
| `c-r1-unused-decl` | C/Program | unitSyms: unused declarations are symbols of the program (extern double unused; blocks linking) | C/SemTestsR1 `unused_decl_ignored` | none |
| `c-r1-openinit-wf` | C/Step | openInit: the units need not link (Linked.WF) | C/SemTestsR1 `openInit_requires_WF` | none |
| `c-r1-ext-type` | C/Step | CallStep.external: the call's type is not checked against the declarations of the environment's function | C/SemTestsR1 `ext_call_type_ub` | none |
| `c-r1-ofabi-funptr` | C/Value | OfAbi.funPtr: a function pointer from the environment gets its provenance from the exposed objects only, so it never designates a function | C/SemTestsR1 `abi_fun_ptr_roundtrip` | none |
| `c-r1-static-addr` | C/Program | InitAddrsOK: a static address may lie a word past the end of its object (&x + 2 for int x) | C/SemTestsR1 `static_addr_out_of_bounds_ub` | none |
| `c-r1-ptradd-input` | C/Mem | Mem.PtrAdd: the operand need not be within its object, only the result | C/SemTestsR1 `ptradd_input_bound` | none |
| `c-r1-ptradd-element` | C/Mem | Mem.PtrAdd: arithmetic is bounded by one element (the alignment stands for it), so a character view of a[0] cannot reach a[1] | C/SemTestsR1 `char_view_whole_array` | none |
| `c-r1-conv-align` | C/Value | Conv.ptrToPtr: a conversion to a misaligned pointer is defined (only accesses check alignment) | C/SemTestsR1 `ptr_conv_misaligned_ub` | none |
| `c-r1-fallthrough` | C/Step | Step.nullStop: falling off a non-void function returns an indeterminate value, so returning into the caller is undefined even if the value is discarded | C/SemTestsR1 `fallthrough_unused_ok` | none |
| `c-r1-dangling-arg` | C/Step | CallStep.internal: a pointer to a dead object may be passed (only indeterminate values are checked) | C/SemTestsR1 `dangling_arg_ub` | none |
| `c-r1-init-order` | C/Step | Step.initStore: initialisers are evaluated in layout order only | C/SemTestsR1 `init_any_order` | none |
| `c-r1-env-static` | C/Program | InitMem: no block beyond the units' symbols, so the environment's own static storage cannot exist at startup | C/SemTestsR1 `env_static_startup` | none |
| `c-r1-main-exit` | C/Closed | CStep.mainRet: returning from main terminates at once, with no exit processing | C/SemTestsR1 `main_return_calls_exit` | none |
| `c-r1-exit-returns` | C/Closed | CStep.step: the closing environment may return from exit | C/SemTestsR1 `exit_never_returns` | none |

### Milestone 3, lane B

The `Cfg` semantics (`IR/Cfg/Sem.lean`, `IR/Cfg/Lts.lean`) and
linearisation (`Compile/Linearise.lean`), against their definitions-only
tests (`IR/Cfg/SemTests.lean`, `IR/Cfg/LtsTests.lean`,
`Compile/LineariseTests.lean`). The `cfg-*` blocks before
`cfg-free-noerase` and the `lin-*` blocks before `lin-syms-dropped` are
the first round's; `lin-exit-depth` and `lin-exit-order` were adapted
when an `exit` came to free its scopes with one `free`.

| id | file | mutation | test | also rejected by |
|---|---|---|---|---|
| `lin-syms-dropped` | Compile/Linearise | linearise: the unit's symbol list is not copied | Compile/LineariseTests `lin_syms_order` | Proof/Linearise (`syms_linearise`) |
| `cfg-syms-old-order` | IR/Cfg/Sem | Cfg.syms: globals, declared, then defined functions, not the source order | Compile/LineariseTests `lin_syms_order` | Proof/Linearise (`syms_linearise`) |
| `cfg-free-noerase` | IR/Cfg/Sem | eraseEach: a freed instance stays live, so the return frees it again | IR/Cfg/SemTests `free_kills` | Proof/Linearise (`eraseEach_append`) |
| `lin-exit-nofree` | Compile/Linearise | freeOf: an exit frees none of the scopes it leaves | Compile/LineariseTests `lin_exit_frees` | Proof/Linearise (`step_run`) |
| `cfg-lts-rules` | IR/Cfg/Lts | Cfg.lts: no instruction steps (not lane A's rules) | IR/Cfg/LtsTests `lts_set_step` | Proof/Linearise |

All 24 lane B blocks are killed by their named tests.

### Milestone 3, lane A

The `Lc` semantics (`IR/Expr/Sem.lean`, `IR/Instr/Sem.lean`,
`IR/Lc.lean`'s `Lc.Ok`, `IR/Lc/Sem.lean`) and their definitions-only
tests (`IR/Lc/SemTests.lean`).

| id | file | mutation | test | also rejected by |
|---|---|---|---|---|
| `lc-bin-unsigned` | IR/Expr/Sem | Expr.eval: binary operators ignore the type's signedness (signed overflow is defined) | IR/Lc/SemTests `lc_add_overflow_ub` | none |
| `lc-const-unsigned` | IR/Expr/Sem | constVal: a constant is read unsigned whatever its type | IR/Lc/SemTests `lc_const_signedness` | none |
| `lc-conv-nowrap` | IR/Expr/Sem | convTo: a conversion to a signed type keeps an out-of-range value | IR/Lc/SemTests `lc_conv_wraps` | none |
| `lc-indet-zero` | IR/Expr/Sem | asInt: an indeterminate operand reads as 0 | IR/Lc/SemTests `lc_indet_operand_ub` | none |
| `lc-shift-countsign` | IR/Expr/Sem | Expr.eval: a shift uses the count's signedness | IR/Lc/SemTests `lc_shift_count_type` | none |
| `lc-ptradd-unscaled` | IR/Instr/Sem | InstrStep.ptrAdd: the offset is not scaled | IR/Lc/SemTests `lc_ptrAdd_scaled` | none |
| `lc-store-chunk` | IR/Instr/Sem | InstrStep.store: every store writes a pointer chunk | IR/Lc/SemTests `lc_store_load` | none |
| `lc-exit-nofree` | IR/Lc/Sem | Cont.exitOut: an exit does not free the scopes it leaves | IR/Lc/SemTests `lc_exit_frees` | none |
| `lc-exit-depth` | IR/Lc/Sem | Cont.exitOut: an exit passes through blocks | IR/Lc/SemTests `lc_exit_frees` | none |
| `lc-scopes-order` | IR/Lc/Sem | Cont.scopes: a return frees the outer scopes first | IR/Lc/SemTests `lc_scopes_order` | none |
| `lc-falloff-undef` | IR/Lc/Sem | Step.skipStop: falling off a non-void function returns an indeterminate value (undefined in its caller) | IR/Lc/SemTests `lc_fall_off_void` | none |
| `lc-symref-global` | IR/Lc/Sem | symOfRef: every reference is global | IR/Lc/SemTests `lc_resolve` | none |
| `lc-ok-exit` | IR/Lc | Stmt.check: an exit may leave one construct too many | IR/Lc/SemTests `lc_ok_exit_depth` | none |
| `lc-ok-bound-once` | IR/Lc | Func.check: a slot may be bound twice | IR/Lc/SemTests `lc_ok_slot_once` | none |
| `lc-ok-callsig` | IR/Lc | Instr.sigOk: argument types need not match | IR/Lc/SemTests `lc_ok_accepts` | none |

All 15 are killed by their named tests. The span rules needed `resolve`
in `CONT_WORDS`.

PR 10, second review, target side. `GuardFault` now admits a refused
write only if no byte of its span is read-only, so the hunk of
`x64-fault-kind` follows its new text. `scripts/mutation-check.sh -j 4` on
the 61 blocks of `X64`, `TargetTests` and `Guard` kills 61/61.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-r2-guard-readonly` | X64 | `GuardFault`: a refused write touching read-only data counts as stack exhaustion when its first unmapped byte is in the guard | TargetTests `readOnly_write_not_guard` | none |

### PR 10 review 2, C semantics

The fixes of the second review of the C semantics (PR 10, round 2) have
their own block at the very end of the list, each killed by a
definitions-only test in `VerifiedCC/C/SemTestsR2.lean`. Three earlier
hunks follow the new text: `c-callext-defined` (`CallStep.external` now
checks `ExtCallOK`), `c-r1-openinit-wf` (`openInit` checks `StartupOK`)
and `c-r1-ext-type`, which now drops the check of the declarations
against the definition's type in `ExtCallOK` (the call is checked against
that type, not against each declaration). `scripts/mutation-check.sh -j 4`
on the whole list kills 171/171 mutants by their named tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r2-and-settle` | C/Expr | Red.logAndL: a short-circuited && does not settle its left operand's accesses (x = (x++ && 1) is undefined) | C/SemTestsR2 `and_short_circuit_settles` | none |
| `c-r2-or-settle` | C/Expr | Red.logOrL: a short-circuited \|\| does not settle its left operand's accesses | C/SemTestsR2 `or_short_circuit_settles` | none |
| `c-r2-compound-read` | C/Expr | Red.compound: the read of the left operand is not in the conflict check (x += (x = 3, 4) is defined) | C/SemTestsR2 `compound_read_conflict_ub` | none |
| `c-r2-ptrcompound-read` | C/Expr | Red.ptrCompound: the read of the left operand is not in the conflict check | C/SemTestsR2 `ptr_compound_read_conflict_ub` | none |
| `c-r2-callin-ub-event` | C/Step | Step.callInUB: a callback whose parameters cannot be placed is undefined before its event | C/SemTestsR2 `callIn_ub_has_event` | none |
| `c-r2-static-typed` | C/Expr | InitExprsOK: the typed static initialisers are not evaluated, so (a + 3) - 2 for int a[2] is defined | C/SemTestsR2 `static_init_ops_ub` | none |
| `c-r2-decay-check` | C/Expr | Red.arrayDecay: the designator is not checked, so the decay of *p for a null p is defined | C/SemTestsR2 `null_array_decay_ub` | none |
| `c-r2-knr-entry` | C/Step | BindParams: a K&R parameter holds its promoted argument unconverted (_Bool b holds 2) | C/SemTestsR2 `knr_bool_entry` | none |
| `c-r2-knr-proto` | C/Program | Linked.WF.knrProto: a prototype need not agree with a K&R definition's parameters | C/SemTestsR2 `knr_proto_unlinkable` | none |
| `c-r2-ext-def-type` | C/Step | ExtCallOK: the call is checked against every declaration too, so a call compatible with the definition but not with a declaration is undefined | C/SemTestsR2 `ext_call_def_type_ok` | none |
| `c-r2-callin-knr` | C/Step | CallInTarget: the environment may call only prototyped definitions, not K&R ones | C/SemTestsR2 `callIn_knr_ok` | none |
| `c-r2-ptrtoint-placement` | C/Expr | RedUB.ptrToIntRange: a placement putting the address out of range is not undefined when another placement fits ((int)&x for an unrevealed x) | C/SemTestsR2 `ptrToInt_high_placement_ub` | none |
| `c-r2-extern-array-size` | C/Program | InitBlock.objEnv: an external incomplete array may have any size (one byte for extern int a[]) | C/SemTestsR2 `extern_array_size` | none |
| `c-r2-local-def` | C/Program | Linked.WF.localDef: a used internal-linkage function need not be defined in its unit | C/SemTestsR2 `static_fn_undefined_unlinkable` | none |
| `c-r2-impossible-read` | C/Step | EnvViolation: a return the contract forbids is a violation even if a read in it disagrees with memory | C/SemTestsR2 `impossible_read_not_envbad` | none |
| `c-r2-idle-contract` | C/Step | Step.envIdle needs the contract's `diverge` (reverted rule; PR 21 round 2: idling is unconditional) | C/SemTestsR2 `exit_idle_stays` | none |
| `c-r2-io-output` | C/Env | EnvOps.output: an output operation is not a valid environment operation, so no I/O can be observed | C/SemTestsR2 `putchar_output_checked` | none |

### Milestone 3, lane A3: Lc and Cfg after the C semantics' second review

`Lc` (`IR/Lc/Sem.lean`) and `Cfg` over block memory (`IR/Cfg/Sem.lean`)
follow the second review of the C semantics: `exit` and `abort` carry
the environment's operations, `envIdle` needs the call's contract
(`Contract.diverge`), `callInUB` has its event, `EnvViolation` has C's
shape, and a function that returns no value (falling off its end, or
`return;`) returns `.void`, as C's `nullStop` does, which the
environment receives as any bits of the result's width
(`Cfg.ToAbiRet.missing`). Two earlier blocks were inverted:
`lc-falloff-void` is now `lc-falloff-undef` and `cfg-retval-void` is
now `cfg-retval-undef` (each mutates the semantics back to the old,
indeterminate value). `scripts/mutation_check.py -j 4` on the four
blocks kills 4/4.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cfg-retval-undef` | IR/Cfg/Sem | retVal: `ret none` returns an indeterminate value from a function with a result | IR/Cfg/SemTests `ret_none_nonvoid_defined` | none |
| `lc-idle-free` | IR/Lc/Sem | Step.envIdle needs the contract's `diverge` (reverted rule; PR 21 round 2) | IR/Lc/SemTests `lc_idle_needs_contract` | none |
| `cfg-idle-free` | IR/Cfg/Sem | Step.envIdle needs the contract's `diverge` (reverted rule; PR 21 round 2) | IR/Cfg/SemTests `idle_needs_contract` | none |

### Milestone 3, lane A3: pointer-to-integer conversion in every placement

`InstrStep.ptrToInt` (`IR/Instr/Sem.lean`, shared by `Lc` and by `Cfg`
through `instrSem`) is undefined when *some* consistent placement of a
block the conversion reveals gives an address the integer type cannot
represent, even when another placement fits, as the C semantics'
`RedUB.ptrToIntRange`. Before, it was defined when the placement it chose
fitted. `Cfg`'s own tests use their own instruction rules, so the shared
rule is tested in `IR/Lc/SemTests`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lc-ptrtoint-some-placement` | IR/Instr/Sem | InstrStep.ptrToInt: only the chosen placement must fit (the old rule) | IR/Lc/SemTests `lc_ptrToInt_high_placement_ub` | none |
| `lc-ptrtoint-never` | IR/Instr/Sem | InstrStep.ptrToInt: never defined | IR/Lc/SemTests `lc_ptrToInt_placed` | none |
### Milestone 3, lane D

The `Mx` semantics (`Backend/X64/Mx/Sem.lean`) and instruction selection
(`Backend/X64/Select.lean`), against their definitions-only tests
(`Backend/X64/Mx/SemTests.lean`, `Backend/X64/Mx/SelectTests.lean`).
`sel-ptrdiff-no-mask` came with the exact `ptrDiff` tile (lane C's flat
`ptrDiff` divides the integer distance `p - q`); `mx-noaddr-stuck` with
the change that makes an undeclared slot or a symbol without an address
undefined in `Mx` rather than stuck (lane E's request). Whether
`Proof/Select` (`Select.correct`) also rejects each mutant was not
measured.

| id | file | mutation | test | also rejected by |
|---|---|---|---|---|
| `mx-write32-keeps` | Backend/X64/Mx/Sem | Regs.setW: a 32-bit write keeps the upper half instead of zero-extending | Backend/X64/Mx/SemTests `add32_zero_extends` | not measured |
| `mx-write8-keeps` | Backend/X64/Mx/Sem | Regs.setW: an 8- or 16-bit write keeps the other bits (x86's own partial writes) | Backend/X64/Mx/SemTests `mov8_zero_extends` | not measured |
| `mx-write8-sext` | Backend/X64/Mx/Sem | Regs.setW: a write sign-extends | Backend/X64/Mx/SemTests `mov8_zero_extends` | not measured |
| `mx-div-zero` | Backend/X64/Mx/Sem | exec .div: division by zero is defined | Backend/X64/Mx/SemTests `div_zero_wrong` | not measured |
| `mx-sdiv-overflow` | Backend/X64/Mx/Sem | exec .div: the overflowing signed quotient is defined | Backend/X64/Mx/SemTests `sdiv_overflow_wrong` | not measured |
| `mx-shift-mask` | Backend/X64/Mx/Sem | shiftMask: counts are masked modulo the width (not modulo 32 below 64 bits) | Backend/X64/Mx/SemTests `shl8_wide` | not measured |
| `mx-cond-l-unsigned` | Backend/X64/Mx/Sem | Cond.eval: `l` compares unsigned | Backend/X64/Mx/SemTests `setcc_signed` | not measured |
| `mx-reserved-slots` | Backend/X64/Mx/Sem | Act.reserved: the slots are reserved too | Backend/X64/Mx/SemTests `store_slot_ok` | not measured |
| `mx-reserved-none` | Backend/X64/Mx/Sem | Act.reserved: nothing is reserved (the return address is the program's) | Backend/X64/Mx/SemTests `store_retaddr_wrong` | not measured |
| `mx-readonly-none` | Backend/X64/Mx/Sem | readOnly: no byte is read-only | Backend/X64/Mx/SemTests `env_write_readonly_envBad` (since lane D3: `readOnly` guards the environment's writes; a program store needs `writable`) | not measured |
| `mx-ofbytes-be` | Backend/X64/Mx/Sem | ofBytes: big-endian | Backend/X64/Mx/SemTests `load_le` | not measured |
| `mx-slot-above` | Backend/X64/Mx/Sem | baseVal: a slot is at B + off instead of B - off | Backend/X64/Mx/SemTests `lea_slot` | not measured |
| `mx-argsfit-width` | Backend/X64/Mx/Sem | argsFit: argument widths are not checked | Backend/X64/Mx/SemTests `callIn_wrong_width_envBad` | not measured |
| `mx-env-write-reserved-bad` | Backend/X64/Mx/Sem | EnvRespBad: the reserved bytes are not protected from the environment (no violation) | Backend/X64/Mx/SemTests `env_write_retaddr_envBad` | not measured |
| `mx-env-write-reserved-ok` | Backend/X64/Mx/Sem | EnvResp: the environment may write a reserved byte | Backend/X64/Mx/SemTests `env_write_retaddr_not_ok` | not measured |
| `mx-callfault-guard` | Backend/X64/Mx/Sem | Step.callFault: the guard below stackLo is not counted | Backend/X64/Mx/SemTests `callInt_fault` | not measured |
| `mx-retout-value` | Backend/X64/Mx/Sem | Step.retOut: the returned value is not the register's | Backend/X64/Mx/SemTests `inc_trace` | not measured |
| `sel-cmp-lt-unsigned` | Backend/X64/Select | cmpCond: a signed < is selected as an unsigned comparison | Backend/X64/Mx/SelectTests `cmp_signed_l` | not measured |
| `sel-shr-logical` | Backend/X64/Select | selExpr: a signed >> is selected as a logical shift | Backend/X64/Mx/SelectTests `shr_signed_sar` | not measured |
| `sel-conv-zero` | Backend/X64/Select | selExpr: a widening conversion of a signed value zero-extends | Backend/X64/Mx/SelectTests `conv_widen_sign` | not measured |
| `sel-div-rem-swapped` | Backend/X64/Select | selExpr: division keeps the remainder | Backend/X64/Mx/SelectTests `div_tile` | not measured |
| `sel-ptradd-unscaled` | Backend/X64/Select | selInstr .ptrAdd: the offset is not scaled | Backend/X64/Mx/SelectTests `ptrAdd_scales` | not measured |
| `sel-ptrcmp-signed` | Backend/X64/Select | selInstr .ptrCmp: pointers compare signed | Backend/X64/Mx/SelectTests `ptrCmp_unsigned` | not measured |
| `sel-entry-store-width` | Backend/X64/Select | entryBlock: an argument is stored as one byte | Backend/X64/Mx/SelectTests `inc_select` | not measured |
| `sel-tempreg-untyped` | Backend/X64/Select | tempReg: temporaries of different types share a register | Backend/X64/Mx/SelectTests `regs_disjoint` | not measured |
| `sel-entry-label-clash` | Backend/X64/Select | entryLabel: the new entry block reuses the highest label | Backend/X64/Mx/SelectTests `all_select_ok` | not measured |
| `sel-arg-unsigned` | Backend/X64/Select | selArgs: every call argument is marked unsigned, so emission zero-extends a signed char | Backend/X64/Mx/SelectTests `call_args_signedness` | not measured |
| `mx-env-alloc-owned` | Backend/X64/Mx/Sem | EnvResp: an environment allocation over the units' memory is refused (Mx is permissive there) | Backend/X64/Mx/SemTests `env_alloc_mapped_ok` | not measured |
| `sel-ptrdiff-no-mask` | Backend/X64/Select | selInstr .ptrDiff: the distance is divided without the sign mask (wrong for p < q) | Backend/X64/Mx/SelectTests `ptrDiff_tile_floor` | not measured |
| `mx-noaddr-stuck` | Backend/X64/Mx/Sem | Res.ofOption: an undeclared slot or a symbol without an address is stuck, not undefined | Backend/X64/Mx/SelectTests `undeclared_slot_wrong` | not measured |

### Milestone 3, lane D2: the environment's memory and missing return values

The flat (`IR/Cfg/Flat.lean`, `Bridge/FlatMem.lean`, `Bridge/Layout.lean`)
and `Mx` semantics, changed together: the environment's private bytes
and its live allocations (`FlatLayout.Private`, `Flat.Scribble`,
`heapAfter`, the heap of a run and of a wait state, as `Target.Open`),
`exit` and `abort` with operations in `Mx` (as lane C2 made them in
flat), the environment's output and input, and a `ret none` of a
non-`void` function returning any bits. Against `Bridge/FlatTests.lean`
and `Backend/X64/Mx/SemTests.lean`; `Proof/Select` was not measured.

| id | file | mutation | test | also rejected by |
|---|---|---|---|---|
| `flat-private-heap` | Bridge/Layout | FlatLayout.Private: the environment's live allocations are private to it | Bridge/FlatTests `env_scribble_alloc_kept` | not measured |
| `flat-heap-norecord` | Bridge/FlatMem | heapAfter: an allocation is not recorded | Bridge/FlatTests `heap_records` | not measured |
| `flat-scribble-none` | Bridge/FlatMem | Scribble: the environment may not change its private bytes | Bridge/FlatTests `env_scribble_private_ok` | not measured |
| `mx-retout-noheap` | Backend/X64/Mx/Sem | Step.retOut: the environment resumes with no live allocation | Backend/X64/Mx/SemTests `retOut_value_heap` | not measured |
| `mx-envresp-noheap` | Backend/X64/Mx/Sem | EnvResp: the live allocations are private to the environment | Backend/X64/Mx/SemTests `env_scribble_alloc_kept` | not measured |
| `mx-exit-ops-unchecked` | Backend/X64/Mx/Sem | EnvWrong: an exit or abort with impermissible operations is not a violation | Backend/X64/Mx/SemTests `exit_write_retaddr_envBad` | not measured |
| `flat-envops-no-output` | Bridge/FlatMem | EnvOps: the environment's output is never permitted | Bridge/FlatTests `exit_output_halts` | not measured |
| `flat-envbadops-no-output` | Bridge/FlatMem | EnvBadOps: a violation after output is not a violation | Bridge/FlatTests `output_read_reserved_bad` | not measured |
| `flat-ret-missing-wrong` | IR/Cfg/Flat | FStep.retWrong: a `ret none` of a non-void function is undefined | Bridge/FlatTests `ret_missing_not_wrong` | not measured |
| `flat-ret-missing-zero` | IR/Cfg/Flat | FStep.retOutMissing: a `ret none` of a non-void function returns 0 | Bridge/FlatTests `ret_missing_any` | not measured |
| `mx-ret-missing-none` | Backend/X64/Mx/Sem | Step.retOut: a `ret none` of a non-void function returns no value | Backend/X64/Mx/SemTests `retOut_missing_some` | not measured |
| `mx-ret-missing-zero` | Backend/X64/Mx/Sem | Step.retOutMissing: a `ret none` of a non-void function returns 0 | Backend/X64/Mx/SemTests `retOut_heap` | not measured |

All 30 lane D blocks are killed by their named tests.

### PR 10 review 3, C semantics

The fixes of the third review of the C semantics (PR 10, round 3) have
their own block at the very end of the list, each killed by a
definitions-only test in `VerifiedCC/C/SemTestsR3.lean`. Six earlier
hunks follow the new text: `c-contract-extret` and `c-r2-idle-contract`
(the contracts now see the trace, `allowed log ...`, `diverge log ...`),
`c-r1-openinit-wf` (`openInit` is over a state and its trace),
`c-r1-main-exit` (`CState.run` carries the trace), `c-r2-knr-entry`
(parameters are allocated with `localKind`) and `c-r2-ext-def-type`
(`ExtTypeOK` takes whether the definition is old-style). The `const`
parameter test `const_param_readonly` guards the same definition as
`c-r3-const-local`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r3-contract-log` | C/Step | ContractOK: the contracts do not see the trace before the call, so exit cannot see the handlers atexit registered | C/SemTestsR3 `exit_sees_atexit` | none |
| `c-r3-open-log` | C/Step | openLTS: a step does not extend the trace the contracts see | C/SemTestsR3 `open_step_logs` | none |
| `c-r3-closed-log` | C/Closed | CStep.step: a step of the closed program does not extend the trace the contracts see | C/SemTestsR3 `closed_step_logs` | none |
| `c-r3-addr-bound` | C/Mem | Mem.addrBound: blocks may be placed anywhere below 2^64, so (long)&x may be undefined | C/SemTestsR3 `long_ptrToInt_defined` | none |
| `c-r3-early-conflict` | C/Expr | KidsConflict: unsequenced conflicting accesses are undefined only when the node reduces, after the later calls | C/SemTestsR3 `conflict_before_calls_ub` | none |
| `c-r3-env-step` | C/Step | Step.envStep: the environment cannot make operations while a call stays pending, so the output of a function that then diverges is lost | C/SemTestsR3 `output_then_diverge` | none |
| `c-r3-env-step-bad` | C/Step | EnvViolation: an envStep the contract forbids is no violation | C/SemTestsR3 `envStep_contract_checked` | none |
| `c-r3-ext-knr` | C/Step | ExtTypeOK: a call without a prototype to an old-style definition of the environment has no exceptions of 6.5.2.2p6 (f(1u) for int f(x) int x; is undefined) | C/SemTestsR3 `ext_knr_arg_exception` | none |
| `c-r3-empty-oldstyle` | C/Program | Linked.WF.knrProto: an empty old-style definition int f() { ... } is not checked against prototypes | C/SemTestsR3 `empty_oldstyle_proto_unlinkable` | none |
| `c-r3-incomplete-decay` | C/Expr | arrayExtent: an array of unknown length has extent 0, so a one-past designator decays | C/SemTestsR3 `one_past_incomplete_decay_ub` | none |
| `c-r3-const-local` | C/Step | localKind: const automatic objects are writable, so *(int *)&x = 2 for const int x is defined | C/SemTestsR3 `const_local_readonly` | none |
| `c-r3-const-init` | C/Step | Step.initV: an initialiser is a store, so a const automatic object cannot be initialised | C/SemTestsR3 `const_local_init_ok` | none |
| `c-r3-main-type` | C/Closed | MainDef: main's return type is not checked, so int *main(void) boots | C/SemTestsR3 `ptr_main_not_booted` | none |
| `c-r3-placed-ub` | C/Expr | RedUB.placed: a step that picks a placement and then computes is defined if some placement gives it a result (x += 4 overflowing for one placement of the exposed block is defined) | C/SemTestsR3 `compound_placement_ub` | none |

### Milestone 3, lane G

The open target semantics with the C events (`VerifiedCCSpec/Target/X64/Open.lean`,
docs/TARGET-SEMANTICS.md, *The open semantics with the C events*) has the
last block of the list. Each mutation breaks one rule of the boundary and
is killed by a definitions-only test in `VerifiedCC/Target/OpenTests.lean`
(on meaning: an equation evaluating to `false`, a case analysis left
open, or a step whose premise no longer holds). The run `-j 4` of the
block kills 27/27 in their named tests (lane G2, after the C semantics'
second and third reviews: the operations of `exit` and `abort`,
`envStep`, the I/O operations, and the boot of `int main(void)`; the
hunks of `open-exit-toplevel` and `open-boot-name` follow the new text). The span rules needed `byte` in
`CONT_WORDS`.

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `open-arg-width` | Target/X64/Open | abiOf: an ABI value is not the register's low bits | OpenTests `argVals_low_bits` |
| `open-extcall-width` | Target/X64/Open | Step.extCall: every argument is passed as 64 bits | OpenTests `extCall_widths` |
| `open-ret-width` | Target/X64/Open | Step.extRet: the result is all of `rax`, also for `void` | OpenTests `extRet_void` |
| `open-retout-anywhere` | Target/X64/Open | Step.retOut: return to the environment at any address | OpenTests `retOut_only_at_ra` |
| `open-callin-ra` | Target/X64/Open | Step.callIn: the return address need not be in foreign code | OpenTests `callIn_foreign_ra` |
| `open-intercept-ra` | Target/X64/Open | Intercepted: the unit may execute at the innermost return address | OpenTests `ra_intercepted` |
| `open-alloc-unmapped` | Target/X64/Open | Ops.alloc: unmapped bytes may be allocated | OpenTests `alloc_needs_mapped` |
| `open-alloc-unrecorded` | Target/X64/Open | Ops.alloc: the allocation is not recorded | OpenTests `alloc_needs_mapped` |
| `open-unrecord` | Target/X64/Open | unrecord: a free does not end the allocation | OpenTests `free_unrecords` |
| `open-private-visible` | Target/X64/Open | Private: the units' bytes are private to the environment | OpenTests `scribble_keeps_visible` |
| `open-private-heap` | Target/X64/Open | Private: live allocations are private to the environment | OpenTests `scribble_keeps_heap` |
| `open-scribble-none` | Target/X64/Open | Scribble: private bytes may not change unlisted | OpenTests `scribble_changes_private` |
| `open-exit-toplevel` | Target/X64/Open | Step.exit: only with nothing pending | OpenTests `exit_pending` |
| `open-idle-any` | Target/X64/Open | Step.envIdle: also with nothing pending | OpenTests `idle_needs_pending` |
| `open-boot-name` | Target/X64/Open | CStep.boot: the startup call's event is at address 0, not `main`'s | OpenTests `boot_calls_main` |
| `open-mainret` | Target/X64/Open | CStep.mainRet: the return of `main` is not a call of `exit` | OpenTests `mainRet_exits` |
| `open-exit-returns` | Target/X64/Open | CStep.step: a call of `exit` may return | OpenTests `exit_never_returns` |
| `open-foreign-code` | Target/X64/Open | image: every text piece is foreign code | OpenTests `fixture_open_image` |
| `open-local-label` | Target/X64/Open | entriesOf: a static function's entry at its bare name | OpenTests `iface_two_units` |
| `open-ext-defined` | Target/X64/Open | extOf: a function another unit defines is foreign | OpenTests `iface_two_units` |
| `open-output-writes` | Target/X64/Open | Ops.output: an output writes its byte into memory | OpenTests `output_no_memory` |
| `open-exit-ops` | Target/X64/Open | Step.exit: the operations of `exit` are not checked against memory | OpenTests `exit_ops_checked` |
| `open-abort-ops` | Target/X64/Open | Step.abort: the operations of `abort` are not checked against memory | OpenTests `exit_ops_checked` |
| `open-envstep-any` | Target/X64/Open | Step.envStep: also with no external call pending | OpenTests `envStep_needs_pending` |
| `open-envstep-pops` | Target/X64/Open | Step.envStep: the operations end the pending call | OpenTests `envStep_stays_pending` |
| `open-boot-addr` | Target/X64/Open | CStep.boot: any entry named `main` may be booted, not the label `main` | OpenTests `boot_calls_main` |
| `open-boot-int` | Target/X64/Open | mainEntry: the booted `main` returns 64 bits, not an `int` | OpenTests `boot_calls_main` |

### Milestone 3, lane A4: Lc after the C semantics' third review

`Lc` (`IR/Lc/Sem.lean`) and `Cfg` over block memory (`IR/Cfg/Sem.lean`)
follow the third review of the C semantics: their open semantics carry
the trace so far, which the contracts see (`allowed log`, `diverge log`,
`ContractOK E log`, `EnvViolation log`), with states `State × List
Event` as `C.openLTS`'s; the environment may make operations during an
external call and keep control (`Step.envStep`, `Event.envStep`, a
violation when no call is pending or the contract forbids it). The two
`*-idle-free` blocks follow the new rule text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lc-envstep-free` | IR/Lc/Sem | Step.envStep: the environment may make operations during a call whatever its contract says | IR/Lc/SemTests `lc_envStep_needs_contract` | none |
| `lc-extret-no-log` | IR/Lc/Sem | Step.extRet: the contract sees an empty trace, not the execution's | IR/Lc/SemTests `lc_contract_sees_log` | none |

### PR 10 review 4, C semantics and linking

The fixes of the fourth review (PR 10, round 4), and the requests of the
bridge lanes (forbidden silent divergence, call-ins by address,
environment allocations over the units' objects), have their own block at
the very end of the list, each killed by a definitions-only test in
`VerifiedCC/C/SemTestsR4.lean` (or, for linking, `Target/LinkTests.lean`).
Four earlier hunks follow the new text: `c-callin-shared` (`CallInTarget`
identifies the callee by its address), `c-r1-ext-type` (the declarations
are checked in `ExtDefOK`), `c-r1-conv-align` (a conversion from `void *`
is not checked) and `c-r2-ext-def-type` (`ExtCallOK` also asks
`ExtDefAgrees`); `exit_contract_no_idle` now shows that the only silent
step during `exit` is the violation `envIdleBad` (PR 21's second round:
now the step that keeps the call pending), and a few earlier tests
take the mutated premise either way (`first | ... | trivial`) so that
the new mutants are rejected by their own test, not before it.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-r4-env-ptr-init` | C/Program | EnvBytes: a foreign static initialiser holds only integer bytes, so int (*p)(void) = f; in a foreign unit gives no callable pointer | C/SemTestsR4 `foreign_fnptr_bytes` | none |
| `c-r4-fn-ints` | C/Mem | Decode.fnInts: integer bytes read as a function pointer find objects only (as IntToPtr), so a callback the environment stored cannot be called | C/SemTestsR4 `env_callback_bytes` | none |
| `c-r4-fn-chunk` | C/Value | chunkOf: a function pointer is accessed with the object-pointer chunk | C/SemTestsR4 `env_callback_bytes` | none |
| `c-r4-ext-def-agree` | C/Step | ExtDefAgrees: each call picks a fresh definition, so f() and f(1) both complete | C/SemTestsR4 `ext_def_fixed` | none |
| `c-r4-ext-def-bind` | C/Step | CallStep.external: the definition a call found is not recorded for later calls | C/SemTestsR4 `ext_call_binds` | none |
| `c-r4-pre-log` | C/Step | CallStep.external: the precondition does not see the trace, so a second exit is defined | C/SemTestsR4 `second_call_pre_ub` | none |
| `c-r4-mainret-pre` | C/Closed | CStep.mainRet: returning from main calls exit without checking its precondition | C/SemTestsR4 `main_ret_pre_checked` | none |
| `c-r4-mainret-ub` | C/Closed | CStep.mainRetUB: a failed precondition of the implicit exit is not undefined | C/SemTestsR4 `main_ret_pre_ub` | none |
| `c-r4-conflict-red` | C/Step | Step.exprStep: redexes still step in a conflicting expression | C/SemTestsR4 `conflict_only_ub` | none |
| `c-r4-conflict-call` | C/Step | Step.call: calls are still made in a conflicting expression, so a later exit ends normally | C/SemTestsR4 `conflict_only_ub` | none |
| `c-r4-char-alias` | C/Expr | Touch.Same: a byte access to a scalar is another object, so (x = 1) + (*(unsigned char *)&x = 2) is defined | C/SemTestsR4 `char_alias_conflicts` | none |
| `c-r4-char-alias-span` | C/Expr | Touch.Same: any two accesses to one block are to one scalar, so distinct array elements conflict | C/SemTestsR4 `elements_independent` | none |
| `c-r4-tentative-const` | C/Program | InitBlock.objUnit: writability from GlobalVar.readOnly, so a tentative const int x; is writable | C/SemTestsR4 `tentative_const_readonly` | none |
| `c-r4-extern-const` | C/Program | InitBlock.objEnv: writability from GlobalVar.readOnly, so extern const int y; is writable | C/SemTestsR4 `extern_const_readonly` | none |
| `c-r4-void-round-trip` | C/Value | Conv.ptrToPtr: a conversion from void * is checked for alignment, so a void * round trip of a misaligned int * is undefined | C/SemTestsR4 `void_ptr_round_trip` | none |
| `c-r4-env-align` | C/Program | InitBlock.objEnv: the alignment is the witness declaration's, so _Alignas(32) on another declaration is ignored | C/SemTestsR4 `env_obj_align_all_decls` | none |
| `c-r4-def-align` | C/Program | Linked.WF.alignDef: a definition less aligned than another unit's declaration links | C/SemTestsR4 `def_align_unlinkable` | none |
| `c-r4-idle-bad` | C/Step | Step.envIdleBad restored: a forbidden silent divergence is a finite violation, excusing a later return (PR 21 round 2) | C/SemTestsR2 `exit_contract_no_idle` | C/SemTestsR4 `pending_silent_step` |
| `c-r4-callin-addr` | C/Step | CallInTarget: the callee is not identified by its address, so a call-in at one static f's address may run another unit's f | C/SemTestsR4 `callIn_by_address` | none |
| `c-r4-env-alloc-overlap` | C/Mem | ValidAddr: an allocation of the environment may overlap a live revealed block of the units | C/SemTestsR4 `env_alloc_over_unit_bad` | none |
| `link-r4-no-arity` | Link | link: a foreign function our units call may have no ABI arity (it is then no external, and the call gets stuck) | C/LinkTests `no_arity_rejected` | none |

### Milestone 3, lane G3

The open target semantics after PR 10's fourth review (call-ins by
address) and lane E's findings (the environment's return addresses, the
guard size, the fit of foreign objects, old-style declarations) has the
last block of the list, each killed by a definitions-only test in
`VerifiedCC/Target/OpenTests.lean`. The hunk of `open-boot-name` follows
the new boot event (the address of `main`).

| Mutation | File | Change | Killed by |
|---|---|---|---|
| `open-callin-addr` | Target/X64/Open | Step.callIn: the event carries address 0, not the entry's address | OpenTests `callIn_by_address` |
| `open-ra-ext` | Target/X64/Open | ForeignRet: the environment's return address may be a foreign function's address | OpenTests `callIn_ra_not_ext` |
| `open-guard-min` | Target/X64/Open | guardMin: no guard below the stack is required | OpenTests `boundary_guard` |
| `open-objs-fit` | Target/X64/Open | objsFit: a foreign object smaller than the declaration fits | OpenTests `objs_too_small` |
| `open-loaded-objs` | Target/X64/Open | LinkLoaded: the fit of the declared objects is not assumed | OpenTests `linkLoaded_objsFit` |
| `open-ext-proto` | Target/X64/Open | extOf: an old-style declaration gives a signature with no arguments | OpenTests `iface_old_decl` |
| `open-objs-none` | Target/X64/Open | ifaceOf: the declared objects are not listed | OpenTests `iface_used_decl` (since PR 21: `iface_old_decl`'s object is unused) |

### Milestone 3, lane A5: Lc and Cfg after the C semantics' fourth review

`Lc` (`IR/Lc/Sem.lean`) and `Cfg` over block memory (`IR/Cfg/Sem.lean`)
follow the fourth review of the C semantics: the precondition of a
contract sees the trace (`pre log`, so `CallStep` takes it); the
environment calls an address (`Event.callIn fa`, `CallInTarget` matches
the block revealed at `fa`); silent divergence the contract forbids is a
contract violation (`Step.envIdleBad`; removed in PR 21's second round,
where idling became unconditional). Neither records the environment's
definition of an external function (`Mem.extDefs`): they have no C types
to check a call against it (`IR/Lc/Sem.lean`, `CallStep.external`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lc-r4-idle-bad` | IR/Lc/Sem | Step.envIdleBad restored: a forbidden silent divergence is a finite violation (PR 21 round 2) | IR/Lc/SemTests `lc_idle_forbidden_envBad` | none |
| `lc-r4-callin-addr` | IR/Lc/Sem | CallInTarget: the callee is not identified by its address | IR/Lc/SemTests `lc_callIn_by_address` | none |
| `cfg-r4-idle-bad` | IR/Cfg/Sem | Step.envIdleBad restored: a forbidden silent divergence is a finite violation (PR 21 round 2) | IR/Cfg/SemTests `idle_forbidden_envBad` | none |

### Milestone 3, lane D3: flat and Mx after the C semantics' fourth review

The flat `Cfg` semantics (`IR/Cfg/Flat.lean`) and `Mx`
(`Backend/X64/Mx/Sem.lean`) follow lane A5's port: the environment calls
an address (`Event.callIn fa`; `findByAddr`, the function whose symbol
the layout puts at `fa`), and during a pending external call it may make
operations and keep control (`Event.envStep`). Neither has an `EnvSpec`,
so neither checks `pre` or `diverge`: their environment is the more
permissive side, and a divergence the contract forbids is a silent
divergence on both sides (PR 21's second round).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `flat-callin-any-addr` | IR/Cfg/Flat | findByAddr: the call in ignores the address | Bridge/FlatTests `callIn_decl_addr_bad` | not measured |
| `mx-callin-any-addr` | Backend/X64/Mx/Sem | findByAddr: the call in ignores the address | Backend/X64/Mx/SemTests `callIn_object_addr_envBad` | not measured |
| `flat-envstep-heap` | IR/Cfg/Flat | FStep.envStep: the operations' allocations are not recorded | Bridge/FlatTests `envStep_alloc_heap` | not measured |
| `mx-envstep-heap` | Backend/X64/Mx/Sem | Step.envStep: the operations' allocations are not recorded | Backend/X64/Mx/SemTests `envStep_alloc_heap` | not measured |
| `flat-envstep-bad-unchecked` | IR/Cfg/Flat | EnvWrong: impermissible operations of an envStep are no violation | Bridge/FlatTests `envStep_read_reserved_bad` | not measured |
| `mx-envstep-bad-unchecked` | Backend/X64/Mx/Sem | EnvWrong: impermissible operations of an envStep are no violation | Backend/X64/Mx/SemTests `envStep_retaddr_envBad` | not measured |

A program store writes only bytes known to be writable (`Mx.writable`,
`Cfg.writableB`: the stack, the units' objects that are not read-only,
including the objects they declare, and the environment's live
allocations outside the units' symbols), so that `Mx` is no more defined
than the machine, which faults on foreign read-only data and on padding
inside the units' `.rodata`. `readOnly` (`readOnlyB`) now guards the
environment's writes only, so `mx-readonly-none` is killed by
`env_write_readonly_envBad`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mx-store-mapped` | Backend/X64/Mx/Sem | exec .store: every mapped byte that is not read-only is writable | Backend/X64/Mx/SemTests `store_padding_wrong` | not measured |
| `mx-writable-heap-syms` | Backend/X64/Mx/Sem | writable: an allocation of the environment makes the units' symbols writable | Backend/X64/Mx/SemTests `store_heap_over_rodata_wrong` | not measured |
| `mx-writable-no-heap` | Backend/X64/Mx/Sem | writable: the environment's live allocations are not writable | Backend/X64/Mx/SemTests `store_heap_ok` | not measured |
| `mx-writable-no-globals` | Backend/X64/Mx/Sem | writable: the units' writable objects are not writable | Backend/X64/Mx/SemTests `store_global_ok` | not measured |
| `mx-writable-defs-only` | Backend/X64/Mx/Sem | writable: an object the units only declare is not writable | Backend/X64/Mx/SemTests `store_declared_ok` | not measured |
| `mx-writable-readonly` | Backend/X64/Mx/Sem | writable: read-only objects are writable | Backend/X64/Mx/SemTests `store_rodata_wrong` | not measured |
| `mx-writable-no-stack` | Backend/X64/Mx/Sem | writable: the stack is not writable | Backend/X64/Mx/SemTests `store_stack_ok` | not measured |
| `flat-store-mapped` | IR/Cfg/Flat | FStep.instrWrong: every mapped byte that is not read-only is writable | Bridge/FlatTests `store_padding_wrong` | not measured |
| `flat-store-heap-ignored` | IR/Cfg/Flat | FStep.instr: the activation's live allocations are not passed | Bridge/FlatTests `store_heap_ok` | not measured |
| `flat-writable-heap-syms` | IR/Cfg/Flat | writableB: an allocation of the environment makes the units' symbols writable | Bridge/FlatTests `store_heap_over_rodata_wrong` | not measured |
| `flat-writable-no-globals` | IR/Cfg/Flat | writableB: the units' writable objects are not writable | Bridge/FlatTests `store_global_ok` | not measured |
| `flat-writable-defs-only` | IR/Cfg/Flat | writableB: an object the units only declare is not writable | Bridge/FlatTests `store_declared_ok` | not measured |
| `flat-writable-no-stack` | IR/Cfg/Flat | writableB: the stack is not writable | Bridge/FlatTests `store_stack_ok` | not measured |

### Milestone 3, lane C4: the image's area

The environment never allocates over the loaded program
(`EnvSpec.imageArea`: its stack and static storage, fixed at link time):
an allocation meeting the area is a contract violation, also over a block
of the units whose address the semantics has not revealed, and over the
stack, which the semantics does not know (docs/C-SEMANTICS.md, *The
environment*). The hunks of `c-env-alloc-unshared`, `c-contract-extret`,
`c-r2-impossible-read`, `c-r2-io-output` and `lc-extret-no-log` follow
the new argument of `Mem.EnvOps` and `Mem.EnvBadOps`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-c4-area-allocbad` | C/Env | EnvBadOps.allocBad: an allocation meeting the image's area is no contract violation | C/SemTestsR4 `env_alloc_over_unrevealed_bad` | not measured |
| `c-c4-area-envops` | C/Env | EnvOps.alloc: the environment may allocate over the image's area | C/SemTestsR4 `env_alloc_over_stack_bad` | not measured |
| `c-c4-area-step` | C/Step | EnvViolation: the environment's operations are checked without the image's area | C/SemTestsR4 `env_alloc_area_violation` | not measured |

### Milestone 3, lane A8: `const` objects in `Lc`

The C semantics allocates a `const` automatic object read-only
(`localKind`) and writes its initial value by initialisation
(`Mem.Initialise`, which a read-only object admits). `Lc` follows it: a
slot declaration records whether its object may be modified
(`SlotDecl.writable`, from `C.constObj`), `AllocSlots` allocates the
block of that kind, parameters are initialised (`BindParams`), and the
lowering emits an initialiser as an `init` instruction
(`InstrStep.init`, `Mem.Initialise`), not a `store`. The memories of the
two semantics therefore stay equal on `const` objects.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lc-slot-kind` | IR/Instr/Sem | AllocSlots: a slot is allocated writable whatever its declaration | IR/Lc/SemTests `lc_slot_readonly` | Proof/Lower/SimAlloc |
| `lc-init-store` | IR/Instr/Sem | InstrStep.init: an initialisation is a store (undefined on a read-only object) | IR/Lc/SemTests `lc_init_const` | none |
| `lower-slot-writable` | Compile/Lower | Lower.func: a `const` object's slot is declared writable | IR/Lc/LowerTests `lower_const_local` | Proof/Lower/CodeFunc, Proof/Lower/Total |
| `lower-init-as-store` | Compile/Lower | Lower.initStep: an initialiser is lowered to a store | IR/Lc/LowerTests `lower_const_local` | Proof/Lower/CodeStmt |

### Milestone 3, lane A7: contracts do not see `Mem.extDefs`

The precondition of a contract is given the memory with the definitions
the execution's calls bound erased (`Mem.envView`), in C (`CallStep.external`,
`CStep.mainRet`, `CStep.mainRetUB`), `Lc` and `Cfg`: the bookkeeping is
the semantics', which the IRs do not keep (docs/C-SEMANTICS.md, *External
contracts*). The hunks of `c-r4-pre-log`, `c-r4-mainret-pre` and
`c-r4-mainret-ub` follow the new argument.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `c-a7-pre-view-call` | C/Step | CallStep.external: the precondition sees the definitions earlier calls bound | C/SemTestsR4 `ext_pre_blind` | not measured |
| `c-a7-pre-view-mainret` | C/Closed | CStep.mainRet: the precondition of the implicit exit sees the definitions calls bound | C/SemTestsR4 `main_ret_pre_blind` | not measured |
| `lc-a7-pre-view` | IR/Lc/Sem | CallStep.external: the precondition sees `Mem.extDefs` | IR/Lc/SemTests `lc_ext_pre_blind` | not measured |
| `cfg-a7-pre-view` | IR/Cfg/Sem | CallStep.external: the precondition sees `Mem.extDefs` | IR/Cfg/SemTests `ext_pre_blind` | not measured |

### Milestone 3, the linked file

The ELF reader (`Target/Elf.lean`), the model of a linked file
(`Target/ImageCheck.lean`) and the read-back of our code by the asm
library's decoder and by `objdump` (`Target/Disasm.lean`) have their own
block at the very end of the list, killed by `Target/ElfTests.lean` and
`Target/ImageTests.lean`. Most of those tests compare strings or parse
bytes with functions the kernel does not reduce, so they are proofs of
`True` whose `run_tac expectEq a b` fails the elaboration unless `a == b`;
`run_tac` (a tactic; the command is `run_cmd`) is in `CONT_WORDS`.
`img-subtract` changes two hunks: with only one, the mutant is
equivalent (the guard `b ≤ cur` makes `max cur b` equal to `b`).

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
224/224 killed, 405 s).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `elf-seg-write` | Elf | File.rawSection: a section is writable only by its own flags, not its segment's PF_W | ElfTests `elf_seg_write` | none |
| `elf-seg-exec` | Elf | File.rawSection: a section is executable only by its own flags, not its segment's PF_X | ElfTests `elf_seg_exec` | none |
| `elf-pages` | Elf | Segment.pages: segments are compared by bytes, not pages, so two sharing a page load | ElfTests `elf_page_overlap` | none |
| `elf-offset` | Elf | File.rawSection: a section's file offset is not checked against its segment's mapping | ElfTests `elf_offset` | none |
| `elf-nobits` | Elf | File.rawSection: a SHT_NOBITS section may lie in its segment's file part | ElfTests `elf_nobits_in_file` | none |
| `elf-interp` | Elf | File.isDynamic: a program interpreter alone does not make the file dynamic, so it is read as static (lane D; before it, File.staticErrors refused every interpreter) | ElfTests `elf_interp` | none |
| `elf-locals` | Elf | File.rawSymbols: local symbols are taken as the image's global symbols | ElfTests `elf_ok_syms` | none |
| `img-reloc-got` | ImageCheck | staticRelocTypes: R_X86_64_GOTPCREL is taken as a static relocation | ImageTests `reloc_gotpcrel` | none |
| `img-subtract` | ImageCheck | subtract: a piece inside an earlier one moves the cursor back, so foreign pieces overlap ours | ImageTests `subtract_nested` | none |
| `img-place-ambiguous` | ImageCheck | place: an anchor naming several symbols of the image is placed at the first | ImageTests `place_ambiguous` | none |
| `dis-decode-cmp` | Disasm | decodeErrors: the decoder's instruction is not compared with the model's | ImageTests `decode_wrong_reg` | none |
| `dis-decode-len` | Disasm | decodeErrors: the decoder's length is not compared with the layout's | ImageTests `decode_short` | none |
| `dis-objdump-missing` | Disasm | disasmErrors: an instruction objdump does not start is accepted | ImageTests `disasm_missing` | none |
| `dis-objdump-text` | Disasm | disasmErrors: objdump's text is not compared with the model's instruction | ImageTests `disasm_wrong_mnem` | none |

PR 18's first review adds the blocks below (a second list at the very
end) and updates five hunks of the block above to the changed code:
`elf-seg-write` and `elf-seg-exec` now replace the segment's permission
by the section's (the view is the segment's), and `dis-objdump-missing`
and `dis-objdump-text` follow the rows that keep their bytes and section.
`dis-objdump-len` is removed: comparing the row's bytes with the image's
`n` bytes compares its length too, so a separate length check is
redundant and its mutant equivalent (`disasm_long` is now killed by the
bytes comparison, `dis-objdump-bytes`). Mutants of `boundaryProblems`,
`segmentProblems` and `entryProblems` are not listed: the theorems
`boundaryProblems_nil`, `segmentProblems_nil` and `entryProblems_nil` in
the same file reject each of them (a dropped condition makes the stated
fact false), before the regression tests `boundary_*`,
`segment_in_code` and `entry_*` run.

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
237/237 killed, about 460 s). `chk-cover` drops the coverage of the interval form of
`pieceOk`; the coverage and per-section conditions of `pieceMapped` and
`bssOk` are not listed, as `check_initMem` (through `pieceMapped_spec`
and `bssOk_spec`) rejects their mutants.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `elf-perm-exec` | Elf | File.rawSection: an SHF_EXECINSTR section may lie in a segment without PF_X | ElfTests `elf_seg_perm` | none |
| `elf-perm-write` | Elf | File.rawSection: an SHF_WRITE section may lie in a segment without PF_W | ElfTests `elf_seg_perm` | none |
| `elf-perm-read` | Elf | File.rawSection: a section may lie in a segment without PF_R | ElfTests `elf_seg_perm` | none |
| `elf-entry` | Elf | File.toRawImage: the entry point need not be in an executable section | ElfTests `elf_entry` | none |
| `elf-page` | Elf | parseSegment: p_vaddr and p_offset need be congruent only modulo p_align, not the page | ElfTests `seg_page` | none |
| `elf-align-pow2` | Elf | parseSegment: p_align need not be a power of two | ElfTests `seg_align_pow2` | none |
| `elf-shndx` | Elf | parseSymbols: a symbol's ordinary section index may be past the section table | ElfTests `elf_shndx` | none |
| `elf-reloc-section` | Elf | parseRelocs: a relocation's address need not be in the section sh_info names | ElfTests `reloc_in_section` | none |
| `chk-cover` | LinkCheck | pieceOk: a piece need not be covered by sections, only every section meeting it of its kind | LinkTests `check_uncovered_code` | none |
| `img-anchor-weak` | ImageCheck | place: a weak symbol of the unit may be an anchor | ImageTests `place_weak_anchor` | none |
| `img-anchor-binding` | ImageCheck | place: a local anchor may match a global symbol of its name | ImageTests `place_local` | none |
| `img-symtype-object` | ImageCheck | symTypeProblems: an object of ours may have any ELF type (STT_NOTYPE) | ImageTests `symtype_object` | none |
| `dis-objdump-section` | Disasm | disasmErrors: objdump's rows of every section at the address are read, not the image's section's | ImageTests `disasm_other_section` | none |
| `dis-objdump-bytes` | Disasm | disasmErrors: objdump's bytes are not compared with the image's | ImageTests `disasm_wrong_bytes` | none |

PR 18's second review adds the blocks below, and `img-anchor-binding`
follows the exact binding test (`s.bind == bind`). Mutants of
`exportProblems`, `fetchOk` and of the writable-segment condition of
`segmentProblems` are not listed: `exportProblems_nil`, `fetchOk_spec`
and `segmentProblems_nil` reject them (the regression tests
`export_fetch` and `segment_wx_in_code` stay). The driver's `LC_ALL=C`
for `objdump` is checked by `tests/link-image.sh` only (a French locale).

Run of 2026-12-13 (`scripts/mutation-check.sh -j 4`, the whole list:
247/247 killed, about 470 s).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `elf-ro-tail` | Elf | File.staticErrors: a segment that is not writable may have a zero-filled tail | ElfTests `elf_ro_tail` | none |
| `elf-canonical` | Elf | parseSegment: a loadable segment may end above 2^47 | ElfTests `seg_canonical` | none |
| `elf-dup-section` | Elf | File.rawSections: a checked section may share its name with another section | ElfTests `elf_dup_section` | none |
| `elf-str-end` | Elf | str: a string may run past the end of its table | ElfTests `str_unterminated` | none |
| `elf-reloc-compressed` | Elf | parseRelocs: a relocation of a section that is not allocated (compressed, or at an address) is checked against the section's address range (third review's hunk) | ElfTests `reloc_compressed` | none |
| `img-anchor-section` | ImageCheck | place: an anchor's piece need not be inside the allocated section its symbol indexes | ImageTests `place_section_binding` | none |
| `img-anchor-bind-exact` | ImageCheck | place: a local anchor may match any binding but STB_GLOBAL (weak, GNU unique) | ImageTests `place_section_binding` | none |
| `img-foreign-conflict` | ImageCheck | foreignConflicts: two arities for one foreign function are accepted | ImageTests `foreign_conflict` | none |
| `img-contract` | ImageCheck | contractProblems: our units may refer to a foreign code label without a contract | ImageTests `contract_needed` | none |
| `dis-dashdash` | Disasm | listingArgs: no -- before the file, so a name starting with - is an option | ImageTests `listing_dashdash` | none |

PR 18's third review adds the blocks below. `elf-reloc-compressed`
follows the changed relocation check (a section that is not allocated is
not checked at all), and `dis-objdump-text` the read-back that now also
reads `objdump`'s prefixes. Mutants of `roSegmentProblems`, like those of
`segmentProblems`, are not listed: `roSegmentProblems_nil` (part of
`checkFile_nil`) rejects them before the regression test
`segment_in_rodata` runs; likewise `fetchOk_spec` for the erased-label
case of `fetchOk`, except the mutant `img-fetch-erased`, which keeps the
proof valid (a stricter `fetchOk`) and fails the test.

Run of 2026-12-13 (`scripts/mutation_check.py -j 4`, the whole list:
258/258 killed, about 460 s). The page-granularity case of the read-only
range moved to `ElfTests.ro_segment_page`, so that `elf-pages` still
fails in `ElfTests` (`elf_page_overlap`) and not first in `ImageTests`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `link-r5-mentions` | Link | link: noArity looks only at the names a unit leaves undefined, not a call of its own weak function | LinkTests `weak_self_call_no_arity` | none |
| `img-contract-mentions` | ImageCheck | contractProblems: only the names a unit leaves undefined need a contract | ImageTests `contract_weak_self` | none |
| `elf-phnum-cap` | Elf | File.staticErrors: a program-header table of up to 64 KiB (more than the page Linux loads) is accepted | ElfTests `elf_phnum` | none |
| `elf-phnum-zero` | Elf | File.staticErrors: an executable with no program headers is accepted | ElfTests `elf_phnum` | none |
| `img-reloc-by-address` | ImageCheck | relocProblems: only relocations whose section is allocated are read, so one naming another is lost | ImageTests `reloc_by_address` | none |
| `elf-bss-offset` | Elf | parseSegment: a segment with no file contents must have its offset inside the file | ElfTests `seg_bss_offset` | none |
| `elf-section-overlap` | Elf | File.sectionOverlapErrors: overlapping allocated sections are copied before the overlap is found | ElfTests `elf_section_overlap` | none |
| `dis-prefixes` | Disasm | prefixesOk: objdump may print a prefix the model's instruction does not have | ImageTests `disasm_prefix` | none |
| `dis-prefixes-twice` | Disasm | prefixesOk: objdump may print an allowed prefix twice | ImageTests `prefixes_flags` | none |
| `img-fetch-erased` | ImageCheck | fetchOk: the empty data of an erased weak label at an export's address makes it unfetchable | ImageTests `export_erased_alias` | none |
| `img-loader-start` | ImageCheck | loaderProblems: the loader-only check does not check the startup symbol | ElfTests `loader_only` | none |

PR 18's fourth review adds the blocks below, and `dis-dashdash` follows
the changed argument (the `./` for a name starting with `@`). The
string-table name cache of `parseSymbols` has no block: it changes no
result, only the memory used. The weak-tie and callee checks inside
`model` (the calls of `weakTies` and `foreignCodeLabels`) are covered by
`tests/link-image.sh` only (`wfn-weak.s` linked first, `wfn-data.s`),
since no Lean test builds a model from a file.

Run of 2026-12-13 (`scripts/mutation_check.py -j 4`, the whole list:
269/269 killed, about 530 s).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `img-call-target` | ImageCheck | callTargetProblems: a branch to any address with a value passes, a foreign data object's included | ImageTests `call_target` | none |
| `img-call-target-ext` | ImageCheck | callTargetProblems: a branch to a declared foreign function is refused | ImageTests `call_target` | none |
| `img-branch-targets` | ImageCheck | branchTargets: a call's or jmp's .rel operand is not a branch target | ImageTests `call_target` | none |
| `img-callee-contract` | ImageCheck | foreignCodeLabels: a foreign callee outside code needs no contract | ImageTests `contract_callee_data` | none |
| `img-weak-tie` | ImageCheck | weakTies: a weak definition of ours losing to a weak foreign one passes | ImageTests `weak_tie` | none |
| `img-weak-tie-strong` | ImageCheck | weakTies: a weak definition of ours losing to a strong foreign one is refused too | ImageTests `weak_tie` | none |
| `elf-xnum` | Elf | File.staticErrors: e_phnum = PN_XNUM, with the count in section 0, is accepted | ElfTests `elf_xnum` | none |
| `elf-xnum-flag` | Elf | parseHeader: PN_XNUM is not recorded once the count is read from section 0 | ElfTests `elf_xnum` | none |
| `dis-nop-xchg` | Disasm | nopXchgOk: objdump's xchg of two different registers passes as the model's two-byte nop | ImageTests `nop_xchg` | none |
| `img-symtype-winner` | ImageCheck | symTypeProblems: the first definition of a name is compared, not the link model's winner | ImageTests `symtype_shared_addr` | none |
| `dis-at-path` | Disasm | listingArgs: an image name starting with @ is passed as is (objdump reads a response file) | ImageTests `listing_at` | none |

PR 18's fifth review adds the blocks below. `img-call-target`,
`img-call-target-ext`, `dis-nop-xchg` and `img-reloc-by-address` follow the changed definitions
(the resolved destinations; the one `xchg %ax,%ax` rendering), and
`img-symtype-winner` now replaces the link model's winner by the first
definition of the name, killed by `symtype_shared_addr`. The call of
`relocOverlapErrors` in `Elf.parse` has no block: it is covered by
`tests/link-image.sh` only (`reldup`, also with `--loader-only`), since
no Lean test builds a file with relocation tables.

Run of 2026-12-13 (`scripts/mutation_check.py -j 4`, the whole list:
285/285 killed, about 580 s; `img-reloc-by-address`, which first did not apply, was updated and rerun alone, killed).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `img-call-dest-label` | ImageCheck | branchDests: a call's or jmp's destination is its operand's label's address, not the operand's value | ImageTests `call_dest` | none |
| `img-const-add` | ImageCheck | constValue: the right operand of an addition (helper+1's addend) is dropped | ImageTests `call_dest` | none |
| `img-call-dest-none` | ImageCheck | callTargetProblems: a branch whose destination has no value passes | ImageTests `call_dest` | none |
| `img-jcc-dest` | ImageCheck | branchDests: a jcc's or jrcxz's destination is not checked | ImageTests `call_dest` | none |
| `dis-nop-xchg-self` | Disasm | nopXchgOk: any self-exchange (xchg %ecx,%ecx, no nop) passes as the model's two-byte nop | ImageTests `nop_xchg_self` | none |
| `dis-nop-xchg-len` | Disasm | nopXchgOk: xchg %ax,%ax passes for a nop of any length | ImageTests `nop_xchg_self` | none |
| `elf-reloc-overlap` | Elf | relocOverlapErrors: overlapping relocation tables are accepted | ElfTests `reloc_overlap` | none |
| `elf-reloc-overlap-empty` | Elf | relocOverlapErrors: an empty relocation table inside another is refused | ElfTests `reloc_overlap` | none |
| `img-unloaded-relocs` | ImageCheck | relocProblems: a debug section's relocations at our addresses are read as ours | ImageTests `reloc_unloaded` | none |
| `img-unloaded-name` | ImageCheck | unloadedRelocs: a relocation section of another name naming a debug section is left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-alloc` | ImageCheck | unloadedRelocs: the relocations of an allocated section of the right name are left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-null` | ImageCheck | unloadedRelocs: a relocation section naming an SHT_NULL section is left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-range` | ImageCheck | unloadedRelocs: a relocation outside its debug section's addresses is left out | ImageTests `reloc_unloaded` | none |
| `img-unloaded-compressed` | ImageCheck | unloadedRelocs: a compressed debug section's relocations are checked against its compressed size | ImageTests `reloc_unloaded` | none |
| `img-symtype-foreign-winner` | ImageCheck | symTypeProblems: a name a foreign definition wins is checked against our losing declaration | ImageTests `symtype_object` | none |
| `elf-dup-seen` | Elf | File.rawSymbols: the names seen are not recorded, so a duplicate global symbol passes | ElfTests `elf_dup_global` | none |

### PR 15 review 1, first-slice intake

The first mutations of the intake (`VerifiedCCSpec/Frontend/Slice.lean`),
killed by kernel-checked tests on hand-built programs in
`tests/lean/IntakeTests.lean` (module `IntakeTests` of the `Tests`
library: `module_of` names the modules under `tests/lean/` from there).
The `#guard` tests of the same file, which elaborate C text, repeat the
cases through the frontend.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-r1-range` | Frontend/Slice | Slice.checkLocal: a GNU range temporary __range.N is in the slice, so a read of it may precede its assignment | IntakeTests `range_temp_rejected` | none |
| `s1-r1-range-source` | Frontend/Slice | Slice.isRangeTemp: a user's shadowed __range (renamed __range.N) is taken for a temporary | IntakeTests `user_range_name_accepted` | none |
| `s1-r1-fun-align` | Frontend/Slice | Slice.checkFunction: GNU aligned(N) is rejected on a declaration only, not on a defined function | IntakeTests `fun_align_rejected` | none |
| `s1-r1-prune-none` | Frontend/Slice | Slice.prune: nothing is removed, so an unused <math.h> helper rejects the unit | IntakeTests `unused_helper_pruned` | none |
| `s1-r1-prune-used` | Frontend/Slice | Slice.prune: a used header helper is removed too, so its use is not checked | IntakeTests `used_helper_kept` | none |
| `s1-r1-prune-transitive` | Frontend/Slice | Slice.reachable: only the helpers the unit's own definitions name are kept, not those they reach through other helpers | IntakeTests `helper_via_helper_kept` | none |
| `s1-r1-prune-provenance` | Frontend/Slice | Slice.funPrunable: any unused static definition is removed, the user's own included | IntakeTests `user_static_checked` | none |
| `s1-r1-prune-linkage` | Frontend/Slice | Slice.funPrunable: an unused header definition with external linkage is removed | IntakeTests `external_header_def_checked` | none |

The driver's refusal of `-D`/`-U` of the frontend's feature macros
(`Driver.reservedMacroArg?`) is not a trusted definition and its string
functions do not reduce in the kernel; it is tested by `#guard`s in
`tests/lean/DriverTests.lean` and by `tests/run.sh`.

### Integration round 2, the loaded image's footprint

The footprint the main statements ask the environment's image area to
cover (decision 12, `Target/X64/Open.lean`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `open-footprint-red` | Target/X64/Open | Open.footprint: the 16 bytes below the stack are not in the footprint | OpenTests `footprint_below_stack` | not measured |
| `open-footprint-code` | Target/X64/Open | Open.footprint: the `.text` hull is not in the footprint | OpenTests `footprint_code` | not measured |


## Milestone 3, lane A15: the facts of the first slice

`Lower.func` rejects a function returning a function pointer
(`retFnPtr`), so that a lowered function's C result type lowers to its
own (`RetsOK`). Every object of the startup memory has a positive size
(C17 6.2.6.1p2): the environment's own static storage (`EnvStatic`) and
its external objects (`InitBlock.objEnv`), and, by `Typed`, the units'
objects (C17 6.7.6.2p1: `int a[0]` is a constraint violation).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lower-ret-fnptr` | Compile/Lower | Lower.func: a function returning a function pointer is lowered | IR/Lc/LowerTests `lower_fnptr_ret` | Proof/Lower/Total, Proof/Lower/CodeFunc |
| `c-env-static-size` | C/Program | EnvStatic: the environment's own static storage may have size 0 | C/SemTestsR1 `env_static_zero_size` | Proof/Lower/SliceFacts |
| `typed1-global-size` | Frontend/Typed | Typed.check: a global needs only a size, so `int a[0]` is accepted | IR/Lc/LowerTests `typed_global_size` | Proof/Lower/SliceFacts |

## Milestone 3, integration A: the unit's declarations

`Lower.unit` keeps a bodiless function in the unit's `decls` only if the
unit uses it (`C.usedSyms`, as `Lower.unitRefs`), so that an unused
prototype from a header does not reach the unit's interface.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lower-unused-decl` | Compile/Lower | Lower.unit: an unused function declaration is kept in `decls` | IR/Lc/LowerTests `lower_unused_decl` | |

## Milestone 3, integration A: `const` declarations

`Lower.global` makes a declaration of a `const` object read-only
(`C.constObj`), as its C block is (`C.objKind`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lower-const-decl` | Compile/Lower | Lower.global: a `const` declaration keeps the frontend's flag (writable) | IR/Lc/LowerTests `lower_const_decl` | |

## Milestone 3, integration A: initialisations target slots

`InstrStep.init` requires the initialised object to be the current
instance of one of the activation's slots, since the compiled `init` is a
plain store (`FAct.instr`), sound only in the stack.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lc-init-slot` | IR/Instr/Sem | InstrStep.init: any object, not only a current slot instance, may be initialised | IR/Lc/SemTests `lc_init_not_slot` | |

## Milestone 3, integration J: prototyped declarations and calls

`Lc.CallStep.external` checks a call's signature against every
declaration of the callee in the units (`Lc.ExtSigOK`, lane E6). C's
check of the call (`C.ExtCallOK`) implies it for prototyped types only
(`Proof.Common.extSigOK_of_extCallOK`), so `Typed` asks every function
type of the slice to be prototyped (`funTypeOk`, also a call's type) and
every declaration the unit uses (`check`), as `Slice.checkFunType` does;
`Proof.Lower.decls_proto` gives the lowered declarations' premise.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-decl-proto` | Frontend/Typed | check: a used declaration need not be prototyped | IR/Lc/LowerTests `typed_decl_proto` | Proof/Lower/Syms |
| `typed1-funtype-proto` | Frontend/Typed | funTypeOk: a function type need not be prototyped | IR/Lc/LowerTests `typed_funType_proto` | Proof/Lower/SimCall (after the E6 thread) |

### Milestone 3, lane E5: emission's checks

`emit` refuses, with an internal error, a unit that fails `unitChecks`
(`Backend/X64/Emit.lean`): a function of more than six parameters, a
return of another width than the result type's, a direct call of an
internal function the unit does not define, or a model directive that
is not placeable (an instruction of size zero, that is an encoding
failure, or a non-inert directive of size zero). Emission's correctness
assumes each (`Proof/Emit/EmitChecks.lean`); `Emit.total` owes them.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `emit-params-seven` | Backend/X64/Emit | unitChecks: seven parameters pass | Proof/Emit/Tests `seven_params_unchecked` | not measured |
| `emit-ret-width` | Backend/X64/Emit | retWidthOk: a return's width is not checked | Proof/Emit/Tests `ret_width_unchecked` | not measured |
| `emit-internal-call` | Backend/X64/Emit | callResolved: an undefined internal callee passes | Proof/Emit/Tests `undef_internal_unchecked` | not measured |
| `emit-instr-size0` | Backend/X64/Emit | dirPlaceable: an instruction of size zero passes | Proof/Emit/Tests `placeable_cases` | not measured |
| `emit-bytes-size0` | Backend/X64/Emit | dirPlaceable: nonempty data of size zero passes | Proof/Emit/Tests `placeable_cases` | not measured |
| `emit-word-size0` | Backend/X64/Emit | dirPlaceable: a nonzero-width word of size zero passes | Proof/Emit/Tests `placeable_cases` | not measured |
| `emit-sections-unchecked` | Backend/X64/Emit | unitChecks: the model's directives are not checked | Proof/Emit/Tests `placeable_cases` | not measured |

### Integration round 3, the foreign definitions of the declarations

The link-time check of the open loader assumption (`Open.declsFit`,
`Target/X64/Open.lean`), killed by `decide` tests on a hand-built linked
program (`declsL`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `decls-align` | Target/X64/Open | declsFit: a declared object's address need not be a multiple of its alignment | OpenTests `decls_misaligned` | not measured |
| `decls-size` | Target/X64/Open | declsFit: a declared object need only start inside a foreign piece | OpenTests `decls_too_large` | not measured |
| `decls-kind` | Target/X64/Open | declsFit: a declared object may lie in foreign code | OpenTests `decls_in_text` | not measured |
| `decls-func` | Target/X64/Open | declsFit: a declared object's symbol may be a function | OpenTests `decls_func_symbol` | not measured |
| `decls-disjoint` | Target/X64/Open | declsFit: two declared objects may overlap | OpenTests `decls_overlap` | not measured |
| `decls-extern` | Target/X64/Open | declsFit: an external may lie outside foreign code | OpenTests `decls_extern_not_text` | not measured |
| `decls-ext` | Target/X64/Open | declsFit: only the externals, not the interface's declared foreign functions, must lie in foreign code | OpenTests `decls_ext_not_text` | not measured |
| `decls-loaded` | Target/X64/Open | LinkLoaded: the placement of the declarations' foreign definitions is not assumed | OpenTests `linkLoaded_declsFit` | not measured |

### Integration round 3, the pieces apart from the stack

The loader assumption of a linked program (`Link.LinkLoaded.pieces`,
`Target/X64/Link.lean`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `link-pieces-zero` | Target/X64/Link | LinkLoaded.pieces: a piece may lie at address 0 | LinkTests `atZero_not_loaded` | not measured |
| `link-pieces-stack` | Target/X64/Link | LinkLoaded.pieces: a piece may overlap the stack | LinkTests `onStack_not_loaded` | not measured |

### Integration round 3, the stack's alignment

The loader assumption's stack alignment (`X64.Loaded.stackAlign`,
`Target/X64/Machine.lean`: the psABI's page size and process-entry `%rsp`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `loaded-top-align8` | Target/X64/Machine | Loaded.stackAlign: `top` need only be 8-byte aligned | Spike/TargetTests `unaligned_stack_not_loaded` | not measured |
| `loaded-lo-align8` | Target/X64/Machine | Loaded.stackAlign: `stackLo` need only be 8-byte aligned | Spike/TargetTests `unaligned_stackLo_not_loaded` | not measured |

### Integration round 3: the sections' alignment

Emission records each section's alignment (`secAlign`, the largest
`2 ^ Nat.log2 g.align` of the objects it defines there, in
`ObjSection.align`), and `unitChecks` asks every defined object's
alignment to be a positive power of two (`globalAlignOk`), so that a
section placed at a multiple of its alignment aligns its objects
(`Proof/Emit/SecAlign.lean`, `linked_global_aligned`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `emit-secalign-one` | Backend/X64/Emit | secAlign: every section has alignment 1 | Proof/Emit/Tests `secAlign_cases` | not measured |
| `emit-global-align-unchecked` | Backend/X64/Emit | globalAlignOk: a defined object of any alignment passes | Proof/Emit/Tests `global_align_cases` | not measured |

### Integration round 3: aligned sections in the link premise

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `main-bases-aligned` | VerifiedCCSpec/Correctness | LinkedFrom: a section may be placed off its alignment | Main/Compose `linkedFromObj_of` | not measured |
| `linkcheck-align-unchecked` | Target/LinkCheck | alignErrors: a misaligned section passes | Target/LinkTests `misaligned_section_rejected` | not measured |

### Integration round 3: the interface intercepts only used, callable functions

The interface's foreign functions (`Open.extOf`, `Target/X64/Open.lean`):
only used declarations with at most six parameters, so the loader
assumption `Boundary.arity` is not vacuous for an unused header
declaration.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `extof-unused` | Target/X64/Open | extOf: an unused declaration is intercepted | Target/OpenTests `iface_two_units` | not measured |
| `extof-arity` | Target/X64/Open | extOf: a declaration with more than six parameters is intercepted | Target/OpenTests `iface_seven_params` | not measured |


The first-slice intake's rule that a function with internal linkage is
defined in its unit (`Slice.checkStaticDecl`, C17 6.9p3; integration
round 3).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-static-decl` | Frontend/Slice | Slice.checkStaticDecl: a static function declared and never defined is accepted | IntakeTests `static_undefined_rejected` | tests/intake `reject/staticdecl.c` (not measured) |

Lane E7: `Emit.symName` names a symbol of internal linkage only if its
unit defines the label (5fc22a0).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `emit-e7-symname-undefined` | Backend/X64/Emit | Emit.symName: an internal symbol is named `tag.name` whether or not its unit defines the label | Proof/Emit/Tests `symName_internal_defined` | not measured |

## Milestone 3, integration J: the linked-image check passes `writable`

`ImageCheck.place` (and `CompiledUnit.toProgram`) give each of our units'
components its `writable` objects (`CompiledUnit.writable`), so the link
model's `LinkError.readOnlyObject` (lane E6, mutation
`link-e6-readonly-object`) applies to a checked file. That plumbing has
no block: it is covered by `tests/link-image.sh` only (`roMain` against a
foreign `.rodata` `y` passes, `rwMain` is rejected with
`readOnlyObject "y"`), since no Lean test builds a linked file. The
compiled unit's side (emission's and `Obj.component`'s writable lists)
has blocks since PR 21's first review (below).

## Milestone 3, lane A22: a call's type is its callee's declaration's

`Typed` asks a call's function type to be compatible with the unit's
declaration of the callee (`Typed.calleeCompat`; C17 6.5.2.2p2, p9 and
6.7.6.3p15), so that the signature the lowering gives a direct call
(`sigOf?` of the call's type) is that of the callee's lowered
declaration (emission's `callDeclared`, `IfaceMx.callDecl`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-callee-compat` | Frontend/Typed | calleeCompat: any declaration of the callee is accepted | IR/Lc/LowerTests `typed_callee_compat` | not measured |

The lowered unit's globals are the objects it defines, or declares and
uses (`Lower.unit`, as `unitRefs` and `decls`): an unused declaration is
no symbol of the linked program, so `C.Linked.WF` (its compatible types,
its definition in its unit for internal linkage) says nothing of it, and
`IfaceMx.sameSize` and `objLocalDef` would not hold of it.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lower-unused-obj-decl` | Compile/Lower | Lower.unit: every object declaration is a global | IR/Lc/LowerTests `lower_unused_obj_decl` | not measured |

Emission checks that a direct call of an external function the unit does
not define has a declaration of the call's widths (`callDeclared` in
`unitChecks`, internal error otherwise, owed by `Emit.total`; true of
the lowering since `Typed.calleeCompat`), which `IfaceMx.callDecl`
takes.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `emit-call-declared` | Backend/X64/Emit | callDeclared: an undeclared external call is accepted | Proof/Emit/Tests `undeclared_call_unchecked` | not measured |
| `emit-call-declared-widths` | Backend/X64/Emit | callDeclared: the parameters' widths are not compared | Proof/Emit/Tests `undeclared_call_unchecked` | not measured |

### Milestone 3, the bridge's startup

The bridge's startup relation (`Bridge.InitInv.stackMapped`) and its
invariant (`Bridge.StackMapped`) ask the loaded flat memory to map the
stack `[stackLo, top)`, not the 16 bytes below it: in a loaded image those
are the start of the guard, which the loader leaves unmapped
(`X64.Loaded.guard`, with `Open.Boundary.guard`), so with the bound
`stackLo - 16` no loaded image would have a startup relation and
`bridge_init` would be false.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `bridge-init-guard16` | Bridge/Init | InitInv.stackMapped: from `stackLo - 16` | Bridge/InitTests `guard_unmapped_init` | not measured |
| `bridge-inv-guard16` | Bridge/Inv | StackMapped: from `stackLo - 16` | Bridge/InitTests `guard_unmapped_stackMapped` | not measured |

### Milestone 3, StartBlocksPiece: only a `const` object is read-only

`Lower.global` makes an object read-only only if its type is `const`
(`C.constObj`): the frontend's `GlobalVar.readOnly` on an object of a
type that is not `const` is ignored, as the C semantics' block of it is
writable (`C.objKind`), so the bridge's startup (`Bridge.StartBlock.writable`)
holds for every input AST.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lower-readonly-nonconst` | Compile/Lower | Lower.global: the frontend's flag makes any object read-only | IR/Lc/LowerTests `lower_readonly_nonconst` | |

### Milestone 3, StartBlocksPiece: used declarations are of the slice

`Typed.usedDeclsOk` (an intake rule) asks every function declaration a
unit uses (`C.usedSyms`) and does not define to have a function type of
a signature of the slice (`Typed.sliceSig`), so that `Lower.unit` keeps it in `decls`
and the startup block of a function the environment defines is a
declaration of the lowered units (`Bridge.StartBlock.size`, `func`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-used-decl-slice` | Frontend/Typed | usedDeclsOk: a used declaration may have any type | IR/Lc/LowerTests `typed_usedDecl_slice` | |

`Bounds` asks every global of a unit, declarations included and used or
not, to have a positive power-of-two alignment (`Bounds.alignPow2`,
`bounds.align`; C17 6.2.8p4, so no valid program is rejected; moved from
`Typed` in PR 21's fourth review, as the frontend's `WellTyped` does not
state it): the startup block of an object
the units only declare has an alignment every declaration's divides
(`C.InitBlock.objEnv`), the largest of them.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-align-pow2` | Frontend/Bounds | checkAlign: any alignment passes | IR/Lc/LowerTests `typed_align_pow2` | not measured |
## PR 21, round 1: `Typed`'s sizes are those of the kept objects

`Typed.check` asks a type of positive size only of the objects a unit
defines, or declares and uses (`C.usedSyms`, as `Lower.unit` keeps
them): an unused declaration gets no startup block and is not lowered, so
`double unused;` or `int unused[];` declared and never used does not stop
compilation (`tests/intake/accept/unused-double.c`,
`unused-incomplete.c`, compiled by `Compile.PipelineTests`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `typed1-size-all-globals` | Frontend/Typed | Typed.check: every global needs a positive size | IR/Lc/LowerTests `typed_unused_decl_unsized` | Compile/PipelineTests (the `unused-*.c` sources; not measured) |

## PR 21, round 1: the environment's objects are the live symbols'

`Open.objsOf` lists the declarations (external linkage, no definition)
of a symbol of the linked program (`C.Linked.syms`: some unit declares
it and uses it), every declaration of it, used in its own unit or not,
as `C.InitBlock.objEnv` asks of the environment's block; an object only
declared, used by no unit, is not listed, so a normal link does not
fail `declsFit` on it (as `extOf` intercepts used declarations only).
The declarations of such an object that have no size (an array of
unknown length) give their alignments (`Iface.objAligns`,
`Open.objAlignsOf`), which `declsFit` checks against the object's
address: `objEnv` aligns the block to every declaration's alignment.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `objsof-unused-decl` | Target/X64/Open | objsOf: an unused declaration is listed | Target/OpenTests `iface_old_decl` | not measured |
| `declsfit-objaligns` | Target/X64/Open | declsFit: `objAligns` is not checked against the address | Target/OpenTests `decls_incomplete_misaligned` | not measured |
| `ifaceof-objaligns` | Target/X64/Open | ifaceOf: `objAligns := []` | Target/OpenTests `iface_incomplete_align` | not measured |

## PR 21, round 1: the compiled unit's writable objects reach the link

`tests/link-image/rw-main.c` compiled by `compileUnit` lists `y` in
`Obj.writable`, and its `Obj.component` linked with a foreign `.rodata`
`y` fails with `readOnlyObject "y"`, with a foreign `.data` `y` links
(`Compile/LinkPipelineTests.lean`); `tests/link-image.sh` runs the same
source end to end (`lean-cc --emit-c-unit`, `--check-image --c-unit`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `emit-drop-writable` | Backend/X64/Emit | emit: `writable := []` | Compile/LinkPipelineTests `rw_main_writable_link` | tests/link-image.sh (not measured) |
| `obj-component-writable` | Backend/X64/Obj | Obj.component: `writable := []` | Compile/LinkPipelineTests `rw_main_writable_link` | tests/link-image.sh (not measured) |

## PR 21, round 1: our pieces' alignment on the delivery path

`ImageCheck.model` runs `LinkCheck.alignErrors` on `placements`: each of
our units' pieces (`UnitPiece.align`, carried from the compiled
section's `ObjSection.align` by `CUnit.unitOfObj`) with the base the
image places it at. `tests/link-image.sh` refuses `alignedData` (a piece
needing 64, printed without an alignment, after `odd.s`'s byte) with
`ImageError.misaligned`, and passes the compiled `aligned-data.c` there.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `imagecheck-no-align` | Target/ImageCheck | model: no `alignErrors` of `placements` | Target/ImageTests `model_piece_align` | tests/link-image.sh (not measured) |
| `cunit-drop-align` | Driver/CUnit | unitOfObj: the sections' alignment is dropped | tests/lean/DriverTests `unitOfObj_align` | not measured |

## Lane T: large frame offsets through `ldImm`

`ldRsp`, `stRsp` and `leaRsp` load an offset that does not fit 32 bits
with `ldImm`, whose second form (`mov R, ~v; not R`) prints `2 ^ 63`
(`Int64.minValue`, which the asm library cannot print). Frames of any
size, `2 ^ 64` and above included (offsets modulo `2 ^ 64`), so emit
code the checker accepts, and `NamesOk` bounds no frame and no immediate.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `frame-ldrsp-movimm` | Backend/X64/Frame | retired (PR #66): lean-verified-asm 076f3f98 prints `2^63`, so one `movImm` is valid | — | — |
| `frame-strsp-movimm` | Backend/X64/Frame | retired (PR #66): as above | — | — |

## Lane T: the source limits of totality (`Names`, `Bounds`, static functions)

`Main.TotalIntakeStatement` asks that every unit of the intake that is
within the first slice's symbol names (`Frontend.Names`) and bounds
(`Frontend.Bounds`) compiles. `Names` rejects a used symbol that is not
an ASCII identifier, `_GLOBAL_OFFSET_TABLE_` or `__vcc_…` (C17 7.1.3
reserves both; an `__asm__` label is outside C17), and two entities of
the unit with one symbol. `Bounds` rejects an object of the unit of
`2 ^ 62` bytes or more, by type or by initialiser. Unused declarations
are no symbols or objects of the unit and are not checked. The slice
rejects every static function without a body, whatever its `definition`
field says.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `s1-static-bodyless` | Frontend/Slice | checkStaticDecl: only a static function with `definition = .none` and no body is rejected | IntakeTests `static_bodyless_rejected` | not measured |
| `names1-reserved` | Frontend/Names | nameOk: `_GLOBAL_OFFSET_TABLE_` accepted | IntakeTests `names_got_rejected` | not measured |
| `names1-ident` | Frontend/Names | nameOk: any label accepted | IntakeTests `names_label_rejected` | not measured |
| `names1-prefix` | Frontend/Names | nameOk: `__vcc_…` accepted | IntakeTests `names_vcc_rejected` | not measured |
| `names1-distinct` | Frontend/Names | check: no distinctness rejection | IntakeTests `names_distinct_rejected` | not measured |
| `names1-init` | Frontend/Names | names: initialisers' address symbols not checked | IntakeTests `names_init_rejected` | not measured |
| `names1-kept` | Frontend/Names | keptFunctions: every function checked | IntakeTests `names_unused_decl_accepted` | not measured |
| `bounds1-size` | Frontend/Bounds | maxObjSize: `2 ^ 62 + 1` | IntakeTests `bounds_size_rejected` | not measured |
| `bounds1-init` | Frontend/Bounds | checkGlobal: initialiser length not bounded | IntakeTests `bounds_init_rejected` | not measured |
| `bounds1-kept` | Frontend/Bounds | checkGlobal: unused declarations bounded | IntakeTests `bounds_unused_decl_accepted` | not measured |
| `bounds1-used-decl` | Frontend/Bounds | check: a used declaration never called is not bounded | IntakeTests `bounds_used_decl_rejected` | not measured |
| `s1-nolink-bodyless` | Frontend/Slice | checkStaticDecl: only internal linkage, not no linkage (C17 6.2.2) | IntakeTests `nolink_bodyless_rejected` | not measured |

## PR 21, round 2: idling during an external call is unconditional

`C.Step.envIdle` (and `Lc`'s, `Cfg`'s) needs no permission of the
call's contract, and `envIdleBad` is gone: a finite step to `envWrong`
at a pending call let the source excuse every continuation of the trace,
a return the environment then makes included. A forbidden infinite idle
is the source's silent divergence, which permits only a silently
diverging target (`SemTestsR4.forbidden_idle_immediate_return`). The
earlier blocks `c-r2-idle-contract`, `lc-idle-free`, `cfg-idle-free`
(now: idling needs `diverge`) and `c-r4-idle-bad`, `lc-r4-idle-bad`,
`cfg-r4-idle-bad` (now: `envIdleBad` restored) are rewritten in place.

## PR 21, round 2: the statements' initial states match the loaded image

The statements choose the source's initial state among `Main.ImageStart`
(`C.openInit` with a startup memory matching the image, `Main.ImageMem`),
and the safe-program corollary asks safety of those only. The startup
memory `SemTestsR1.mE`, with a block of the environment's own static
storage, is a `C.InitMem` but no `ImageMem` (`tests/lean/ImageStartTests.lean`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `imagemem-envstatic` | VerifiedCCSpec/Correctness | ImageMem: `m.next = syms.length` dropped | tests/lean/ImageStartTests `env_static_not_image` | statement-deps (golden) |

## PR 21, round 2: the linked-image check of C units checks the fit of the foreign definitions

`lean-cc --check-image --c-unit` carries the C units' source interface
(`CUnit.ifaceOfC`, `Open.ifaceOf`) to `ImageCheck.checkFile`, which reports
`ifaceProblems` (`Open.objsFit`, `Open.declsFit`; `checkFile_nil` gives
both). Disabling the decision in `ifaceProblems` breaks `ifaceProblems_nil`
(a proof), so the blocks below mutate what it decides and what it is
given. `tests/link-image.sh` refuses the compiled `rw-main.c` against a
1-byte (`ysmall.s`) and a misaligned (`ymis.s`) foreign `y`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `objsfit-size-image` | Target/X64/Open | objsFit: any size fits | Target/ImageTests `iface_fit_checked` | Target/OpenTests (as `objsfit-size`), tests/link-image.sh (not measured) |
| `declsfit-align-image` | Target/X64/Open | declsFit: no alignment | Target/ImageTests `iface_fit_checked` | Target/OpenTests (as the declsFit block), tests/link-image.sh (not measured) |
| `cunit-iface-empty` | Driver/CUnit | ifaceOfC: no units | tests/lean/DriverTests `ifaceOfC_objs` | tests/link-image.sh (not measured) |

## PR 21, round 2: the statements' premises are satisfiable

`Compile/LinkPipelineTests.lean` `id_unit_premises`: `int f(int x) {
return x; }` compiled by `compileUnit`, placed and linked before a
foreign startup component, satisfies the computable parts of the
premises (`LinkedFrom`'s clauses, `wfErrors`, `Open.objsFit`,
`Open.declsFit`, the entry `f` at the address of its label), checked by
the interpreter (the kernel does not evaluate the asm library's checker,
so `compileUnit`). `tests/lean/ImageStartTests.lean`
`image_start_witness`: an initial state of the statements
(`Main.ImageStart`) against the loaded fixture `LinkTests.fixtureL`, with
a defined start (`StartupOK`), from which `main` is called in and
returns 0 (a nonempty call/return trace).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `imagelabel-external-none` | VerifiedCCSpec/Correctness | imageLabel: no label for external linkage | tests/lean/ImageStartTests `mU_image` | statement-deps (golden) |
| `entries-external-local` | Target/X64/Open | entriesOf: external functions at the unit-qualified label | Compile/LinkPipelineTests `id_unit_premises` | not measured |

## Milestone 3, lane F: C input through the verified pipeline in the driver

The driver compiles C with `compileUnit` (`Driver/CUnit.lean`): unit tags
from the file's stem, sanitized to the plain labels `Opts.TagOk` asks
and distinct within an invocation; the foreign functions' contracts for
the linked-image check from the units' prototyped declarations
(`Open.extOf`); `compileUnit`'s rejections reported with their reasons.
`Driver/Build.lean` states what the verified backend does not carry out
(`verifiedUnhonoured`) and which links of C it refuses (`linkRefusal`:
`-nostdlib -pie`, and a link with the C library under
`-fvcc-require-image-check`). `tests/run.sh` covers the same behaviours
end to end (not measured).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cunit-tag-chars` | Driver/CUnit | sanitizeTag keeps every character | tests/lean/DriverTests `tag_sanitized` | tests/run.sh (unit tags; not measured) |
| `cunit-tag-prefix` | Driver/CUnit | sanitizeTag adds no `u_` prefix | tests/lean/DriverTests `tag_sanitized` | tests/run.sh (not measured) |
| `cunit-unique-tag` | Driver/CUnit | uniqueTag keeps a used tag | tests/lean/DriverTests `unique_tag` | tests/run.sh (not measured) |
| `cunit-foreign-arity` | Driver/CUnit | foreignOf: every arity 0 | tests/lean/DriverTests `foreign_arities` | tests/run.sh (freestanding links; not measured) |
| `cunit-reject-reasons` | Driver/CUnit | errorMessage drops the reasons | tests/lean/DriverTests `rejection_reported` | tests/run.sh (bounds.params; not measured) |
| `build-frame-pointer` | Driver/Build | refuse `-fomit-frame-pointer` instead of `-fno-omit-frame-pointer` | tests/lean/DriverTests `verified_refusals` | tests/driver/flags.sh (not measured) |
| `build-require-check` | Driver/Build | `-fvcc-require-image-check` refuses nothing | tests/lean/DriverTests `link_refusals` | tests/run.sh (not measured) |
| `build-free-pie` | Driver/Build | `-nostdlib -pie` not refused | tests/lean/DriverTests `link_refusals` | tests/run.sh (not measured) |
| `build-freestanding` | Driver/Build | `-nostdlib` not recognised as a freestanding link | tests/lean/DriverTests `link_refusals` | tests/run.sh (not measured) |

## Integration K: one intake decision for `-fsyntax-only` and compilation

`Compile.sourceCheck` (the first slice, `Bounds`, `Names`, `Typed`,
`Scoped`) is called by `lower` and by the driver's `-fsyntax-only`
(`Driver.frontendSlice`), and accepts exactly the units of
`TotalIntakeStatement` (`Main.sourceCheck_ok_iff`, a proof). Both report
a rejection with `intakeMessage`; tests/run.sh runs `-fsyntax-only` and
`-S` on `tests/intake/reject/names1.c`. The driver's check after a link
carries the C units' interface (`CUnit.ifaceOfTagged`), as
`--check-image --c-unit` does; tests/link-image.sh links `rw-main.c`
against an undersized and a misaligned foreign `y` (not measured).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cunit-error-differs` | Driver/CUnit | errorMessage: not `intakeMessage path` | tests/lean/DriverTests `intake_agrees` | tests/run.sh (not measured) |

## PR 21, round 3

The top-level caller's contract (`C.EnvSpec.topLevel`, checked by
`ContractOK` with nothing pending); foreign static storage exposed through
a call, announced by the response's operations (`Step.extRet` decodes the
result after them; `Target/ForeignStaticTests.lean`); the linked-image
check's refusal of pieces at address 0 (`ImageCheck.zeroPieceProblems`)
and of declared arities that disagree with the units' prototypes
(`ImageCheck.arityProblems`); the C units' tags from their paths
(`CUnit.tagOf`); unused static prototypes (`Slice.checkStaticDecl`); the
foreign objects' loaded bytes (`Main.ImageMem`). The checker's decisions
`zeroPieceProblems` and `arityProblems` have soundness proofs
(`zeroPieceProblems_nil`, `arityProblems_nil`, carried by
`checkFile_nil`), so a mutation that weakens them breaks a proof; the
blocks below mutate them in the other direction (refusing good images)
and what they are given. `tests/link-image.sh` refuses `get-main.c`
linked with `ld -Ttext=0`, and checked with `--foreign=get:1`, and
passes `a/io.c` with `b/io.c`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `toplevel-contract` | C/Step | ContractOK: no top-level caller's contract | C/SemTestsR5 `toplevel_zero_envBad` | not measured |
| `extret-decode-before-ops` | C/Step | Step.extRet: the result decoded before the operations | Target/ForeignStaticTests `announce_step` | not measured |
| `img-zero-piece` | Target/ImageCheck | zeroPieceProblems: low pieces refused too | Target/ImageTests `zero_piece_checked` | tests/link-image.sh (not measured) |
| `img-arity-zero` | Target/ImageCheck | arityProblems: arity 0 refused | Target/ImageTests `arity_checked` | tests/link-image.sh (not measured) |
| `img-arity-ignored` | Target/ImageCheck | ifaceProblems: arities not compared | Target/ImageTests `arity_checked` | tests/link-image.sh (not measured) |
| `cunit-tag-stem` | Driver/CUnit | tagOf: the stem only | tests/lean/DriverTests `tagOf_distinct` | tests/link-image.sh (not measured) |
| `s1-static-unused` | Frontend/Slice | checkStaticDecl: unused static prototypes rejected | tests/lean/IntakeTests `static_unused_accepted` | tests/intake `accept/static-unused.c` (not measured) |
| `imagemem-foreign-bytes` | VerifiedCCSpec/Correctness | ImageMem: foreign objects need not hold the loaded bytes | tests/lean/ImageStartTests `foreign_bytes_checked` | statement-deps (golden) |

## Lane D: dynamically linked executables

The reader's dynamic checks (`Elf.File.dynamicErrors`, `dynRelocErrors`,
`pltSlot`, `pltSymbols`, `dynMeta`, `versionedDynName`), the loader's
writes in the image (`ImageCheck.dynamicProblems`) and the open
semantics' return addresses outside the image (`Open.EnvCode` in
`Open.ForeignRet`; docs/design/LINKING.md, *Dynamically linked
executables*). `open-ra-ext`'s, `elf-locals`' and `elf-dup-seen`'s hunks follow the
changed code (`ForeignRet`'s new first conjunct; `rawSymbols` leaves out
versioned dynamic names and records the dynamic and PLT names too). Run
of 2026-12-13 (`-j 4`, the whole list): 550/550 killed (the two updated
`elf-` hunks rerun after the first pass reported them `NOPATCH`). `tests/link-image.sh` also rejects the corresponding
corrupted gcc-linked images (not measured as mutation kills).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `open-ra-envcode` | Target/X64/Open | ForeignRet: return addresses only in the image's foreign code | OpenTests `fixture_libc_ret` | not measured |
| `open-envcode-code` | Target/X64/Open | EnvCode: may lie in the code range | OpenTests `fixture_libc_ret` | not measured |
| `elf-dyn-bindnow` | Elf | dynamicErrors: lazy binding accepted | ElfTests `dyn_lazy` | tests/link-image.sh (not measured) |
| `elf-dyn-interp` | Elf | dynamicErrors: any interpreter | ElfTests `dyn_interp` | tests/link-image.sh (not measured) |
| `elf-dyn-symtab` | Elf | dynamicErrors: DT_SYMTAB unchecked | ElfTests `dyn_tables` | not measured |
| `elf-dyn-jmprel` | Elf | dynamicErrors: DT_RELA/DT_JMPREL need name no section | ElfTests `dyn_tables` | not measured |
| `elf-dyn-tags` | Elf | dynamicErrors: unknown tags accepted | ElfTests `dyn_tables` | not measured |
| `elf-dynreloc-type` | Elf | dynRelocErrors: R_X86_64_RELATIVE accepted | ElfTests `dyn_relocs` | not measured |
| `elf-dynreloc-field` | Elf | dynRelocErrors: a field in a section that is not writable | ElfTests `dyn_relocs` | not measured |
| `elf-plt-disp` | Elf | pltSlot: displacement from the jmp's start | ElfTests `plt_symbols` | tests/link-image.sh (not measured) |
| `elf-plt-gotcheck` | Elf | pltSymbols: GOT slot not checked against the lazy stub | ElfTests `plt_got` | tests/link-image.sh (not measured) |
| `elf-dyn-meta` | Elf | dynMeta: `.dynsym` part of the program | ElfTests `dyn_meta` | not measured |
| `elf-dyn-versioned` | Elf | versionedDynName: at any address | ElfTests `dyn_meta` | not measured |
| `img-dyn-reloc` | ImageCheck | dynamicProblems: a relocation field in our pieces | ElfTests `dyn_problems` | tests/link-image.sh (not measured) |
| `img-dyn-export` | ImageCheck | dynamicProblems: a dynamic symbol in our pieces | ElfTests `dyn_problems` | tests/link-image.sh (not measured) |
| `img-dyn-relro` | ImageCheck | dynamicProblems: RELRO over our pieces | ElfTests `dyn_problems` | tests/link-image.sh (not measured) |

## PR 21, round 6

A foreign object no unit declares is private to the environment
(`Open.image`'s visible ranges are our pieces and the objects the
interface declares; `Open.footprint` still reserves every object symbol;
`Target/ForeignPrivateTests.lean`); the synthetic `exit` frame records the
entry stack pointer of the call (`Open.exitCtl`); the full open loader
assumption with a resolved import and a call out
(`Compile/OpenLoadedTests.lean`, `tc_loaded`, `tc_call_out`); no dynamic
relocation into the loader's metadata (`Elf.File.loaderMeta`); every
page of `PT_GNU_RELRO` mapped (`ImageCheck.relroCovered`); the driver's
freestanding `main` from a unit compiled here (`CLinkCheck.mainProblem`),
every staged write compared with the output (`checkAuxNotFinal`), and
the linker outputs named after the staging name refused
(`stagedLinkProblem`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r6-visible-all-objects` | Target/X64/Open | image: every object symbol visible | Target/ForeignPrivateTests `count_private` | not measured |
| `r6-visible-no-decls` | Target/X64/Open | image: the declared foreign objects not visible | Target/ForeignPrivateTests `count_declared_visible` | Proof/Emit/Gaps (not measured) |
| `r6-footprint-decls-only` | Target/X64/Open | footprint: only the visible objects reserved | Target/ForeignPrivateTests `count_footprint` | statement-deps (golden) |
| `r6-exit-frame-rsp` | Target/X64/Open | exitCtl: the post-`main` rsp recorded | Target/OpenTests `exit_bound` | not measured |
| `r6-boundary-unsat-import` | Target/X64/Open | Boundary: unsatisfiable with an import | Compile/OpenLoadedTests `tc_loaded` | not measured |
| `r6-extcall-no-slot` | Target/X64/Open | Step.extCall: 16 bytes above rsp needed | Compile/OpenLoadedTests `tc_call_out` | not measured |
| `r6-dyn-meta-reloc` | Target/Elf | dynRelocErrors: a field may meet the loader's metadata | Target/ElfTests `dyn_reloc_meta` | not measured |
| `r6-dyn-meta-tags` | Target/Elf | loaderMeta: the DT_STRTAB range left out | Target/ElfTests `dyn_reloc_meta` | not measured |
| `r6-relro-unmapped` | Target/ImageCheck | dynamicProblems: RELRO pages need not be mapped | Target/ElfTests `dyn_relro_unmapped` | not measured |
| `r6-relro-gap` | Target/ImageCheck | relroCovered: gaps skipped | Target/ElfTests `dyn_relro_unmapped` | not measured |
| `r6-drv-main-foreign` | Driver/CLinkCheck | mainProblem: units defining no `main` pass | tests/lean/DriverTests `freestanding_main` | tests/run.sh (not measured) |
| `r6-drv-main-static` | Driver/CLinkCheck | mainProblem: a static `main` counts | tests/lean/DriverTests `freestanding_main` | not measured |
| `r6-drv-timereport` | Driver/Build | unplannedWrites: the time report not compared with the output | tests/lean/DriverTests `staged_writes_named` | not measured |
| `r6-drv-map-dir` | Driver/Build | stagedLinkProblem: `-Map=DIR` accepted | tests/lean/DriverTests `staged_link_derived` | tests/run.sh (not measured) |
| `r6-drv-depfile` | Driver/Build | stagedLinkProblem: `--dependency-file` accepted | tests/lean/DriverTests `staged_link_derived` | tests/run.sh (not measured) |

## PR 21, round 7

The hash and version tags must name the allocated tables of their types
inside loaded memory, whose walks stay in their tables and in the dynamic
symbol table, and their ranges are loader metadata
(`Elf.lookupTableErrors`, `Elf.File.loaderMeta`); the program-header
table is mapped by the first loadable segment, and a `PT_PHDR` gives its
address (`Elf.dynamicErrors`); an empty loadable segment covers no RELRO
page (`ImageCheck.relroCovered`); the driver's alias check resolves
dangling symlinks and refuses symlink loops (`Build.canonicalPath`); the
freestanding startup calls the compiled `main` (`CheckImage.startCallProblemOf`);
and one compiled unit with a resolved import meets `Main.LinkedFrom` and
`Open.LinkLoaded` and takes a call/return trace with a call out
(`tests/lean/CompiledLoadedTests.lean`). A mutation of `Open.Step.extRet`'s
stack pointer (16 above the saved one) is rejected first by
`Proof/Emit/SimEnv`, so it is not listed; the trace's other steps are
fixed by the same proofs.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r7-dyn-tag-section` | Target/Elf | dynamicErrors: a lookup tag may name another address than its table | Target/ElfTests `dyn_lookup_tags` | tests/link-image.sh (not measured) |
| `r7-dyn-meta-lookup` | Target/Elf | loaderMeta: the hash and version tables left out | Target/ElfTests `dyn_lookup_meta` | not measured |
| `r7-dyn-hash-entry` | Target/Elf | lookupTableErrors: a DT_HASH entry may name no dynamic symbol | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-gnu-chain-end` | Target/Elf | lookupTableErrors: the GNU hash chain need not end in the table | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-versym-ndx` | Target/Elf | lookupTableErrors: a DT_VERSYM index may name no version | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-verneed-len` | Target/Elf | lookupTableErrors: the verneed chain may run past DT_VERNEEDNUM | Target/ElfTests `dyn_lookup_walk` | not measured |
| `r7-dyn-phdr-mapped` | Target/Elf | dynamicErrors: the program headers need not be mapped | Target/ElfTests `dyn_phdr_mapped` | not measured |
| `r7-dyn-pt-phdr` | Target/Elf | dynamicErrors: a PT_PHDR may give another address than AT_PHDR | Target/ElfTests `dyn_phdr_mapped` | tests/link-image.sh (not measured) |
| `r7-relro-empty` | Target/ImageCheck | relroCovered: an empty segment covers its page | Target/ElfTests `dyn_relro_empty` | not measured |
| `r7-drv-dangling` | Driver/Build | canonicalPath: a dangling symlink stands for its own name | tests/lean/DriverTests `aliases_dangling` | tests/run.sh (not measured) |
| `r7-drv-symlink-loop` | Driver/Build | canonicalPath: a symlink loop resolves to a link of it | tests/lean/DriverTests `aliases_dangling` | not measured |
| `r7-drv-start-dest` | Driver/CheckImage | startCallProblemOf: the startup may call another address than `main` | tests/lean/DriverTests `start_calls_main` | tests/run.sh (not measured) |
| `r7-drv-start-ret` | Driver/CheckImage | startCallProblemOf: the return label need not follow the startup call | tests/lean/DriverTests `start_calls_main` | not measured |
| `r7-cc-foreign-in-code` | Target/X64/Open | Boundary.foreignInCode: the foreign code ends before the code's end | tests/lean/CompiledLoadedTests `cc_loaded'` | Compile/OpenLoadedTests (not measured) |
| `r7-cc-iface-ext` | Target/X64/Open | ifaceOf: no import listed | tests/lean/CompiledLoadedTests `cc_compiled` | not measured |
| `r7-cc-linked-foreign` | VerifiedCCSpec/Correctness | LinkedFrom: the foreign components must be marked ours | tests/lean/CompiledLoadedTests `cc_linkedFrom` | not measured |
| `r96-drv-compile-result` | Driver/CUnit | compileProgram: the driver returns another object than compileUnit's | Driver/CUnit `compileProgram_eq` (PR #96's first review) | scripts/check-axioms.sh's self-tests (not measured) |
| `r96-drv-emit-text` | Driver/CUnit | emitText: the text assembled is not the object's printing | Driver/CUnit `emitText_eq` (PR #96's second review) | not measured |

## PR 21, round 8

The image check's model links our units before the foreign component,
the order of `Main.LinkedFrom` (`ImageCheck.model`, `model_link`,
`checkFile_nil`); the driver's alias check keeps a symlink target's
trailing whitespace (`Build.canonicalPath`); the reader checks that
`DT_NEEDED`, `DT_RPATH` and `DT_RUNPATH` name strings of the dynamic
string table, bounds `DT_VERNEEDNUM`/`DT_VERDEFNUM` by their tables
before walking them, asks a writable `.dynamic` with `DT_DEBUG`, and a
power-of-two GNU hash Bloom word count (`Elf.dynamicErrors`,
`Elf.lookupTableErrors`); an empty rounded RELRO range meets nothing, and
`--loader-only` checks RELRO's page coverage (`ImageCheck.dynamicProblems`,
`relroMapProblems`, `loaderFileProblems`). The existing mutations
`imagecheck-no-align`, `r6-relro-unmapped` and `img-loader-start` were
updated for the moved text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r8-model-order` | Target/ImageCheck | model: the foreign component linked before our units (`fc :: ours`) | Target/ImageTests `model_linkedFrom_order` | Target/ImageTests `model_link_order` (not measured) |
| `r8-drv-readlink-trim` | Driver/Build | canonicalPath: readlink's output trimmed of all whitespace | tests/lean/DriverTests `aliases_trailing_space` | tests/run.sh (not measured) |
| `r8-elf-name-offsets` | Target/Elf | dynamicErrors: DT_NEEDED/DT_RPATH/DT_RUNPATH offsets unchecked | Target/ElfTests `dyn_name_offsets` | tests/link-image.sh (not measured) |
| `r8-elf-vernum-bound` | Target/Elf | lookupTableErrors: version counts not bounded by the table | Target/ElfTests `dyn_version_count` | not measured |
| `r8-elf-debug-write` | Target/Elf | dynamicErrors: DT_DEBUG with a read-only `.dynamic` | Target/ElfTests `dyn_debug_writable` | not measured |
| `r8-elf-bloom-pow2` | Target/Elf | lookupTableErrors: any positive Bloom word count | Target/ElfTests `dyn_gnu_bloom` | not measured |
| `r8-relro-empty-range` | Target/ImageCheck | dynamicProblems: an empty rounded RELRO range checked for collisions | Target/ElfTests `dyn_relro_empty_range` | not measured |
| `r8-loader-relro` | Target/ImageCheck | loaderFileProblems: RELRO page coverage not checked | Target/ElfTests `loader_relro_unmapped` | tests/link-image.sh (not measured) |

## PR 21, round 9

The reader accepts only `DT_RELA`/`DT_JMPREL` layouts glibc's range
merging applies whole (`Elf.File.relaLayoutOk`: an empty `DT_RELA` at
the end of `DT_JMPREL` is refused), requires `DT_PLTREL`, `DT_JMPREL` and
`DT_PLTRELSZ` together, the interpreter's name mapped and readable at
`PT_INTERP`'s `p_vaddr`, and every `DT_HASH` chain a bucket reaches to
end at index 0 (`Elf.dynamicErrors`, `Elf.lookupTableErrors`);
`--loader-only` refuses `PT_GNU_RELRO` over an executable segment with
the test the full check applies (`ImageCheck.relroMeetsExec`,
`relroExecProblems`, `loaderFileProblems`); the driver refuses a final
link of objects alone under `-fvcc-require-image-check`
(`Build.linkRefusal`, `objectOnlyLink`) and stages links under a short
name independent of the output's (`Build.stagingPath`; round 11: `stagedName`).
The existing mutations `r5-relro-seg-code` and `r8-loader-relro` were
updated for the moved text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r9-elf-rela-layout` | Target/Elf | dynamicErrors: any DT_RELA/DT_JMPREL layout | Target/ElfTests `dyn_rela_layout` | tests/link-image.sh (not measured) |
| `r9-elf-rela-empty-end` | Target/Elf | relaLayoutOk: an empty range at the end of the other accepted | Target/ElfTests `dyn_rela_layout` | tests/link-image.sh (not measured) |
| `r9-elf-pltrel-alone` | Target/Elf | dynamicErrors: DT_PLTREL without DT_JMPREL and DT_PLTRELSZ | Target/ElfTests `dyn_pltrel_tags` | tests/link-image.sh (not measured) |
| `r9-elf-interp-vaddr` | Target/Elf | dynamicErrors: PT_INTERP's p_vaddr unchecked | Target/ElfTests `dyn_interp_mapped` | tests/link-image.sh (not measured) |
| `r9-elf-interp-read` | Target/Elf | dynamicErrors: the name at p_vaddr in an unreadable segment | Target/ElfTests `dyn_interp_mapped` | not measured |
| `r9-elf-hash-cycle` | Target/Elf | lookupTableErrors: a DT_HASH chain may cycle | Target/ElfTests `dyn_hash_chains` | tests/link-image.sh (not measured) |
| `r9-loader-relro-exec` | Target/ImageCheck | loaderFileProblems: RELRO over an executable segment not checked | Target/ElfTests `loader_relro_exec` | tests/link-image.sh (not measured) |
| `r9-drv-object-only` | Driver/Build | linkRefusal: an object-only final link accepted under -fvcc-require-image-check | tests/lean/DriverTests `object_only_links` | tests/run.sh (not measured) |
| `r9-drv-staging-name` | Driver/Build | stagingPath: the staging name includes the output's | tests/lean/DriverTests `staging_name_short` | tests/run.sh (not measured) |

## PR 21, round 10

Under `-fvcc-require-image-check` the driver refuses every final link of
an executable for which the build plan compiles no C in the invocation
(`Build.uncheckedFinalLink`, `Plan.linksExecutable`,
`Plan.compiledUnits`; it was `objectOnlyLink`, which recognised only
`.o` and `.a` inputs, so an `-l` archive or `lean-cc -S` assembly
passed unchecked). The reader asks that no loadable segment but the
first map `e_phoff` from the file (`Elf.File.phdrLoads`, `phdrAddr`:
Linux passes the last such mapping as `AT_PHDR`), and a `DT_VERSYM`
whenever `DT_VERNEED` or `DT_VERDEF` is present (`Elf.File.lookupTableErrors`;
the converse was already checked), and refuses `DT_JMPREL` as the tail
of `DT_RELA` (`Elf.File.relaLayoutOk`; GNU ld never emits it). The
`DT_HASH` chain walk is a structural recursion with no list of `nc`
steps per bucket (`Elf.File.hashWalk`, `hashBuckets`,
`hashUnendedBucket`); the existing mutation `r9-elf-hash-cycle` was
updated for the moved text. An empty executable segment meets no
`PT_GNU_RELRO` range (`ImageCheck.relroMeetsExec`); the existing
mutation `r5-relro-seg-code` was updated for the changed text. The existing mutation
`r9-drv-object-only` was updated for the renamed predicate.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r10-drv-plan-unchecked` | Driver/Build | uncheckedFinalLink: decided by input kinds (objects, archives) again | tests/lean/DriverTests `object_only_links` | tests/run.sh (not measured) |
| `r10-elf-phdr-unique` | Target/Elf | dynamicErrors: a second loadable segment may map e_phoff | Target/ElfTests `dyn_phdr_unique` | not measured |
| `r10-elf-phdr-addr` | Target/Elf | phdrAddr: the first loadable segment's mapping, whatever else maps e_phoff | Target/ElfTests `dyn_phdr_unique` | not measured |
| `r10-elf-versym-needed` | Target/Elf | lookupTableErrors: DT_VERNEED/DT_VERDEF without DT_VERSYM accepted | Target/ElfTests `dyn_versym_needed` | not measured |
| `r10-elf-verdef-versym` | Target/Elf | lookupTableErrors: DT_VERDEF alone does not ask for DT_VERSYM | Target/ElfTests `dyn_versym_needed` | not measured |
| `r10-elf-rela-tail` | Target/Elf | relaLayoutOk: DT_JMPREL as DT_RELA's tail accepted | Target/ElfTests `dyn_rela_tail` | not measured |
| `r10-elf-hash-known-end` | Target/Elf | hashBuckets: a walk stopping at a known end taken for a cycle | Target/ElfTests `dyn_hash_many` | not measured |
| `r10-elf-hash-last-bucket` | Target/Elf | hashUnendedBucket: the last bucket not walked | Target/ElfTests `dyn_hash_many` | not measured |
| `r10-elf-hash-walk-bound` | Target/Elf | hashBuckets: a chain walked for fewer steps than its length | Target/ElfTests `dyn_hash_many` | not measured |
| `r10-relro-empty-exec` | Target/ImageCheck | relroMeetsExec: an empty executable segment meets RELRO | Target/ElfTests `loader_relro_empty_exec` | not measured |

## Repin to Kraken `46dc5a28c` (the new `AvxOperation` constructors)

Kraken's scalar SSE (`addss` … `cvttsd2si`), SSE bitwise (`andps` …
`pxor`) and FMA3 (`vfmadd132ss` … `vfnmsub231sd`) operations are listed
explicitly in `AvxOperation.addrs` (the guard rule's memory operands) and
`AvxOperation.symMods` (the link's relocation-modifier check), with their
memory operands.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-repin-sse-scalar` | Target/X64/Machine | AvxOperation.addrs: a scalar SSE operation's memory source is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `x64-repin-sse-bitwise` | Target/X64/Machine | AvxOperation.addrs: an SSE bitwise operation's memory source is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `x64-repin-cvtsi2s` | Target/X64/Machine | AvxOperation.addrs: cvtsi2ss/cvtsi2sd's integer memory source is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `x64-repin-fma` | Target/X64/Machine | AvxOperation.addrs: an FMA3 operation's memory src3 is not a memory operand | Spike/TargetTests `sse_operand_stackInstr` | not measured |
| `link-repin-sse-scalar` | Target/X64/Link | AvxOperation.symMods: a scalar SSE operation's memory source is not checked | Target/LinkTests `sse_got_rejected` | not measured |
| `link-repin-sse-bitwise` | Target/X64/Link | AvxOperation.symMods: an SSE bitwise operation's memory source is not checked | Target/LinkTests `sse_got_rejected` | not measured |
| `link-repin-cvtsi2s` | Target/X64/Link | AvxOperation.symMods: cvtsi2ss/cvtsi2sd's integer memory source is not checked | Target/LinkTests `sse_got_rejected` | not measured |
| `link-repin-fma` | Target/X64/Link | AvxOperation.symMods: an FMA3 operation's memory src3 is not checked | Target/LinkTests `sse_got_rejected` | not measured |

## Milestone 4, lane A: the integer-types slice of the intake

The intake admits every integer type but `_Bool`, `__int128` and
`unsigned __int128` (docs/design/SLICES.md). The mutations widen or
weaken each new intake rule; the named tests are the kernel-checked
`decide` theorems of `tests/lean/IntsTests.lean`. The existing mutation
`typed1-compound-conv` was updated for the changed text of the compound
assignment clause.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4a-bool-in` | Frontend/Slice | intKindOk: `_Bool` out of the slice (since lane A2, which made `_Bool` an intake type) | tests/lean/IntsTests `bool_in_int128_outside` | not measured |
| `m4a-int128-in` | Frontend/Slice | intKindOk: `__int128` in the slice | tests/lean/IntsTests `bool_in_int128_outside` | not measured |
| `m4a-ptrconv-ints` | Frontend/Slice | checkConv: pointerToPointer between integer types | tests/lean/IntsTests `int_conversions` | not measured |
| `m4a-data-16` | Frontend/Slice | DataItem.inSlice: 16-byte integer items | tests/lean/IntsTests `data_items` | not measured |
| `m4a-const-range` | Frontend/Typed | a constant need not be in its type's range | tests/lean/IntsTests `const_in_range` | the Lower proofs (not measured) |
| `m4a-arith-kind` | Frontend/Typed | arithOk: any arithmetic kind | tests/lean/IntsTests `arith_kind` | the Lower proofs (not measured) |
| `m4a-right-operand` | Frontend/Typed | rightOk: a non-shift right operand of another integer type | tests/lean/IntsTests `right_operand` | the Lower proofs (not measured) |
| `m4a-cmp-int` | Frontend/Typed | a comparison of any integer type | tests/lean/IntsTests `cmp_is_int` | the Lower proofs (not measured) |
| `m4a-ptradd-size` | Frontend/Typed | pointer arithmetic at element size 0 | tests/lean/IntsTests `ptr_add_index` | the Lower proofs (not measured) |

## Milestone 4, `switch` and `goto`

The C semantics' jumps (`VerifiedCCSpec/C/Step.lean`; docs/C-SEMANTICS.md,
*`switch`, labels and `goto`*), killed by the definitions-only tests of
`VerifiedCC/C/SemTestsJump.lean`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-break-switch` | C/Step | Cont.breakOut: break passes over the end of a switch | C/SemTestsJump `break_leaves_switch` | not measured |
| `m4-continue-switch` | C/Step | Cont.continueAt: continue stops at the end of a switch | C/SemTestsJump `continue_skips_switch` | `continue_no_loop` |
| `m4-nested-case` | C/Step | seek: a nested switch's case labels count for the enclosing one | C/SemTestsJump `nested_case_hidden` | not measured |
| `m4-default-first` | C/Step | selectCase: default wins over a matching case | C/SemTestsJump `case_before_default` | not measured |
| `m4-range-hi` | C/Step | JumpTo.hits: a case range has no upper end | C/SemTestsJump `case_range` | not measured |
| `m4-kept-dead` | C/Step | keptOf: a dead instance of a block's object keeps the block | C/SemTestsJump `goto_dead_instance_not_kept` | not measured |
| `m4-seq-rest` | C/Step | seekList: the rest of the compound statement after the target is lost | C/SemTestsJump `duff_case_in_loop` | not measured |
| `m4-loop-frame` | C/Step | seek: a jump into a do loop's body does not run the loop on | C/SemTestsJump `duff_case_in_loop` | not measured |
| `m4-switch-indet` | C/Step | Step.switchUB: a switch on an indeterminate value is not undefined | C/SemTestsJump `switch_indet_ub` | not measured |
| `m4-goto-nofree` | C/Step | Step.gotoLeave: leaving a block by goto keeps its objects | C/SemTestsJump `goto_out_frees` | not measured |
| `m4-goto-keep-all` | C/Step | Step.gotoS: every block of the path is entered anew | C/SemTestsJump `goto_back_keeps` | not measured |

The linearisation of the jumps (`VerifiedCC/Compile/Linearise.lean`: the
compare chain of a `switch`, the frees and allocations of a `goto`) and
`Lc.Func.check`'s `goto` paths (`VerifiedCC/IR/Lc.lean`), killed by the
exact-output tests of `VerifiedCC/Compile/LineariseTests.lean`; each also
breaks `Linearise.correct`.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-lin-case-lo` | Compile/Linearise | caseTest: a case range excludes its low end | Compile/LineariseTests `lin_switch` | `Linearise.correct` |
| `m4-lin-nodefault` | Compile/Linearise | switchFallback: no match skips the default label | Compile/LineariseTests `lin_switch` | `Linearise.correct` |
| `m4-lin-chain-swap` | Compile/Linearise | chain: a test that holds goes on, one that fails goes to its case | Compile/LineariseTests `lin_switch` | `Linearise.correct` |
| `m4-lin-goto-noalloc` | Compile/Linearise | a goto enters scopes without allocating them | Compile/LineariseTests `lin_goto_enter` | `Linearise.correct` |
| `m4-lin-goto-realloc` | Compile/Linearise | a goto allocates anew the scopes it stays in | Compile/LineariseTests `lin_goto_enter` | `Linearise.correct` |
| `m4-lin-goto-nofree` | Compile/Linearise | a goto leaves scopes without freeing them | Compile/LineariseTests `lin_goto_leave` | `Linearise.correct` |
| `m4-lc-goto-path` | IR/Lc | Stmt.gotosOk: a goto's path is not checked | Compile/LineariseTests `lc_goto_checked` | `Linearise.correct` |
| `m4-lin-case-32` | Compile/Linearise | caseTest: a case range's upper end truncated to 32 bits | Compile/LineariseTests `lin_switch_u64` | not measured |
| `m4-lc-casefits-signed` | IR/Lc | caseFits: an unsigned controlling type's values read as signed | Compile/LineariseTests `case_fits_types` | not measured |

## PR 49, Codex round 1 (`switch`, `goto`)

A `switch` on a missing value, the blocks `switchV` enters, the
frontend's conversion of `case` values and its duplicate check (mutated
in the scratch copy's CFrontend package, which the check does not
change), and the jump kinds and exit depth of Lc.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-switch-void` | C/Step | Step.switchUB: a switch on the missing value of a call is not undefined | C/SemTestsJump `switch_void_ub` | not measured |
| `m4-switchv-path` | C/Step | Step.switchV: the jump enters none of the blocks on its path | C/SemTestsJump `switch_enters_scope` | not measured |
| `m4-fe-case-noconv` | CFrontend Elab/Body | addCase: case values not converted to the promoted controlling type | C/SemTestsJumpFrontend `frontend_case_converted` | not measured |
| `m4-fe-case-nodup` | CFrontend Elab/Body | addCase: duplicate case values accepted | C/SemTestsJumpFrontend `frontend_case_duplicate` | not measured |
| `m4-lc-goto-case` | IR/Lc | JumpTo.hits: a goto reaches a case label with its number | Compile/LineariseTests `lc_jump_kinds` | not measured |
| `m4-lin-block-exit` | Compile/Linearise | go: a block nested in a switch body is no exit target | Compile/LineariseTests `lin_switch_exit_depth` | not measured |

## Milestone 5, lane D: `-pthread` with C input

`-pthread` with C input is GCC's `-D_REENTRANT` at preprocessing, put
before the command line's `-D` and `-U` as GCC's specs put it
(`Driver.pthreadIn`, `Driver.pthreadFirst` in `Driver/Frontend.lean`;
docs/DRIVER.md, *C input and predefined macros*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m5d-pthread-last` | Driver/Frontend | pthreadFirst: `_REENTRANT` after the user's `-D`/`-U` | tests/lean/DriverTests `pthread_reentrant` | tests/run.sh (`-pthread -U_REENTRANT`) |
| `m5d-pthread-drop` | Driver/Frontend | pthreadIn: `-pthread` never seen | tests/lean/DriverTests `pthread_reentrant` | tests/run.sh (`-pthread`) |
| `m5d-pthread-operand` | Driver/Frontend | pthreadIn: an `-include` operand taken for `-pthread` | tests/lean/DriverTests `pthread_reentrant` | not measured |

## Issue 55 (`switch` from its statement, placed jumps)

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-switchS-discard` | C/Step | Step.switchS: the controlling expression's value is discarded | C/SemTestsJump `switch_entry_skip` | not measured |
| `m4-switch-enterub-always` | C/Step | Step.switchEnterUB: a jump whose blocks can be placed may be undefined too | C/SemTestsJump `switch_placed_defined` | not measured |

## Milestone 4, lane B2a (`do`, `for`, `break`, `continue` in the intake)

The typing of the loops' conditions, steps and bodies, their scoping (by
`Typed.stmtScoped` and by `Scoped`), `Slice`'s checks of their parts,
and `Typed.jumps`, which keeps every `break` and `continue` inside a
loop (C17 6.8.6.2p1, 6.8.6.3p1).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-jumps-anywhere` | Frontend/Typed | Typed.jumps: break may be outside every loop and switch | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-jumps-loop-context` | Frontend/Typed | Typed.jumps: a loop's body has the context of the loop, not inside it | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-func-jumps` | Frontend/Typed | Typed.func: a function body's break and continue need not be inside a loop | IR/Lc/LowerTests `typed_func_jumps` | not measured |
| `m4-dowhile-scalar` | Frontend/Typed | Typed.stmt: the condition of a do statement need not be scalar | IR/Lc/LowerTests `typed_loop_conds` | not measured |
| `m4-dowhile-body` | Frontend/Typed | Typed.stmt: the body of a do statement is not typed | IR/Lc/LowerTests `typed_loop_parts` | not measured |
| `m4-for-scalar` | Frontend/Typed | Typed.stmt: the condition of a for statement need not be scalar | IR/Lc/LowerTests `typed_loop_conds` | not measured |
| `m4-for-step` | Frontend/Typed | Typed.stmt: the step of a for statement is not typed | IR/Lc/LowerTests `typed_loop_parts` | not measured |
| `m4-for-scoped` | Frontend/Typed | Typed.stmtScoped: the condition of a for statement is not scoped | IR/Lc/LowerTests `typed_loop_scoped` | not measured |
| `m4-dowhile-scoped` | Frontend/Typed | Typed.stmtScoped: the condition of a do statement is not scoped | IR/Lc/LowerTests `typed_loop_scoped` | not measured |
| `m4-slice1-dowhile-cond` | Frontend/Slice | Slice.checkStmt: the condition of a do statement is not checked | tests/lean/IntakeTests `doWhile_parts_checked` | not measured |
| `m4-slice1-for-step` | Frontend/Slice | Slice.checkStmt: the step of a for statement is not checked | tests/lean/IntakeTests `for_parts_checked` | not measured |
| `m4-slice1-for-body` | Frontend/Slice | Slice.checkStmt: the body of a for statement is not checked | tests/lean/IntakeTests `for_parts_checked` | not measured |
| `m4-scoped1-for-cond` | Frontend/Scoped | Scoped (scS): the condition of a for statement is not scoped | Proof/Progress/ScopeTests `scS_loops` | not measured |
| `m4-scoped1-dowhile-cond` | Frontend/Scoped | Scoped (scS): the condition of a do statement is not scoped | Proof/Progress/ScopeTests `scS_loops` | not measured |

Review round 1 of B2a. A `for` clause 1 declares only objects (C17
6.8.5p3), checked by the driver on the syntax tree because elaboration
erases a function declarator there. Also: `continue` in a `do` loop and
in a `for` loop that has a step but no condition, and each loop body
scoped on its own.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-for-decl-fun` | Driver/Frontend | forDeclFunctions: a function declarator in a for clause 1 is not reported | tests/lean/DriverTests `for_decl_functions` | not measured |
| `m4-for-decl-typedef` | Driver/Frontend | forDeclFunctions: a typedef name for a function type in a for clause 1 is not reported | tests/lean/DriverTests `for_decl_functions` | not measured |
| `m4-for-decl-block-typedef` | Driver/Frontend | forDeclFunctions: block-scope typedefs are not added to the function typedef names | tests/lean/DriverTests `for_decl_functions` | not measured |
| `m4-for-decl-ptr` | Driver/Frontend | declKind: a pointer to a function counts as a function | tests/lean/DriverTests `for_decl_functions` | not measured |
| `m4-do-continue-body` | C/Step | nullDo: the end of a do loop's body (and continue) runs the body again without the condition | C/SemTestsJump `continue_do_cond` | not measured |
| `m4-for-continue-no-step` | C/Step | nullForStep: the end of a for loop's body (and continue) skips the step | C/SemTestsJump `for_no_cond_step` | not measured |
| `m4-dowhile-scoped-body` | Frontend/Typed | Typed.stmtScoped: the body of a do statement is not scoped | IR/Lc/LowerTests `typed_loop_scoped` | not measured |
| `m4-scoped1-dowhile-body` | Frontend/Scoped | Scoped (scS): the body of a do statement is not scoped | Proof/Progress/ScopeTests `scS_loops` | not measured |

## Milestone 4, lane A2: the integer slice's follow-ups (issue #48) and `_Bool`

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4b-folded-rem-off` | Driver/FoldedRem | foldedRems: no `%` is taken for a folded remainder | tests/lean/DriverTests `folded_rems` | tests/run.sh's folded-remainder fixtures (not measured) |
| `m4b-folded-rem-kept` | Driver/FoldedRem | exprRems: a function body's remainder nodes are not counted | tests/lean/DriverTests `folded_rems` | tests/run.sh (not measured) |
| `m4b-argext-signed` | Backend/X64/Frame | argExt: a signed 8-bit argument zero-extended | tests/lean/BoolTests `arg_ext_32` | tests/abi/narrow (`n_out`), the Emit proofs (not measured) |
| `m4b-argext-off` | Backend/X64/Frame | argExt: no extension of narrow arguments | tests/lean/BoolTests `arg_ext_32` | tests/abi/narrow (`n_out`), the Emit proofs (not measured) |
| `m4b-tobool-trunc` | Compile/Lower | a conversion to `_Bool` truncates to the byte instead of comparing with 0 | tests/lean/BoolTests `toBool_values` | the Lower proofs, tests/abi/narrow (`n_ret_b`), difftest `+ints` (not measured) |
| `m4b-bool-signed` | Compile/Lower | styOf?: `_Bool` lowered to the signed byte | tests/lean/BoolTests `bool_intake` | the Lower proofs (not measured) |
| `m4b-tobool-any` | Frontend/Slice | toBoolConv: a `toBool` conversion to a type other than `_Bool` | tests/lean/BoolTests `bool_intake` | not measured |
| `m4b-intconv-bool` | Frontend/Slice | intToIntConv: an integer conversion to `_Bool` | tests/lean/BoolTests `bool_intake` | the Lower proofs (not measured) |
| `m4b-compound-bool` | Frontend/Slice | a compound assignment to a `_Bool` | tests/lean/BoolTests `bool_intake` | tests/intake/reject/bool.c (not measured) |
| `m4b-incdec-bool` | Frontend/Slice | `++`/`--` of a `_Bool` | tests/lean/BoolTests `bool_intake` | tests/intake/reject/boolinc.c (not measured) |
| `m4b-boolparam` | Frontend/Slice | checkFunction: a definition with a `_Bool` parameter | tests/lean/BoolTests `bool_intake` | tests/intake/reject/boolparam.c (not measured) |
| `m4b-typed-tobool` | Frontend/Typed | a `toBool` conversion of any type is typed | tests/lean/BoolTests `bool_typed` | the Lower proofs (not measured) |
| `m4b-arith-bool` | Frontend/Typed | arithOk: arithmetic typed in `_Bool` | tests/lean/BoolTests `bool_typed` | the Lower proofs (not measured) |

PR #53, reviews 1 to 4 (Codex): folded and discarded remainders (no
system-header exemption, `%=` too), overflowing constant expressions
anywhere (`Driver/Overflow.lean` elaborates again with no system
headers, as user code can pass for one, and refuses the unit if that
pass reports an error the first did not), the allowlist of static integer
initialisers (a pointer's conversion to `_Bool` is folded unchecked; one
pass over each initialiser, implicit zero initialisation accepted, and
`sizeof _Generic(...)` skipped), and the conversion of a null pointer to
`_Bool`. The harness fixes of the same reviews (`tests/abi/narrow/probe.c`'s
`_Bool` inputs without undefined shifts, `check_slice.py`'s pointer casts
after an integer cast or a control statement's condition, and its
parenthesised function declarators) are checked by `tests/abi/quick.sh`
(the probe under the shift sanitizer, where clang links it) and
`tests/difftest/quick.sh` (`ptrcast2.c`, `ptrcast3.c`, `ptrcast4.c`,
`fdecl.c`); each check fails on the code before its fix.
`m4b-folded-rem-off` and `m4b-folded-rem-kept` were updated for the new
text of `foldedRems` and `exprRems`, `m4b-boolinit-qcomma` and
`m4b-boolinit-postfix` for the index-based scan of review 3, and
`m4b-overflow-sys` for the fail-closed second pass of review 4.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4b-folded-rem-sysexempt` | Driver/FoldedRem | foldedRems: tokens flagged as in a system header are exempt | tests/lean/DriverTests `folded_rems_sys` | tests/run.sh `frem5.c`, `frem6.c` (not measured) |
| `m4b-folded-rem-modassign` | Driver/FoldedRem | foldedRems: `%=` tokens are not checked | tests/lean/DriverTests `folded_rems_assign` | not measured |
| `m4b-folded-rem-modassign-kept` | Driver/FoldedRem | exprRems: `%=` nodes are not counted | tests/lean/DriverTests `folded_rems_assign` | not measured |
| `m4b-overflow-sys` | Driver/Overflow | overflowIn: the second elaboration drops the warnings of files with a flagged token | tests/lean/DriverTests `overflow_anywhere` | tests/run.sh `booltrue.c`, `ovfline.c`, `ovfmark.c` (not measured) |
| `m4b-boolinit-ident` | Driver/BoolInit | intInitBad: identifiers accepted | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-boolkw` | Driver/BoolInit | intInitBad: `_Bool` casts accepted | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-kw` | Driver/BoolInit | boolOk: keywords in the `_Bool` allowlist | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-array` | Driver/BoolInit | cHasInt: arrays of integers are not checked | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-qcomma` | Driver/BoolInit | initEnd: a comma in a `?:` middle operand ends the initialiser | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-sizeof` | Driver/BoolInit | intInitBad: the operand of `sizeof` is checked (completeness) | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-postfix` | Driver/BoolInit | intInitBad: an unparenthesised `sizeof` operand never ends | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-braces` | Driver/BoolInit | boolInitBad: the outer braces are refused (completeness) | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-boolinit-zero` | Driver/BoolInit | boolInitPtrs: an object without an initialiser is refused (completeness) | tests/lean/DriverTests `bool_init_zero` | tests/run.sh `bstatic.c` (not measured) |
| `m4b-boolinit-generic` | Driver/BoolInit | intInitBad: an unparenthesised generic selection ends a `sizeof` operand (completeness) | tests/lean/DriverTests `bool_init_ptrs` | not measured |
| `m4b-overflow-errors` | Driver/Overflow | overflowIn: an error of the second elaboration is ignored, so an overflow it never reaches passes | tests/lean/DriverTests `overflow_fail_closed` | tests/run.sh `sysvoid.c` (not measured) |
| `m4b-tobool-ptr-one` | Compile/Lower | a pointer converted to `_Bool` is 1 whatever its truth | tests/lean/BoolTests `toBool_values` | tests/intake/accept/toBool.c (run), the Lower proofs (not measured) |

Issue #62 (PR #53, Codex round 5): a cast to `typeof(true)` converts to
`_Bool` in C23 with no `_Bool` keyword. The other fixes of the issue are
in the harness (`check_slice.py`'s `int ((f))(void)` and
`int *(f)(void)`, checked by `tests/difftest/quick.sh`'s `fdecl2.c` and
`ptrcast5.c`; `tests/intake/accept/toBool.c` reads its static `_Bool`
first) and the docs.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4c-boolinit-typeof` | Driver/BoolInit | intInitBad: a type name spelled with `typeof` accepted | tests/lean/DriverTests `bool_init_typeof` | tests/run.sh `booltypeof.c` (not measured) |

## PR 21, round 11 (issue #40), and issue #39

A checked link is staged in a private directory (`mktemp -d`, mode
0700) of the output's directory, its file reserved there before the link
(`Build.stagingPath`, `stagedName`, `stagingDir`); only a link the check
reads is staged (`Build.stagedLink`). A `DT_VERNEED` entry's `vn_file`
must name one of the `DT_NEEDED` entries (`Elf.File.lookupTableErrors`).
`--check-image --c-unit` declares the foreign functions the units call
with their prototypes' arities, as the post-link check does
(`CheckImage.replayForeign`, `CUnit.foreignOf`), and the frontend is
not run while `DEPENDENCIES_OUTPUT` or `SUNPRO_DEPENDENCIES` is set
(`Frontend.frontendSlice`, `depEnvSet`). A pure linker query
(`-Wl,--version`, `--help`) is no unchecked final link
(`Build.linkerQuery`, `ldQueryNames`). The existing mutation
`r9-drv-staging-name` was updated for the new staging path.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `r11-drv-staging-private` | Driver/Build | stagingPath: staged in the output's directory itself | tests/lean/DriverTests `staging_name_short` | tests/run.sh (not measured) |
| `r11-drv-staging-reserved` | Driver/Build | stagingPath: the staged file not reserved | tests/lean/DriverTests `staging_name_short` | not measured |
| `r11-elf-verneed-file` | Target/Elf | lookupTableErrors: vn_file need not be a DT_NEEDED entry | Target/ElfTests `dyn_verneed_file` | not measured |
| `r11-replay-foreign` | Driver/CheckImage | replayForeign: explicit --foreign only | tests/lean/DriverTests `replay_foreign` | tests/run.sh (not measured) |
| `r11-replay-foreign-override` | Driver/CheckImage | replayForeign: the derived arity kept beside an explicit one | tests/lean/DriverTests `replay_foreign` | not measured |
| `r11-dep-env-guard` | Driver/Frontend | frontendSlice: runs with DEPENDENCIES_OUTPUT set | tests/lean/DriverTests `dep_env_guard` | tests/run.sh (not measured) |
| `r11-drv-stage-unchecked` | Driver/Build | stagedLink: an unchecked (-pie) link staged | tests/lean/DriverTests `staged_only_checked` | tests/run.sh (not measured) |
| `i39-linker-query` | Driver/Build | uncheckedFinalLink: -Wl,--version refused | tests/lean/DriverTests `linker_queries` | tests/run.sh (not measured) |
| `i39-linker-query-v` | Driver/Build | ldQueryNames: -v a pure query | tests/lean/DriverTests `linker_queries` | tests/run.sh (not measured) |
| `i39-linker-query-operand` | Driver/Build | linkerQuery: an operand --version counts | tests/lean/DriverTests `linker_queries` | not measured |

## PR #43, Codex round 1

The staging is a `Driver.Staging` (its directory's `lstat` identity,
`entryId`): the check, the rename (`Staging.publish`) and the cleanup
(`Staging.cleanup`: `unlink` of the image and `rmdir`, no recursion)
run only while the entry is still the directory made; `mktemp`'s output
loses only its newline; a failed reservation removes the directory. A
mixed `--check-image` (`--unit` with `--c-unit`) derives no foreign
functions (`CheckImage.replayForeign`); a link of C with a pure linker
query is refused (`Build.linkRefusal`). `vn_file` is compared with the
`DT_NEEDED` names, now tested with one name at two offsets. Inherited
elision (`scripts/StatementDeps.lean`) is limited to statement wrappers
(`wrapped`), self-tested in `scripts/statement-deps.sh` (the harness
builds Lean test modules only, so its two mutations were run by hand:
both make the self-test fail). The existing mutations
`r9-drv-staging-name`, `r11-drv-staging-private`,
`r11-drv-staging-reserved`, `r11-replay-foreign` and
`r11-replay-foreign-override` were updated for the changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43-staging-cleanup-ours` | Driver/Build | Staging.cleanup: through a replaced entry | tests/lean/DriverTests `staging_cleanup` | not measured |
| `p43-staging-publish-ours` | Driver/Build | Staging.publish: from a replaced entry | tests/lean/DriverTests `staging_cleanup` | not measured |
| `p43-staging-reserve-cleanup` | Driver/Build | stagingPath: a failed reservation leaves the directory | tests/lean/DriverTests `staging_cleanup` | not measured |
| `p43-staging-mode` | Driver/Build | stagingPath: the directory mode 750 | tests/lean/DriverTests `staging_name_short` | tests/run.sh (not measured) |
| `p43-replay-mixed` | Driver/CheckImage | replayForeign: derived with registry units | tests/lean/DriverTests `replay_foreign` | not measured |
| `p43-c-linker-query` | Driver/Build | linkRefusal: C with -Wl,--version not refused | tests/lean/DriverTests `linker_queries` | tests/run.sh (not measured) |
| `p43-elf-verneed-offset` | Target/Elf | lookupTableErrors: vn_file compared by offset | Target/ElfTests `dyn_verneed_file` | not measured |

## PR #43, Codex round 2

A checked link is staged only where every directory on the real path of
the output's directory, from `/`, is one no other user can rename or
remove entries of (`Build.stableDir`, `unstableReason`, `dirChain`): a
directory owned by the user or root, writable by neither group nor
others unless sticky; examined with `lstat` numerically
(`entryInfo`, `parseEntryInfo`: `stat`'s `%f`, in the C locale), so a
non-English locale no longer breaks the staging. The staging is made in
that real path, its directory recorded and required to be the user's
with permission bits 0700 (`privateStaging`), and the output published
in the same real directory (`Staging.final`). A `vn_file` with a dynamic
string token (`$`) is refused (`Elf.File.lookupTableErrors`). Inherited
elision (`scripts/StatementDeps.lean`) applies only to the exact wrapper
occurrence (`constCount`: once, as the head of the value it wraps), and
only up to the last wrapper eliding something the statement elides;
self-tested in `scripts/statement-deps.sh` (cases J to M), and its two
mutations (the occurrence check disabled; every tracked head a wrapper
again) run by hand: each makes the self-test fail. `p43-staging-newline`
is retired: `mktemp` is now given an absolute real path, so its output
starts with `/` and trimming it as well is an equivalent mutant (the
leading-space case is still tested, in `staging_cleanup`). The existing
mutations `p43-staging-cleanup-ours`, `p43-staging-publish-ours`,
`p43-staging-mode`, `r11-elf-verneed-file` and `p43-elf-verneed-offset`
were updated for the changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43r2-stable-chain` | Driver/Build | stableDir: the parents not examined | tests/lean/DriverTests `staging_stable` | not measured |
| `p43r2-stable-real` | Driver/Build | stableDir: the path as given, not the real path | tests/lean/DriverTests `staging_cleanup` | not measured |
| `p43r2-stable-owner` | Driver/Build | unstableReason: another user's directory accepted | tests/lean/DriverTests `staging_stable_rule` | not measured |
| `p43r2-stable-group` | Driver/Build | unstableReason: group-writable accepted | tests/lean/DriverTests `staging_stable_rule` | not measured |
| `p43r2-stable-other` | Driver/Build | unstableReason: other-writable accepted | tests/lean/DriverTests `staging_stable_rule` | tests/run.sh (not measured) |
| `p43r2-stable-sticky` | Driver/Build | unstableReason: a sticky directory refused | tests/lean/DriverTests `staging_stable` | tests/run.sh (not measured) |
| `p43r2-stable-symlink` | Driver/Build | unstableReason: a non-directory accepted | tests/lean/DriverTests `staging_stable_rule` | not measured |
| `p43r2-numeric-mode` | Driver/Build | parseEntryInfo: the mode read as decimal | tests/lean/DriverTests `staging_stable_rule` | not measured |
| `p43r2-private-owner` | Driver/Build | privateStaging: another user's directory | tests/lean/DriverTests `staging_stable_rule` | not measured |
| `p43r2-private-mode` | Driver/Build | privateStaging: mode 0701 accepted | tests/lean/DriverTests `staging_stable_rule` | not measured |
| `p43r2-elf-verneed-token` | Target/Elf | lookupTableErrors: a tokenised vn_file matched as written | Target/ElfTests `dyn_verneed_file` | not measured |

## PR #43, Codex round 3

The image is staged and checked in a private directory of a stable root
(`Build.stagingRoot`: `TMPDIR` if stable, else `/tmp`, else the build is
refused), so the output's directory need not be stable; the checked
bytes are published by `Staging.publish`: a rename into a stable output
directory on the staging's file system, else a copy to a new file of the
output's directory created exclusively (`writeExclusive`, `freshName`,
with the checked file's mode set through the same descriptor) renamed
onto the output; a failed publication's temporary file is removed only
from a stable directory. The build's scratch directory is made in the
stable root too (`Build.mkTempDir`). The round-2 private-group exception is
withdrawn (its mutations with it). The cleanup's sentinel case shows it
is not recursive. An inherited elided constant may not occur directly in
the statement (`scripts/StatementDeps.lean`, self-test N; its mutation,
the check disabled, run by hand: the self-test fails). The existing
mutations `p43r2-stable-real`, `p43r2-stable-group` and
`r11-drv-staging-private` were updated for the changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43r3-root-unchecked` | Driver/Build | stagingRoot: an unstable TMPDIR used | tests/lean/DriverTests `staging_stable` | not measured |
| `p43r3-root-no-fallback` | Driver/Build | stagingRoot: no /tmp fallback | tests/lean/DriverTests `staging_stable` | tests/run.sh (not measured) |
| `p43r3-cleanup-recursive` | Driver/Build | Staging.cleanup: recursive | tests/lean/DriverTests `staging_cleanup` | not measured |
| `p43r3-scratch-root` | Driver/Build | mkTempDir: the scratch directory in an unstable TMPDIR | tests/lean/DriverTests `scratch_root` | not measured |

## PR #43, Codex round 4

A checked link is published only into an output directory no other user
can change, resolved once to its real path before the staging
(`Build.stagingPath`, `Staging.outDir`); every later name is in it. The
staged file is renamed onto the output, and only if that fails (`EXDEV`)
copied to a new file created with `O_CREAT|O_EXCL` (`.writeNew`; a taken
name, a FIFO included, is skipped), given the checked file's mode and
renamed; a failed copy's file is removed. The unstable-directory
branches of round 3 are gone, and their mutations (`p43r3-publish-mode`,
`-excl`, `-leave`, `-stable-remove`, `-fast-dev`, `-fast-off`) with them.
The plan's read check makes its scratch directory with `mkTempDir` (in
the stable root; no mutation tells it apart from the old `mktemp -t`
once it is removed). A `vn_file` is refused only for a glibc dynamic
string token (`Elf.hasDst`: `$ORIGIN`, `$LIB`, `$PLATFORM`, braced or
not), not for a literal `$`. The retained type of an elided definition
gets the wrapper-use guard (`scripts/StatementDeps.lean`, self-test O;
the guard disabled was run by hand: the case is then accepted, with the
inherited elision). `p43r2-elf-verneed-token` was updated for the
changed text.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43r4-outdir-unstable` | Driver/Build | stagingPath: an unstable output directory accepted | tests/lean/DriverTests `staging_publish` | tests/run.sh (not measured) |
| `p43r4-outdir-lexical` | Driver/Build | stagingPath: the output's directory as given, not its real path | tests/lean/DriverTests `staging_publish` | not measured |
| `p43r4-dst-any-dollar` | Target/Elf | hasDst: every `$` a token | Target/ElfTests `dst_tokens` | `dyn_verneed_file` (not measured) |
| `p43r4-dst-boundary` | Target/Elf | hasDst: `$ORIGINAL` a token | Target/ElfTests `dst_tokens` | not measured |
| `p43r4-dst-braced` | Target/Elf | hasDst: `${ORIGIN}` not a token | Target/ElfTests `dst_tokens` | not measured |

## PR #43, Codex round 5

One publication path (`Build.Staging.publish`), whatever the file
systems: a private directory (`mkdir -m 0700`, a fresh `.lean-cc-` name,
taken names passed over, checked `privateStaging`) is made in the
validated output directory, the checked bytes are written to a new file
there and flushed, given the checked file's mode and renamed onto the
output; the directory is then removed, and on a failure the file and
the directory are. So the output gets a set-group-ID directory's group,
and no other user can open the copy before the rename. The rename of
the staged file, and its round-4 mutations (`p43r4-publish-rename-first`,
`-mode`, `-taken`, `-tmp-left`, the last three replaced below), are
gone; `staging_publish` now exercises the copy on every layout, and its
taken-names case succeeds on the third name. Not told apart by a test:
the `privateStaging` check of the private directory (defence in depth
behind `mkdir -m 0700`), the flush (an error shows only on a full file
system or quota), and the identity check before the failure cleanup.
`scripts/statement-deps.sh` requires each positive probe's run to
succeed (self-test P: a probe with a refused later name fails, though
the earlier names' files are written).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `p43r5-rename-first` | Driver/Build | publish: the staged file renamed first | tests/lean/DriverTests `staging_publish` | tests/run.sh set-group-ID case (not measured) |
| `p43r5-private-mode` | Driver/Build | publish: the private directory made 0755 | tests/lean/DriverTests `staging_publish` | not measured |
| `p43r5-publish-mode` | Driver/Build | publish: the copy's mode 0644 | tests/lean/DriverTests `staging_publish` | not measured |
| `p43r5-publish-taken` | Driver/Build | publish: a taken name fails the publication | tests/lean/DriverTests `staging_publish` | not measured |
| `p43r5-failed-copy-left` | Driver/Build | publish: a failed publication's copy left | tests/lean/DriverTests `staging_publish` | not measured |
| `p43r5-failed-dir-left` | Driver/Build | publish: a failed publication's directory left | tests/lean/DriverTests `staging_publish` | not measured |
| `p43r5-dir-left` | Driver/Build | publish: the private directory left after success | tests/lean/DriverTests `staging_publish` | not measured |

## Milestone 4, lane S: structures and unions, step 1 (layout and member access)

The semantics reads structure layouts from the unit's composite table
(`compSize`, `objSize`, `memberOf`), initialiser steps reach members
(`subobject`), and `Red.member` designates a member by pointer arithmetic
within the object (docs/C-SEMANTICS.md, *Structures and unions*); the
intake admits complete, unpacked structures without flexible array
members, and members below `2 ^ 62` (docs/design/SLICES.md). The named
tests are `VerifiedCC/C/SemTestsStructs.lean` (semantics) and
`tests/lean/StructsTests.lean` (intake). Five existing mutations were
updated for the changed texts (`c-subobject-offset`,
`c-r3-incomplete-decay`, `typed1-global-size`, `lower-unused-obj-decl`,
`objsof-unused-decl`: `sizeOf` became `objSize` with the unit's table).
The link check's agreement of sizes (`symOK`, `Linked.WF.sameSize`) has
the regression test `link_sizes_agree` but no mutation: weakening it
breaks `wfCore_sound` (`wfCheck_sound` before issue #91), which the mutant's build of the test module
already compiles.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-compsize-complete` | C/Value | compSize: an incomplete structure has a size | C/SemTestsStructs `incomplete_no_size` | not measured |
| `m4s-objsize-array` | C/Value | objSize: an array of structures has one element's size | C/SemTestsStructs `struct_layout` | not measured |
| `m4s-elemsize-comp` | C/Value | elemSize: no size for a structure | C/SemTestsStructs `struct_layout` | not measured |
| `m4s-memberof-index` | C/Value | memberOf: member `i` is entry `i + 1` | C/SemTestsStructs `struct_layout` | not measured |
| `m4s-subobject-member-offset` | C/Step | subobject: a member at its structure's offset | C/SemTestsStructs `struct_subobject` | not measured |
| `m4s-subobject-elem-rest` | C/Step | subobject: a subobject of an element at the element's offset | C/SemTestsStructs `struct_subobject` | not measured |
| `m4s-subobject-bitfield` | C/Step | subobject: a bit-field is a subobject | C/SemTestsStructs `bitfield_no_subobject` | not measured |
| `m4s-red-member-offset` | C/Expr | Red.member: the member at offset 0 | C/SemTestsStructs `member_offset` | not measured |
| `m4s-red-member-bounds` | C/Expr | Red.member: the member need not lie in the object | C/SemTestsStructs `member_beyond_ub` | not measured |
| `m4s-member-lvalue` | C/Expr | NodeInSlice: a member of a non-lvalue | C/SemTestsStructs `member_needs_lvalue` | not measured |
| `m4s-store-padding` | C/Mem | setBytes: a store clobbers the bytes after it | C/SemTestsStructs `member_store_keeps_padding` | not measured |
| `m4s-compok-packed` | Frontend/Slice | compOk: packed structures | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-compok-fam` | Frontend/Slice | compOk: flexible array members | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-compok-empty` | Frontend/Slice | compOk: empty structures | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-member-offset-bound` | Frontend/Slice | checkMember: any member offset | tests/lean/StructsTests `member_ok` | not measured |
| `m4s-typed1-member` | Frontend/Typed | memberOk: any member offset | tests/lean/StructsTests `typed_member_ok` | the Lower proofs (not measured) |
| `m4s-compobj-array16` | Frontend/Slice | checkCompObj: a single structure aligned to 16 | tests/lean/StructsTests `comp_obj_align` | not measured |
| `m4s-align-le-16` | Frontend/Slice | checkAlign: any alignment of a structure object | tests/lean/StructsTests `comp_align_le_16` | not measured |

**Codex round 1 on PR #51.** The fixes have these mutations, and four
existing ones were updated for the changed texts (`c-r2-knr-proto`,
`c-r3-ext-knr`: compatibility across units became `Linked.CompatBy`;
`m4s-compobj-array16`: the array exception is by type, not by element
count). `m4s-compobj-align16` is retired: `checkCompObj` no longer
checks that the alignment divides 16 itself, as `compOk` makes the
entry's alignment divide 16 (`m4s-r1-comp-align16`). The link check's own candidate relation has
`m4s-r1-clink-closure`; weakening the check of the candidate (`pairOK`)
instead breaks `compatB_sound`, which the test module's build compiles
first.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r1-member-const` | Frontend/Slice | memberOk: a `const` member | tests/lean/StructsTests `comp_const_member` | not measured |
| `m4s-r1-member-align` | Frontend/Slice | memberOk: a member misaligned for its type | tests/lean/StructsTests `comp_member_misaligned` | not measured |
| `m4s-r1-comp-deep` | Frontend/Slice | deepAll: the held structures unchecked | tests/lean/StructsTests `comp_deep` | not measured |
| `m4s-r1-comp-align16` | Frontend/Slice | compShallowOk: an alignment above 16 | tests/lean/StructsTests `comp_ok` | not measured |
| `m4s-r1-ptr-comp` | Frontend/Slice | checkPtrComp: arithmetic on a pointer to any structure | tests/lean/StructsTests `ptr_comp` | not measured |
| `m4s-r1-union-init` | Frontend/Slice | checkCompInit: a structure or union local without an initialiser | tests/lean/StructsTests `comp_init` | not measured |
| `m4s-r1-compobj-arr1` | Frontend/Slice | checkCompObj: an array of one structure has no exception | tests/lean/StructsTests `comp_arr1_align` | not measured |
| `m4s-r1-local-align` | C/Step | localAlign: a local array keeps its element's alignment | C/SemTestsStructs `local_array_align` | not measured |
| `m4s-r1-member-fit` | C/Expr | Red.member: the structure need not fit from the pointer | C/SemTestsStructs `member_one_past_ub` | not measured |
| `m4s-r1-init-agg-zero` | C/Step | initAgg: the object's bytes indeterminate, not zero | C/SemTestsStructs `union_init_zeroes` | not measured |
| `m4s-r1-init-s-comp` | C/Step | initS: a union initialised without zeroing | C/SemTestsStructs `union_init_zeroes` | not measured |
| `m4s-r1-compmatch-name` | C/Value | compMatch: member names not compared | tests/lean/StructsTests `link_structural` | not measured |
| `m4s-r1-compmatch-offset` | C/Value | compMatch: member offsets not compared | tests/lean/StructsTests `link_structural` | not measured |
| `m4s-r1-compmatch-type` | C/Value | compMatch: member types not compared | C/SemTestsStructs `compat_members_deep` | not measured |
| `m4s-r1-compatby-diag` | C/Program | CompatBy: two entries of one unit related | C/SemTestsStructs `compat_same_unit_by_entry` | not measured |
| `m4s-r1-clink-closure` | Driver/CLinkCheck | candidate: no pairs met through members | tests/lean/StructsTests `link_structural` | not measured |

**Codex round 2 on PR #51.** The fixes have these mutations, and three
round-1 ones were updated for the changed texts (`m4s-r1-member-const`,
`m4s-r1-member-align`: `memberOk` also refuses enumerated and explicitly
aligned members; `m4s-r1-comp-deep`: `deepAll` became the walk
`deepAllGo`). The zeroing loop's mutations are killed by the lowering's
own tests, not by the proofs, which they also break.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r2-member-enum` | Frontend/Slice | memberOk: a member of an enumerated type | tests/lean/StructsTests `comp_member_align_enum` | not measured |
| `m4s-r2-member-explicit-align` | Frontend/Slice | memberOk: a member aligned beyond its type | tests/lean/StructsTests `comp_member_align_enum` | not measured |
| `m4s-r2-deep-seen` | Frontend/Slice | deepAllGo: an entry visited once per path to it | tests/lean/StructsTests `comp_shared_linear` | not measured |
| `m4s-r2-init-dest` | Frontend/Slice | compInitStep: a store into a `volatile` subobject | tests/lean/StructsTests `init_dest` | not measured |
| `m4s-r2-init-dest-obj` | Frontend/Slice | compInitStep: the initialisers of an object outside the slice refused too | tests/lean/StructsTests `init_dest_bad_object` | not measured |
| `m4s-r2-zero-bound` | Compile/Lower | zeroBody: the loop stops one element early | IR/Lc/LowerTests `lower_union_zero` | the Lower proofs (not measured) |
| `m4s-r2-zero-start` | Compile/Lower | zeroLoop: the counter starts at 1 | IR/Lc/LowerTests `lower_union_zero` | the Lower proofs (not measured) |
| `m4s-r2-zero-step` | Compile/Lower | zeroBody: the counter counts by 2 | IR/Lc/LowerTests `lower_union_zero` | the Lower proofs (not measured) |
| `m4s-r2-zero-value` | Compile/Lower | zeroBody: the loop stores ones | IR/Lc/LowerTests `lower_union_zero` | the Lower proofs (not measured) |
| `m4s-r2-zero-scale` | Compile/Lower | zeroBody: the address steps by a byte, not an element | IR/Lc/LowerTests `lower_array_zero` | the Lower proofs (not measured) |

**Codex round 3 on PR #51.** The fixes have these mutations. Three
earlier ones were updated for the changed texts: `m4s-r1-union-init`
(`checkUnionInit` became `checkCompInit`, killed by `comp_init`),
`m4s-r1-member-const` and `m4s-r2-member-enum` (`memberOk` also refuses
`volatile` members).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r3-member-volatile` | Frontend/Slice | memberOk: a `volatile` member | tests/lean/StructsTests `comp_volatile_member` | not measured |
| `m4s-r3-enum-reach-ptr` | Frontend/Slice | reachAllGo: pointer members not followed | tests/lean/StructsTests `enum_reach` | not measured |
| `m4s-r3-enum-reach-seen` | Frontend/Slice | reachAllGo: an entry visited once per path to it | tests/lean/StructsTests `comp_shared_linear` | not measured |
| `m4s-r3-enum-reach-unit` | Frontend/Slice | checkEnumReach: no walk | tests/lean/StructsTests `enum_reach_unit` | not measured |
| `m4s-r3-enum-reach-roots` | Frontend/Slice | checkEnumReach: the globals are no roots | tests/lean/StructsTests `enum_reach_unit` | not measured |
| `m4s-r3-comp-init-struct` | Frontend/Slice | checkCompInit: a structure local without an initialiser | tests/lean/StructsTests `comp_init` | not measured |
| `m4s-r3-align-alignas` | Driver/Frontend | alignedScan: `_Alignas` on a member | tests/lean/DriverTests `aligned_member_at` | not measured |
| `m4s-r3-align-attr` | Driver/Frontend | alignedScan: `aligned` on a member | tests/lean/DriverTests `aligned_member_at` | not measured |
| `m4s-r3-align-tag` | Driver/Frontend | alignedScan: a tagged structure's body missed | tests/lean/DriverTests `aligned_member_at` | not measured |
| `m4s-r3-align-body` | Driver/Frontend | alignedScan: every brace a structure body | tests/lean/DriverTests `aligned_member_at` | not measured |
| `m4s-r3-align-sys` | Driver/Frontend | alignedMemberAt: system headers not scanned (round 4) | tests/lean/DriverTests `aligned_member_at` | not measured |
| `m4s-r3-zero-run-adjacent` | Compile/Lower | groupCons: adjacent zeros not merged | IR/Lc/LowerTests `lower_zero_run` | not measured |
| `m4s-r3-zero-run-count` | Compile/Lower | groupCons: a run drops its first step's elements | IR/Lc/LowerTests `lower_zero_run` | the Lower proofs (not measured) |
| `m4s-r3-zero-run-pair` | Compile/Lower | groupCons: a pair keeps the second's elements only | IR/Lc/LowerTests `lower_zero_run` | the Lower proofs (not measured) |

**Rebased onto PR #56.** The structure and union checks of statements
(`Slice.compStmt`) reach the bodies of the new `do` and `for` loops.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-rb-comp-do` | Frontend/Slice | compStmt: a `do` body unchecked | tests/lean/StructsTests `comp_stmt_loops` | not measured |
| `m4s-rb-comp-for` | Frontend/Slice | compStmt: a `for` body unchecked | tests/lean/StructsTests `comp_stmt_loops` | not measured |

**Rebased onto PR #53.** `_Bool` members are refused for now, and a
static structure or union's initialiser is scanned for casts to `_Bool`
(`Driver.BoolInit.compInitBad`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-rb53-bool-member` | Frontend/Slice | memberOk: a `_Bool` member | tests/lean/StructsTests `comp_bool_member` | tests/run.sh `struct-bool-member.c` (not measured) |
| `m4s-rb53-bool-member-array` | Frontend/Slice | boolHeld: an array of `_Bool` not seen | tests/lean/StructsTests `comp_bool_member` | not measured |
| `m4s-rb53-comp-init` | Driver/BoolInit | boolInitPtrs: structure initialisers not scanned | tests/lean/DriverTests `bool_init_comp` | not measured |
| `m4s-rb53-comp-typedef` | Driver/BoolInit | compInitBad: a typedef name of `_Bool` passes | tests/lean/DriverTests `bool_init_comp` | not measured |
| `m4s-rb53-comp-typeof` | Driver/BoolInit | compInitBad: `typeof` passes | tests/lean/DriverTests `bool_init_comp` | not measured |

Milestone 4, lane B2b: `switch`, `case` and `default` in the first
slice. The intake refuses a `switch` one of whose labels is past an
initialisation in whose scope it is (`slice.jump-init`), types the
controlling expression as an integer and the `case` values as its
values, lets `break` leave a `switch`, and scopes the parts; the
semantics' `switchUB` covers a pointer.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-slice1-switch-init` | Frontend/Slice | Slice.checkStmt: a switch label past an initialisation is not refused (slice.jump-init) | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-seq` | Frontend/Slice | casePastInitList: the initialisations earlier in a block are forgotten | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-block` | Frontend/Slice | casePastInit: a nested block forgets the initialisations of the blocks around it | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-loop` | Frontend/Slice | casePastInit: the labels inside a loop of the switch body are not looked at | tests/lean/IntakeTests `switch_past_init_rejected` | not measured |
| `m4-slice1-switch-init-nested` | Frontend/Slice | casePastInit: the labels of a nested switch count for the outer one | tests/lean/IntakeTests `switch_accepted` | not measured |
| `m4-slice1-switch-body` | Frontend/Slice | Slice.checkStmt: the body of a switch is not checked | tests/lean/IntakeTests `switch_parts_checked` | not measured |
| `m4-typed1-switch-int` | Frontend/Typed | Typed.stmt: the controlling expression of a switch need not have an integer type | IR/Lc/LowerTests `typed_switch` | not measured |
| `m4-typed1-case-fits` | Frontend/Typed | Typed.stmt: a case value need not be a value of the controlling expression's type | IR/Lc/LowerTests `typed_switch` | not measured |
| `m4-typed1-switch-body` | Frontend/Typed | Typed.stmt: the statement of a default label is not typed | IR/Lc/LowerTests `typed_switch` | not measured |
| `m4-typed1-jumps-switch-cont` | Frontend/Typed | Typed.jumps: a continue inside a switch needs no loop | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-typed1-jumps-switch-brk` | Frontend/Typed | Typed.jumps: a break inside a switch needs a loop | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-scoped1-switch-cond` | Frontend/Scoped | Scoped (scS): the controlling expression of a switch is not scoped | Proof/Progress/ScopeTests `scS_switch` | not measured |
| `m4-scoped1-case-body` | Frontend/Scoped | Scoped (scS): the statement of a case label is not scoped | Proof/Progress/ScopeTests `scS_switch` | not measured |
| `m4-switch-ptr-ub` | C/Step | switchUB: a switch on a pointer has no rule | C/SemTestsJump `switch_ptr_ub` | not measured |
| `m4-case-range-off` | Driver/CaseRange | isRange: a '...' at depth 0 does not make a case label a range | DriverTests `case_ranges` | not measured |
| `m4-case-range-ternary` | Driver/CaseRange | isRange: the ':' of a conditional expression ends the case label | DriverTests `case_ranges` | not measured |
| `m4-continue-anywhere` | Frontend/Typed | Typed.jumps: continue may be outside every loop | IR/Lc/LowerTests `typed_jumps` | not measured |
| `m4-switch-continue` | Frontend/Typed | Typed.jumps: a switch is a target for continue, as a loop is | IR/Lc/LowerTests `typed_jumps` | not measured |

## Issue 65 (PR #43's sixth review)

The output of a checked link is resolved once, at the top of
`Build.build` (`resolveOutput`), and that path is the one every check of
the output, the staging and the publication use. The publication gives
the copy the mode GNU ld gives an output written there (`linkerMode`:
as created in the private directory, so under the umask or the output
directory's default ACL, plus the execute bits the umask allows), not
the staged file's; it runs its steps under `try`, so a tool that cannot
be started still removes the copy and the private directory. The test
fixtures (`scratchDir`) are made in a stable root, of the user's group
and not set-group-ID. A dependency variable set empty counts as set
(`depEnvSet`, which `checkDepEnv` now uses too). `p43r4-outdir-unstable`,
`-lexical` and `p43r5-publish-mode`, `-failed-copy-left`,
`-failed-dir-left` were updated for the changed text. Not told apart by
a Lean test: `build`'s use of the resolved path in its checks (a race
with a changing symbolic link; `staging_resolved` covers the staging),
and `checkDepEnv`'s reuse of `depEnvSet` (tests/run.sh, a build of C
with the variable set empty).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i65-resolved-ignored` | Driver/Build | stagingPath: the output resolved again | tests/lean/DriverTests `staging_resolved` | not measured |
| `i65-mode-staged` | Driver/Build | publish: the staged file's mode | tests/lean/DriverTests `staging_publish` (the default-ACL case) | not measured |
| `i65-mode-umask` | Driver/Build | linkerMode: every execute bit, whatever the umask | tests/lean/DriverTests `linker_mode` | not measured |
| `i65-mode-noexec` | Driver/Build | linkerMode: no execute bit | tests/lean/DriverTests `linker_mode` | `staging_publish` (not measured) |
| `i65-publish-throw-left` | Driver/Build | publish: a tool that cannot be started skips the cleanup | tests/lean/DriverTests `staging_publish` | not measured |
| `i65-dep-env-empty` | Driver/Frontend | depEnvSet: an empty value does not count | tests/lean/DriverTests `dep_env_guard` | tests/run.sh (not measured) |

## Milestone 4, builtins (byte swaps, bit counts, `__builtin_unreachable`)

GCC's byte swaps and bit counts (`C.bitBuiltin`, `Red.builtin`) and
`__builtin_unreachable()` (in `NodeInSlice` with no rule, so reaching it
is undefined), their intake (`Slice`, `Typed.bitBuiltinOk`, `Scoped`)
and the lowering's trees (`Compile/BitOps.lean`), each killed by a
definitions-only test (`VerifiedCC/C/SemTests.lean`, *Byte swaps and bit
counts*; `IR/Lc/LowerTests` `typed_bit_builtins`, `lower_bit_values`;
tests/lean/IntakeTests; `Proof/Progress/ScopeTests`). Not told apart by a
Lean test: the operand mask of the lowering (`lowBits`), which matters
only for operands `Typed` refuses (the proofs need it, and fail without
it), and the lowering of `__builtin_unreachable()` to no code (a guard
of `LowerTests` and tests/intake/accept/builtins.c cover it).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-bi-clz-zero` | C/Value | bitBuiltin: clz of zero is defined | C/SemTests `clz_ctz_zero_ub` | not measured |
| `m4-bi-ctz-as-clz` | C/Value | bitBuiltin: ctz counts the leading zeros | C/SemTests `bit_counts` | not measured |
| `m4-bi-byteswap-order` | C/Value | byteSwap: the bytes keep their order | C/SemTests `byte_swaps` | not measured |
| `m4-bi-bswap-width` | C/Value | bitBuiltin: a byte swap of width 8 is defined | C/SemTests `bit_widths` | not measured |
| `m4-bi-red-builtin-operand` | C/Expr | Red.builtin: the value is the operand | C/SemTests `popcount_step` | not measured |
| `m4-bi-builtin-settle` | C/Expr | Red.builtin: the operand's accesses stay unsettled | C/SemTestsR1 `builtin_return_settles` | not measured |
| `m4-bi-kids-unsupported` | C/Expr | builtinKids (`kidsOf`): every builtin of any width evaluates its operands | C/SemTests `unsupported_builtin_stuck` | not measured |
| `m4-bi-width-128` | C/Value | bitWidthOk: a 128-bit byte swap is in the width set | C/SemTests `bswap128_stuck` | not measured |
| `m4-bi-width-clz16` | C/Value | bitWidthOk: a 16-bit bit count is in the width set | C/SemTests `clz16_stuck` | not measured |
| `m4-bi-nis-width` | C/Expr | NodeInSlice: a builtin of any width is in the slice | C/SemTests `bswap128_stuck` | not measured |
| `m4-bi-ctz-zero` | C/Value | bitBuiltin: ctz of zero is defined | C/SemTests `ctz32_high_ub` | not measured |
| `m4-bi-unreachable-outside` | C/Expr | NodeInSlice: `__builtin_unreachable` is outside the slice | C/SemTests `unreachable_inSlice` | not measured |
| `m4-bi-slice1-memcpy` | Frontend/Slice | forbidden?: `__builtin_memcpy` is not refused | tests/lean/IntakeTests `other_builtins_rejected` | not measured |
| `m4-bi-slice1-args` | Frontend/Slice | checkNode: a builtin's operands are not checked | tests/lean/IntakeTests `bit_builtin_operand_checked` | not measured |
| `m4-bi-typed1-width` | Frontend/Typed | bitOperandOk: an operand of any width | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-typed1-signed` | Frontend/Typed | bitOperandOk: a signed operand | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-typed1-count-res` | Frontend/Typed | bitBuiltinOk: a count of any result type | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-typed1-bswap-res` | Frontend/Typed | bitBuiltinOk: a byte swap of any result type | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-bi-scoped1-builtin` | Proof/Progress/Scope | scN: a builtin's operands are not scoped | Proof/Progress/ScopeTests `scN_builtin` | not measured |
| `m4-bi-lower-clz-le` | Compile/BitOps | clzE: counts the k with x <= 2^k | IR/Lc/LowerTests `lower_bit_values` | not measured |
| `m4-bi-lower-ctz-mask` | Compile/BitOps | ctzE: the mask of j bits, not j + 1 | IR/Lc/LowerTests `lower_bit_values` | not measured |
| `m4-bi-lower-bswap-shift` | Compile/BitOps | bswapE: a byte shifted by n bits, not 8n | IR/Lc/LowerTests `lower_bit_values` | not measured |
| `m4-bi-lower-popcount-bit` | Compile/BitOps | bitAt: two bits at a position | IR/Lc/LowerTests `lower_bit_values` | not measured |

## Milestone 4, `__builtin_trap` (B-2)

`__builtin_trap()` ends the program abnormally (GCC's manual, *Other
Builtins*): a new terminal state `trapped` at every level, the LTS's
`trap`, and the behaviour `Beh.trap tr`, which a target matches only with
a trap after the same trace. The open target traps at the invalid-opcode
exception that `ud2` raises (`Open.Step.trap`, never `hwFault`). Each
mutation sends a trap elsewhere (to `halted`, a return, `hlt`, the
permitted fault) or drops it, and is killed by a definitions-only test
(`C/SemTestsR1` *`__builtin_trap()`*, `Target/OpenTests` *The trap*, the
IR semantics tests, `LineariseTests`, `SelectTests`, `Proof/Emit/Tests`,
`IR/Lc/LowerTests`, tests/lean/IntakeTests); end to end,
tests/intake/accept/trap.c.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-trap-c-step` | C/Step | Step.trap: to `halted` | C/SemTestsR1 `trap_steps` | not measured |
| `m4-trap-c-kids` | C/Expr | builtinKids: `__builtin_trap()` does not unfold | C/SemTestsR1 `trap_unfolds` | not measured |
| `m4-trap-c-lts` | C/Step | openLTS: `trapped` is no trap | C/SemTestsR1 `trapped_traps` | not measured |
| `m4-trap-c-closed` | C/Closed | closedLTS: `trapped` is no trap | C/SemTestsR1 `trapped_traps` | not measured |
| `m4-trap-open-step` | Target/Open | Step.trap: to the permitted fault | Target/OpenTests `ud2_traps` | not measured |
| `m4-trap-open-hw` | Target/Open | Step.hwFault: also at the invalid-opcode exception | Target/OpenTests `ud2_not_failHw` | not measured |
| `m4-trap-open-lts` | Target/Open | lts: `trap` is no trap | Target/OpenTests `ud2_traps` | not measured |
| `m4-trap-lc` | IR/Lc/Sem | Step.trap: to `halted` | IR/Lc/SemTests `lc_trap` | not measured |
| `m4-trap-cfg` | IR/Cfg/Sem | Step.trap: to `halted` | IR/Cfg/SemTests `cfg_trap` | not measured |
| `m4-trap-flat` | IR/Cfg/Flat | FStep.trap: to `halted` | Bridge/FlatTests `flat_trap` | not measured |
| `m4-trap-mx` | Backend/X64/Mx/Sem | Step.trap: to `halted` | Backend/X64/Mx/SemTests `mx_trap` | not measured |
| `m4-trap-lin` | Compile/Linearise | go: trap ends its block with a return | Compile/LineariseTests `lin_trap` | not measured |
| `m4-trap-sel` | Backend/X64/Select | selTerm: trap as a return | Backend/X64/Mx/SelectTests `sel_trap` | not measured |
| `m4-trap-seq` | Backend/X64/Seq | SCtx.term: trap as `hlt` | Proof/Emit/Tests `term_trap_ud2` | not measured |
| `m4-trap-lower` | Compile/Lower | rvalueNode: `__builtin_trap()` emits nothing | IR/Lc/LowerTests `lower_trap` | not measured |
| `m4-trap-typed1` | Frontend/Typed | node': `__builtin_trap()` is not typed | IR/Lc/LowerTests `typed_bit_builtins` | not measured |
| `m4-trap-slice1` | Frontend/Slice | forbidden?: `__builtin_trap` is refused | tests/lean/IntakeTests `trap_accepted` | not measured |

## PR 74, Codex round 1 (issue #75)

A staged link's output is classified (published, or discarded for
`/dev/null`) on the path as resolved (`Build.outputTarget`, with a test
hook between the resolution and the classification), not as spelled.
`build` records the resolved output (`Timing.output`), and `Main.main`
writes the time report only if it does not name it
(`timeReportAllowed`). `Staging.publish` reads identities through an
injectable `info`; when `stat` cannot be run, the private directory is
identified in the process (`lstat`'s type), and if that fails too the
diagnostic says what is left. The test fixtures' expected modes come
from a probe file in each output directory (so a default ACL on
`TMPDIR` is allowed for), `setfacl` failing to start skips only the ACL
case, and tests/run.sh's empty-variable build uses `-save-temps=obj`, so
a refusal later than preflight would leave `env-app-a.i` (checked by
hand with `checkDepEnv` disabled). `p43r5-publish-taken`,
`-failed-copy-left` and `-dir-left` were updated for the changed text.
Not told apart by a Lean test: `build`'s recording of the resolved
output in `Timing.output` (`timeReportAllowed` is tested on its own).
The test-only fixes have no product code to mutate.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i75-classify-spelled` | Driver/Build | outputTarget: classified as spelled | tests/lean/DriverTests `output_target_pinned` | not measured |
| `i75-report-ignored` | Driver/Build | timeReportAllowed: always written | tests/lean/DriverTests `time_report_aliases_resolved` | not measured |
| `i75-identity-fallback` | Driver/Build | publish: no in-process identity when stat cannot run | tests/lean/DriverTests `staging_publish` | not measured |

Milestone 4, lane B2b: labels and `goto` in the first slice. The intake
refuses a `goto` with no label and a label defined twice
(`slice.goto`), a `goto` into an object's scope past its initialisation
(`slice.jump-init`), and a `goto` back inside a block with an object
declared without an initialiser (`slice.goto-back`) or over the
initialisation of a structure, union or array in a block it stays in
(`slice.goto-reinit`); `Typed.labelsOk`
asks distinct labels and a label for every `goto`, and the labelled
statement is typed and scoped.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-slice1-goto-missing` | Frontend/Slice | Slice.gotoProblems: a goto with no label in its function is not refused (slice.goto) | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-label-twice` | Frontend/Slice | Slice.checkGotos: a label defined twice in a function is not refused (slice.goto) | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-init` | Frontend/Slice | Slice.gotoProblems: a goto into an object's scope past its initialisation is not refused (slice.jump-init) | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-init-seq` | Frontend/Slice | Slice.sitesList: the initialisations earlier in a block are forgotten | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-loop` | Frontend/Slice | Slice.sites: the labels inside a loop or switch are not found | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-back` | Frontend/Slice | Slice.gotoProblems: a goto back inside a block with an object without an initialiser is not refused (slice.goto-back) | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-back-uninit` | Frontend/Slice | Slice.sites: no block counts as having an object without an initialiser | tests/lean/IntakeTests `goto_rejected` | not measured |
| `m4-slice1-goto-back-forward` | Frontend/Slice | Slice.gotoProblems: a forward goto inside a block with an object without an initialiser is refused as going back | tests/lean/IntakeTests `goto_accepted` | not measured |
| `m4-slice1-goto-reinit` | Frontend/Slice | Slice.gotoProblems: a goto back over the initialisation of an aggregate in a block it stays in is not refused (slice.goto-reinit) | tests/lean/IntakeTests `goto_reinit_rejected` | IR/Lc/LowerTests rejections, tests/run.sh (not measured) |
| `m4-slice1-goto-reinit-agg` | Frontend/Slice | Slice.checkFunction: no local counts as an aggregate | tests/lean/IntakeTests `goto_reinit_rejected` | IR/Lc/LowerTests rejections, tests/run.sh (not measured) |
| `m4-slice1-goto-reinit-scope` | Frontend/Slice | Slice.sites: a block's objects are not in scope inside it | tests/lean/IntakeTests `goto_reinit_rejected` | not measured |
| `m4-typed1-labels-nodup` | Frontend/Typed | Typed.labelsOk: the labels of a function body need not be distinct | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-typed1-labels-goto` | Frontend/Typed | Typed.labelsOk: a goto need not name a label of the function body | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-typed1-labelnames-loop` | Frontend/Typed | Typed.labelNames: the labels inside a loop or switch are not found | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-typed1-label-body` | Frontend/Typed | Typed.stmt: the statement of a label is not typed | IR/Lc/LowerTests `typed_labels` | not measured |
| `m4-scoped1-label-body` | Frontend/Scoped | Scoped (scS): the statement of a label is not scoped | Proof/Progress/ScopeTests `scS_label` | not measured |

## Issue 78 (the goto follow-ups of PR 76's second review)

`Slice.checkGotos` skips a function body with no label and no `goto`
(`hasJumps`): its jump sites cost time quadratic in the initialised
objects. `checkGotos_skip` proves the skip for every such body (so the
skip's removal fails to build it, with no timing), and
`checkGotos_many_inits` applies it to 3000 initialised objects. Also:
the generator's sibling-block jump with locals on both sides and in the
shared outer block (`GENERATOR_VERSION` 5), the scalar counterpart of
`goto-reinit.c` as an accept fixture compared with gcc (42), and the
docs.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i78-goto-skip-off` | Frontend/Slice | checkGotos: no skip | tests/lean/IntakeTests `checkGotos_skip` | not measured |
| `i78-hasjumps-switch` | Frontend/Slice | hasJumps: a switch skipped | tests/lean/IntakeTests `hasJumps_found` | not measured |
| `i78-hasjumps-case` | Frontend/Slice | hasJumps: under case or default not found | tests/lean/IntakeTests `hasJumps_found` | not measured |

## Milestone 4, the overflow-checking builtins: the semantics

`__builtin_add_overflow`, `sub` and `mul` (`C.ovfOp`, `Red.overflow`,
`ovfTarget`, `NodeInSlice`), each killed by a definitions-only test in
`VerifiedCC/C/SemTestsOverflow.lean`. Not mutated: the conversion of the
stored value (`convInt`), since the store's encoding wraps it to the
chunk's width anyway, so a test cannot tell it apart.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-ovf-sub-op` | C/Value | ovfOp: sub adds | C/SemTestsOverflow `ovf_values` | not measured |
| `m4-ovf-flag` | C/Expr | Red.overflow: the value is whether the result fit | C/SemTestsOverflow `ovf_add_step` | not measured |
| `m4-ovf-range-kind` | C/Expr | Red.overflow: the result is checked against `long`, not the type of `*p` | C/SemTestsOverflow `ovf_add_step` | not measured |
| `m4-ovf-settle` | C/Expr | Red.overflow: the operands' accesses stay unsettled | C/SemTestsOverflow `ovf_add_step` | not measured |
| `m4-ovf-store-in-footprint` | C/Expr | Red.overflow: the store is in the value's footprint, unsettled | C/SemTestsOverflow `ovf_assign_same_ok` | not measured |
| `m4-ovf-initialise` | C/Expr | Red.overflow: the store may write a read-only object | C/SemTestsOverflow `ovf_readonly_ub` | not measured |
| `m4-ovf-noconflict` | C/Expr | Red.overflow: the operands may conflict | C/SemTestsOverflow `ovf_operands_conflict_ub` | not measured |
| `m4-ovf-noconflict-dest` | C/Expr | Red.overflow: the destination may conflict with the operands | C/SemTestsOverflow `ovf_dest_conflict_ub` | not measured |
| `m4-ovf-nis-volatile` | C/Expr | NodeInSlice: an overflow builtin storing to a volatile object is in the slice | C/SemTestsOverflow `ovf_volatile_stuck` | not measured |
| `m4-ovf-kids` | C/Expr | builtinKids: the overflow builtins do not unfold | C/SemTestsOverflow `ovf_unfolds` | not measured |

## Milestone 4, the overflow-checking builtins, lowered: the intake

The intake of `__builtin_add_overflow`, `__builtin_sub_overflow` and
`__builtin_mul_overflow` (`Slice`, `Typed`). The lowering
(`Compile.Overflow`) is untrusted and has no mutations (*Scope*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4-ovf-slice-mul-refused` | Frontend/Slice | `__builtin_mul_overflow` is refused | tests/lean/IntakeTests `overflow_builtins` | not measured |
| `m4-ovf-typed-mul-untyped` | Frontend/Typed | an overflow-checking multiplication is not typed | IR/Lc/LowerTests `typed_overflow_builtins` | not measured |
| `m4-ovf-typed-target` | Frontend/Typed | the object need not be of a slice type | Proof/Lower/Rvalue `node_overflow` | not measured |

## Milestone 4, volatile, part (a): the semantics of volatile accesses

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4v-read-stored` | C/Step | VolStep.load: the read's value is not tied to the value stored | C/SemTestsVolatile `vol_read_only_stored` | not measured |
| `m4v-read-silent` | C/Expr | Red.load: a volatile lvalue is read silently | C/SemTestsVolatile `vol_read_not_silent` | not measured |
| `m4v-read-addr` | C/Step | VolStep.load: the event has the block's address, not the accessed byte's | C/SemTestsVolatile `vol_read_stored_value` | not measured |
| `m4v-store-value` | C/Step | VolStep.store: the event's value is not tied to the stored value | C/SemTestsVolatile `vol_store_value_is_event` | not measured |
| `m4v-store-clash` | C/Step | VolStep.store: no `WriteClash` check, so `v = (v = 1)` is defined | C/SemTestsVolatile `vol_store_clash_ub` | not measured |
| `m4v-comma-settle` | C/Expr | Red.commaL: the sequence point does not settle (the change of `c-r1-comma-settle`), so `v = (v = 1, 2)` is undefined | C/SemTestsVolatile `vol_comma_order` | C/SemTestsR1 `seq_point_settles` (not measured) |
| `m4v-ub-none` | C/Step | VolRedex: a volatile read is never a volatile redex, so one with no step is stuck, not undefined | C/SemTestsVolatile `vol_misaligned_ub` | C/SemTestsVolatile `vol_misaligned_step_ub` (not measured) |
| `m4v-not-recorded` | C/Step | Step.vol: the event is not recorded for the pending external call | C/SemTestsVolatile `vol_step_event` | not measured |
| `m4v-record-internal` | C/Step | recordEv: an event under an internal call's frame is not recorded for the pending call below it | C/SemTestsVolatile `vol_step_event_internal` | not measured |
| `m4v-init-silent` | C/Step | Step.initV: initialising a volatile object is silent | C/SemTestsVolatile `vol_init_not_silent` | not measured |
| `m4v-init-noevent` | C/Step | Step.initVol: the initialisation makes no event | C/SemTestsVolatile `vol_init_event` | not measured |
| `m4v-zero-silent` | C/Step | Step.initZero: zeroing an element of a volatile array is silent | C/SemTestsVolatile `vol_zero_not_silent` | not measured |
| `m4v-zero-array` | C/Step | hasVolatile: an array of volatile elements has no volatile part, so it is zeroed silently in one step | C/SemTestsVolatile `vol_zero_all_split` | not measured |
| `m4v-param-entry` | C/Step | CallStep.internalVol: the call enters the body without writing the volatile parameters | C/SemTestsVolatile `call_vol_param_entry` | not measured |
| `m4v-callin-entry` | C/Step | Step.callInVol: the callback enters the body without writing the volatile parameters | C/SemTestsVolatile `callIn_vol_param_entry` | not measured |
| `m4v-param-all` | C/Step | volEntry: every parameter is written, not only the volatile ones | C/SemTestsVolatile `vol_param_entry` | not measured |
| `m4v-param-read-vol` | C/Step | paramRead: the bound value is read through a volatile lvalue (an extra read event) | C/SemTestsVolatile `vol_param_entry` | not measured |
| `m4v-fe-discard` | CFrontend Elab/Body (scratch copy) | an expression statement without lvalue conversion, so `v;` does not read `v` | C/SemTestsVolatileFrontend `frontend_discarded_volatile_read` | not measured |
| `m4v-ptr-expose-init` | C/Step | Step.initVol: the event's value is `ToAbi`'s, which exposes a pointer's pointee | C/SemTestsVolatile `vol_ptr_init_private` | not measured |
| `m4v-ptr-expose-load` | C/Step | VolStep.load: the event's value is `ToAbi`'s, which exposes a pointer's pointee | C/SemTestsVolatile `vol_ptr_load_private` | not measured |
| `m4v-ptr-expose-store` | C/Step | VolStep.store: the event's value is `ToAbi`'s, which exposes a pointer's pointee | C/SemTestsVolatile `vol_ptr_store_private` | not measured |
| `m4v-placed` | C/Step | Step.volUB: no `Mem.RevealMore`, so an access undefined for some placements only is defined | C/SemTestsVolatile `vol_bool_placement_ub` | not measured |
| `m4v-init-order` | C/Step | Step.initStore: a volatile subobject's initialiser may be taken before an earlier one's | C/SemTestsVolatile `vol_init_list_order` | not measured |
| `m4v-zero-order` | C/Step | Step.initZeroVol: a volatile element may be zeroed before an earlier one | C/SemTestsVolatile `vol_zero_all_in_order` | not measured |
| `m4v-zero-split` | C/Step | Step.initZeroSplit: never applies, so `volatile int a[2] = {};` is stuck | C/SemTestsVolatile `vol_zero_all_split` | not measured |
| `m4v-record-all` | C/Step | recordEv: the event is recorded for every pending external call, not only the nearest | C/SemTestsVolatile `vol_step_event_nearest` | not measured |
| `m4v-param-unrevealed` | C/Step | Step.initVol: the block must already be revealed, so a fresh volatile parameter is never written | C/SemTestsVolatile `vol_param_entry_trace` | not measured |

## Milestone 5, lane D: separate links (#57)

The unit records of lean-cc's objects (`Driver/UnitRecord.lean`) and the
link decision with records in a link's inputs (`Driver.linkRefusal`;
docs/DRIVER.md, *Checking separate links*).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `urec-decode-count` | Driver/UnitRecord | decode: a wrong argument count accepted | tests/lean/DriverTests `unit_records` | not measured |
| `urec-decode-version` | Driver/UnitRecord | decode: a record of another format accepted | tests/lean/DriverTests `unit_records` | not measured |
| `urec-decode-empty` | Driver/UnitRecord | decode: an empty tag accepted | tests/lean/DriverTests `unit_records` | not measured |
| `urec-encode-nowarn` | Driver/UnitRecord | Record.encode: `-w` not recorded | tests/lean/DriverTests `unit_records` | not measured |
| `urec-asm-type` | Driver/UnitRecord | notesOfAsm: noteAsm's notes not found in assembly | tests/lean/DriverTests `unit_records` | not measured |
| `build-records-refused` | Driver/Build | linkRefusal: a link with records refused under `-fvcc-require-image-check` | tests/lean/DriverTests `unit_records` | tests/run.sh (*Separate links*) |
| `build-records-scope` | Driver/Build | linkRefusal: a link of recorded units not held to the check's scope | tests/lean/DriverTests `unit_records` | not measured |
| `urec-cwd-joined` | Driver/CUnit | relativeIn: a relative joined `-IDIR` not seen (no working directory recorded) | tests/lean/DriverTests `unit_records` | not measured |

The driver's input and output around the link (`Driver/Main.lean`,
`UnitRecord.prescan`, `CUnit.compileRecorded`) are not reachable from a
`#guard`, so their mutations are not in `scripts/mutation_check.py`. Each
was applied once by hand, with lean-cc rebuilt and the *Separate links*
block of `tests/run.sh` run, and each was rejected there:

| Mutation (by hand) | File | Change | Rejected by tests/run.sh (*Separate links*) |
|---|---|---|---|
| drop the record | Driver/Main | compileToAsm: `noteAsm` not appended | 13 failures (no note in `a.o`; the `-r`, `-l` and `-S` links refused as unrecorded) |
| accept unscanned units | Driver/Main | postLink: a record the pre-scan missed accepted | 2 failures (the linker-script cases) |
| skip the duplicate tag | Driver/Main | postLink: two units with one tag accepted | 1 failure (one source compiled twice) |
| ignore shared libraries | Driver/UnitRecord | prescan: a shared library's records ignored | 1 failure (the shared library) |
| a fresh tag | Driver/CUnit | compileRecorded: the unit compiled with another tag | 7 failures (every replayed image mismatches) |
| skip the replay | Driver/Main | postLink: no recorded unit recompiled (so no check) | 8 failures (the check does not run) |

## PR 61, Codex round 1 (separate links)

The readers of `Driver/UnitRecord.lean` (extended section numbering,
nested thin-archive members, the linker map) and the replay's
preprocessor script (`CUnit.replayCppScript`):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `urec-elf-xnum` | Driver/UnitRecord | notesOfElf: extended section numbering not read (`e_shnum` 0 taken for no sections) | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-elf-xindex` | Driver/UnitRecord | notesOfElf: an `e_shstrndx` of `SHN_XINDEX` not read from section header 0 | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-thin-nested` | Driver/UnitRecord | members: a thin archive's `/NAMEOFFSET:MEMBEROFFSET` reference refused | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-map-section-name` | Driver/UnitRecord | mapOwners: an input-section line with its section name first not read | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-map-spaces` | Driver/UnitRecord | mapOwners: a file name with a space cut at it | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-replay-env` | Driver/CUnit | replayCppScript: the dependency-output variables not cleared | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-replay-cd` | Driver/CUnit | replayCppScript: the preprocessor not run in the recorded directory | tests/lean/DriverTests `unit_record_readers` | not measured |

The input and output around the link again need lean-cc rebuilt; each was
applied once by hand and the *Separate links* block of `tests/run.sh` run:

| Mutation (by hand) | File | Change | Rejected by tests/run.sh (*Separate links*) |
|---|---|---|---|
| a required check met by no unit | Driver/Main | postLink: `-fvcc-require-image-check` with no unit in the image accepted | 1 failure (the unused archive) |
| accept a lost record | Driver/Main | postLink: an included unit whose record is not in the image accepted | 1 failure (the linker script discarding a note) |
| any output is ours | Driver/Main | postLink: an existing output a linker query did not write is read | 1 failure (`-Wl,--version` and an existing output) |
| no replay reads | Driver/Main | the replay's sources and headers not among the reads | 4 failures (`-o` a unit's source, `-Map=` a header, and what follows them) |
| a dynamic freestanding pre-scan | Driver/Main | prescan: a freestanding link's `-l` resolved as a dynamic link | 1 failure (`libfoo.a` beside `libfoo.so`) |
| `--pop-state` does not restore | Driver/UnitRecord | prescan: `--pop-state` leaves `-Bstatic` in force | 1 failure (`--push-state`/`--pop-state`) |
| a map on standard output | Driver/Main | `-Wl,-M` accepted for a checked link | 1 failure (`-Wl,-M`) |
| `-###` not conditional | Driver/Main | `-###`: the conditional note not printed | 1 failure (`-###`) |

## PR 61, Codex round 2 (separate links)

The bounds of the ELF reader, the map read by its columns, the
compatibility of `-l` candidates, archive members of one name, the
include-path variables and units with nothing to compare:

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `urec-elf-shnum-bound` | Driver/UnitRecord | notesOfElf: an extended section count not bounded by the file before the headers are read | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-elf-shstrndx-range` | Driver/UnitRecord | notesOfElf: the name table's index not checked against the count | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-map-0x-owner` | Driver/UnitRecord | mapRowOwner: an owner whose path starts with `0x` dropped | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-map-columns` | Driver/UnitRecord | mapRowOwner: a size not in its column taken for a row | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-compat-machine` | Driver/UnitRecord | elfForTarget: the ELF machine not read | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-compat-mixed` | Driver/UnitRecord | archiveCompat: an archive of 32- and 64-bit members taken for one ld skips | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-dup-members` | Driver/UnitRecord | memberRecords: two members of one name in an archive with records not refused | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-cpath-relative` | Driver/CUnit | relativeSearchPath: a relative include-path directory not seen | tests/lean/DriverTests `unit_record_readers` | not measured |
| `cunit-checked-bytes` | Driver/CUnit | hasCheckedBytes: a unit of labels alone taken for one with code or data | tests/lean/DriverTests `unit_record_readers` | not measured |

The input and output around the link need lean-cc rebuilt. Each of
these was applied once by hand, and the *Separate links* block of
`tests/run.sh` was run:

| Mutation (by hand) | File | Change | Rejected by tests/run.sh (*Separate links*) |
|---|---|---|---|
| the probe takes a record's raw options | Driver/CUnit | withReplayCpp: options the frontend refuses replaced by defaults, and replayDeps given the record's arguments | 2 failures (a record's `-o FILE` written, from an object and from an unused archive member) |
| archive members probed before the link | Driver/Main | replayReads: an archive member's record treated as an object's | 1 failure (the unused member's record refuses the link) |
| plain gcc lists the headers | Driver/CUnit | replayDeps: `gcc -E -I… -M`, not the frontend's command | 2 failures (headers read under `__has_feature`, in an object and in a member) |
| no member reads after the link | Driver/Main | postLink: the included members' headers not checked | 1 failure (`-o` a member's header) |
| a link outside the scope replays | Driver/Main | postLink: the `-pie` link replayed | 1 failure (the gone source) |
| a model with nothing in it checked | Driver/Main | postLink: units of declarations alone checked | 2 failures (with and without the flag) |
| `--check-image` of nothing | Driver/CheckImage | units of declarations alone checked | 1 failure (`--check-image` of them) |
| an incompatible candidate taken | Driver/UnitRecord | findLib: a 32-bit `libfoo.a` taken | 1 failure (the 64-bit one in the next directory) |
| an undetermined candidate taken | Driver/UnitRecord | findLib: an archive of 32- and 64-bit members taken as compatible | 1 failure (the mixed archive) |
| an undetermined candidate scanned | Driver/UnitRecord | prescan: the candidate it cannot judge read | 1 failure (the mixed archive) |
| each owner re-reads its archive | Driver/UnitRecord | ownersRecords: no index cache | 1 failure (3000 members not read within 60 s) |
| the CPATH directory dropped | Driver/CUnit | recordOf: a relative `CPATH` directory not seen | 1 failure (the replay misses `v.h`) |

## PR 61, Codex round 3 (separate links)

The include-path variables in the record, and a map owner's archive
found by its member. The anchors of `urec-map-section-name`,
`urec-map-spaces` (the map now read by its columns, `mapRowOwner`) and
`r9-drv-object-only` (`linkRefusal` with records) no longer occurred, so
the script reported them `NOPATCH`, which it counts as a failure (its
exit status is 1 for anything not `KILLED`); this table had listed them
as killed from before the rewrites. They were updated to the current
text and are killed again by their tests.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `urec-record-cpath` | Driver/UnitRecord | Record.encode: the compile's `C_INCLUDE_PATH` written as its `CPATH` | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-split-first` | Driver/UnitRecord | pickSplit: of several archives with the owner's member, the first taken | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-split-none` | Driver/UnitRecord | pickSplit: an owner no archive has taken to have no records, though the link has some | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-map-section-name` (updated) | Driver/UnitRecord | mapRowOwner: a row with its section name first not read | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-map-spaces` (updated) | Driver/UnitRecord | mapRowOwner: a file name with a space cut at it | tests/lean/DriverTests `unit_record_readers` | not measured |
| `r9-drv-object-only` (updated) | Driver/Build | linkRefusal: an object-only final link without records accepted under -fvcc-require-image-check | tests/lean/DriverTests `object_only_links` | not measured |

Applied once each by hand, with lean-cc rebuilt and the *Separate links*
block of `tests/run.sh` (and its freestanding `main` tests) run:

| Mutation (by hand) | File | Change | Rejected by tests/run.sh |
|---|---|---|---|
| a stale replay continues | Driver/Main | postLink: a unit recompiling to another hash not refused | 3 failures (a changed value, a removed definition, a stale member of `lib.a(debug).a`) |
| a stale replay continues, `--check-image` | Driver/CheckImage | the same, from records | 1 failure (the removed definition) |
| the user's map not checked | Driver/Main | build's `deferred` empty | 7 failures (the map copied over `inc/h.h`, and the tests after it) |
| the user's map may be the output | Driver/Build | checkAuxNotFinal: the deferred writes not compared | 1 failure (`-Map` naming the output) |
| the time report written over a read | Driver/Main | main: the report written though it is one of the reads | 1 failure (the member's header changed) |
| the time report not checked | Driver/Build | build: the report not among the writes checked | 1 failure (the link not refused) |
| freestanding `main` late | Driver/Main | postLink: mainProblem only for units with code or data | 1 failure (a foreign `main` beside declarations) |
| include-path variables not restored | Driver/CUnit | withReplayCpp: the replay with the link's environment | 2 failures (`CPATH`, `C_INCLUDE_PATH` at the compile only) |
| `C_INCLUDE_PATH` from `CPATH` | Driver/CUnit | withRecordedSearchPaths: the wrong field | 1 failure (`C_INCLUDE_PATH`) |
| `-B` after `-Wl,-L` | Driver/UnitRecord | prescan: the forwarded directories before gcc's | 1 failure (the `-B` library) |
| any archive prefix a hit | Driver/UnitRecord | ownersRecords: a split counted without its member | 2 failures (`lib.a(debug).a` read as ambiguous) |
| early writes allowed | Driver/Main | auxWrites: an existing dependency file not refused | 1 failure (`-MF` over a member's header) |

## PR 61, Codex round 4 (separate links)

The files the map says the link loaded, and GCC's dependency escaping
read back exactly:

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `urec-map-loads-absolute` | Driver/UnitRecord | mapLoads: a `LOAD` row with a relative path not read | tests/lean/DriverTests `unit_record_readers` | not measured |
| `build-make-even-escape` | Driver/Build | makeWordsStep: an even run of backslashes before a space escapes it too | tests/lean/DriverTests `unit_record_readers` | not measured |
| `build-make-undoubled` | Driver/Build | makeWordsStep: the backslashes before an escaped space not halved | tests/lean/DriverTests `unit_record_readers` | not measured |
| `build-make-hash` | Driver/Build | makeWordsStep: the backslash before `#` kept | tests/lean/DriverTests `unit_record_readers` | not measured |

Applied once each by hand, with lean-cc rebuilt and the *Separate links*
block of `tests/run.sh` (and its freestanding `main` tests) run:

| Mutation (by hand) | File | Change | Rejected by tests/run.sh |
|---|---|---|---|
| loaded DSOs not read | Driver/Main | postLink: the map's `LOAD` rows not checked for shared libraries with records | 1 failure (the DSO a linker script loads) |
| a literal owner wins | Driver/UnitRecord | ownersRecords: an object of the owner's name taken though an archive has the member | 1 failure (`lib.a(x.o)` both) |
| the link in the caller's locale | Driver/Build | execute: no `LC_ALL=C` for the link | 3 failures (`fr_BE` maps, the link's environment) |
| gcc's search path in the caller's locale | Driver/UnitRecord | gccLibraryDirs: no `LC_ALL=C` | 1 failure (`-B` under `fr_BE`) |
| the report written while reads are unknown | Driver/Main | main: `Timing.readsKnown` ignored | 2 failures (a dependency file that is the time report, with and without a member's header) |
| deferred aliases not checked | Driver/Build | build: no `checkDeferredAliases` | 2 failures (the same two) |
| the map after publishing | Driver/Build | build: the user's map written after the rename | 1 failure (an unwritable map replaced the output) |
| the private map for every link | Driver/Main | readsMap: also for a link outside the check's scope | 1 failure (`-pie -Wl,-M`) |
| unresolved replay reads accepted | Driver/Main | recordedReads: a listed file that does not exist accepted | survived: no name GCC writes is misread by `makeWords` now, so no test reaches it; the check is kept so that one that is fails closed (as in `inputReads`) |

The time report after a failed probe (a header an earlier probe found)
is protected twice, by the reads kept as each probe succeeds and by
`Timing.readsKnown`; each alone keeps the test passing.

## PR 61, Codex round 5 (separate links)

GCC's LTO partition objects, which the map loads and gcc removes:

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `urec-ltrans-any-dir` | Driver/UnitRecord | isLtransTemp: an ltrans name in any directory taken for gcc's temporary | tests/lean/DriverTests `unit_record_readers` | not measured |
| `urec-ltrans-no-number` | Driver/UnitRecord | isLtransTemp: an ltrans name without its partition number accepted | tests/lean/DriverTests `unit_record_readers` | not measured |

Applied once each by hand, with lean-cc rebuilt and the *Separate links*
block of `tests/run.sh` (and its freestanding `main` tests) run:

| Mutation (by hand) | File | Change | Rejected by tests/run.sh |
|---|---|---|---|
| resolved inputs not reads | Driver/Main | replayReads: the pre-scan's files left out | 2 failures (`-Map=libf.a`, a map over a thin archive's member; the two after them follow from the replaced inputs) |
| an ltrans object refused | Driver/Main | postLink: GCC's removed LTO partition not accepted | 1 failure (lean-cc with `gcc -flto`) |
| reads known before the link | Driver/Main | build's `readsAfterLink` false | 1 failure (a time report over a member's header, the link refused before the members' probes) |
| foreign members read | Driver/UnitRecord | memberNotes: a 32-bit member given to the 64-bit reader | 1 failure (an explicit archive with an unused 32-bit member) |
| a gone member read | Driver/UnitRecord | memberNotes: a thin member's missing file read | 1 failure (a gone, unneeded member) |
| plans not cached | Driver/Build | gccWritesIn: no cache | 2 failures (a plain `-c` asked `gcc -###` twice, a checked link five times) |

## PR 61 rebased onto PR #43 (separate links)

The separate-link check on PR #43's single publication path: the user's
map is copied in `build`'s `beforePublish`, after the checks and before
`Staging.publish`; only a link the check reads is staged (`stage` is
`exe && unchecked.isNone`, and the in-place output's stamp is taken for
any other link). The replay's private directory is made by the driver's
`mkTempDir`, in the stable root (`CUnit.withReplayCpp`'s `scratch`); the
frontend's guard against the dependency variables, which PR #43 added,
sees them unset in a replay, whose preprocessor unsets them
(`CUnit.replayGetEnv`); the post-link check of the writes uses the plan
made before the staging, so each gcc plan is still asked for once.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `cunit-replay-env-guard` | Driver/CUnit | replayGetEnv: the dependency variables passed through | tests/lean/DriverTests `replay_env` | tests/run.sh (the replay under `SUNPRO_DEPENDENCIES`) |

Applied once each by hand, with lean-cc rebuilt and the *Separate links*
block of `tests/run.sh` (and its freestanding `main` tests) run:

| Mutation (by hand) | File | Change | Rejected by tests/run.sh |
|---|---|---|---|
| map not a deferred write | Driver/Main | build's `deferred` empty | 12 failures (a map over a header the check reads; the replaced header fails the replays after it) |
| map not checked against the output | Driver/Build | checkAuxNotFinal: no `deferred` | 1 failure (`-Map` naming the output) |
| time report not a write | Driver/Build | extraWrites: no time report | 2 failures (`--time-report` over a member's header, after a failed probe) |
| time report written over a read | Driver/Main | the report's read check dropped | 1 failure (`--time-report` over a member's header) |
| link locale inherited | Driver/Build | the link step without `LC_ALL=C` | 3 failures (`LC_ALL=fr_BE`, `-B` under `fr_BE`, the link's environment) |
| deferred aliases unchecked | Driver/Build | checkDeferredAliases not run | 1 failure (`-MF` and `--time-report` naming one file) |
| map after publication | Driver/Build | beforePublish after `Staging.publish` | 1 failure (a map that cannot be written changes the output) |
| private map always | Driver/Main | readsMap: also for a link outside the check's scope | 1 failure (`-pie -Wl,-M`) |
| reads known before the link | Driver/Main | build's `readsAfterLink` false | 1 failure (a time report before the members' probes) |
| plans not cached | Driver/Build | gccWritesIn: no cache | 2 failures (`gcc -###` twice for `-c`, five times for a checked link) |
| post-link writes of the staged plan | Driver/Build | refuseOverwrites on the staged plan, not `p₀` | 1 failure (a checked link asked `gcc -###` twice) |
| replay scratch in TMPDIR | Driver/CUnit | withReplayCpp: `mktemp -t`, not `scratch` | 1 failure (the replay's directory in an unstable `TMPDIR`) |
| replay under the dependency guard | Driver/CUnit | compileRecorded: frontendSlice with the real environment | 1 failure (a replay under `SUNPRO_DEPENDENCIES`) |
| unstaged output stamp not taken | Driver/Main | `before` only for a link without units | 1 failure (a `-pie` linker query over an earlier output) |

**After PR #69 (switch).** `Slice.compStmt` had no case for `switch`,
`case`, `default` (or `label`), so a structure or union operation in a
`switch` went unchecked; it now reaches them.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-rb69-comp-switch` | Frontend/Slice | compStmt: a `switch` body unchecked | tests/lean/StructsTests `comp_stmt_switch` | not measured |
| `m4s-rb69-comp-case` | Frontend/Slice | compStmt: a `case` or `default` statement unchecked (labels still checked) | tests/lean/StructsTests `comp_switch_source` | not measured |
| `m4s-rb69-comp-switch-ctl` | Frontend/Slice | compStmt: a `switch`'s controlling expression unchecked | tests/lean/StructsTests `comp_switch_source` | not measured |
| `m4s-rb69-comp-label` | Frontend/Slice | compStmt: a labelled statement unchecked | tests/lean/StructsTests `comp_stmt_switch` | not measured |

## Issue 70 (the one-pass branch check)

`imageProblems` checks our direct branches with `callTargetProblemsFast`:
the program laid out once, its labels and the directives at each address
in hash maps (the first of each), and each piece's directives numbered
in one pass. `callTargetProblemsFast_eq` proves it equal to
`callTargetProblems`, the specification, which is now
`callTargetProblemsWith` given `Linked.addr`, `fetchOk` and
`Piece.withAddrs`. `img-call-target`, `-call-target-ext`,
`-call-dest-label`, `-const-add` and `-jcc-dest` were updated for the
generalized text (`callTargetProblemsWith`, `constValueWith`,
`branchDestsWith`); they now mutate both versions. A change to the fast
version's meaning (its hash maps, `addrsFrom`, its fetch test) breaks
`callTargetProblemsFast_eq` in ImageCheck itself, so it is rejected by
the proof and listed here as no mutation (a mutation must keep the
mutated file compiling; `i70-fast-fetch-any`, which did not, is dropped
for issue #95).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i70-image-slow-calltarget` | Target/ImageCheck | imageProblemsFast (the driver's, since issue 116): the quadratic callTargetProblems | VerifiedCC/Target/ImageTests `call_target_fast` (the constants `imageProblems` and `imageProblemsFast` use) | not measured |

## Issue 95 (Codex on PR #93)

`startsAt` indexes each run of directives at one address once, by
`runsAt` (one entry per run) computed without stack growth
(`startsAtGo`), not once per directive, which cost the square of a run's
length (many labels at one address). `callTargetProblemsFast` builds no
index when our pieces have no direct branch (`hasBranches`;
`callTargetProblems_of_not_hasBranches`: the specification then reports
nothing). The per-run index is pinned by `call_target_index` (two
entries for 20000 aliased labels); a change to it that keeps its meaning
is not one the proofs (`startsAt_find`) survive, so it has no mutation.
`manyCallsWant 0` expects `f0+1` to have no address (no `f0`).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i95-index-eager` | Target/ImageCheck | callTargetProblemsFast: the index built without a direct branch | VerifiedCC/Target/ImageTests `call_target_index` (the constants `callTargetProblemsFast` uses) | not measured |
| `i95-has-branches-any` | Target/ImageCheck | hasBranches: a label of ours counts as a direct branch | VerifiedCC/Target/ImageTests `call_target_index` | not measured |

## Issue 94 (the image check in one pass)

`checkFile` runs `checkFast`, `relocProblemsFast` and
`readBackProblemsFast` (`Target/ImageFast.lean`, `Target/ImageCheck.lean`).
These build the labels' hash map once (`labelMap`, passed to
`modelOfMap`), number each piece's directives in one pass (`addrsOf`),
and compute our pieces' ranges once. `checkFast_eq`,
`relocProblemsFast_eq` and `readBackProblemsFast_eq` prove them equal to
`LinkCheck.check`, `relocProblems` and `readBackProblems`, the
specifications `checkFile_nil` is stated with. The fast checks run the
specifications' own text: `LinkCheck.contentErrors`, `Disasm.decodeErrors`
and `Disasm.disasmErrors` are `contentErrorsWith`, `decodeErrorsWith` and
`disasmErrorsWith` at the model's values and `Piece.withAddrs`, and the
fast checks call the same definitions with `labelMap`'s model and
`addrsOf`. So the `chk-*` and `dis-*` mutations change both, and their
tests still kill them. The mutations below change only the cost. (Until
issue #109, each of `checkFast`, `decodeErrorsFast` and
`disasmErrorsFast` built its own map, and the symbols' check,
`LinkCheck.symOk`, still searched the image's symbols and laid the
program out for each symbol: see *Issue 109*.)

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i94-check-slow` | Target/ImageCheck | checkFile: `LinkCheck.check` | VerifiedCC/Target/ImageTests `check_fast` (the constants `checkFile` uses) | not measured |
| `i94-reloc-slow` | Target/ImageCheck | checkFile: `relocProblems` | VerifiedCC/Target/ImageTests `check_fast` | not measured |
| `i94-readback-slow` | Target/ImageCheck | checkFile: `readBackProblems` | VerifiedCC/Target/ImageTests `check_fast` | not measured |
| `i94-check-relayout` | Target/ImageFast | checkFast: `Linked.model` (a layout for each lookup) | VerifiedCC/Target/ImageTests `check_fast` (the constants `checkFast` uses) | not measured |
| `i94-decode-withaddrs` | Target/ImageFast | decodeErrorsFast: `Piece.withAddrs` | VerifiedCC/Target/ImageTests `check_fast` | not measured |

## Issue 109 (the one-pass image check: Codex round 1 on PR #106)

`labelMap` and `callTargetProblemsFast` lay the program out by
`addressed` (`Target/ImageFast.lean`), which builds `Linked.exe`'s
`withAddresses` by accumulation (`layoutRev`, `addressedRev`;
`addressed_eq`), not by Kraken's `withAddresses`, which recurs once for
each directive. `checkFile` builds the labels' map once and passes it to
`checkFast` and `readBackProblemsFast` (so to `decodeErrorsFast` and
`disasmErrorsFast`), which are their specifications at `labelMap L`.
The symbols' check is `LinkCheck.symErrorsWith`, which `symErrors` is an
instance of; `checkFast` runs it with the image's symbols and the
external functions in hash maps and the labels' map (`symErrorsFast`,
`symErrorsFast_eq`). Changes to what these compute break their equality
proofs in ImageFast and ImageCheck, so they have no mutation here; the
relocation cases of ImageTests (`reloc_static`, `reloc_gotpcrel`,
`reloc_by_address`, `reloc_unloaded`) run through both
`relocProblems` and `relocProblemsFast`, and `layout_tail` checks a
relocation at either end of each of our pieces by both. The mutations
below change only the cost.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i109-labels-relayout` | Target/ImageFast | labelMap: `Linked.exe.withAddresses` | VerifiedCC/Target/ImageTests `layout_tail` (the constants `labelMap` uses) | not measured |
| `i109-calltarget-relayout` | Target/ImageCheck | callTargetProblemsFast: `Linked.exe.withAddresses` | VerifiedCC/Target/ImageTests `layout_tail` | not measured |
| `i109-sym-slow` | Target/ImageFast | checkFast: `LinkCheck.symErrors` | VerifiedCC/Target/ImageTests `check_fast` | not measured |
| `i109-sym-find` | Target/ImageFast | symErrorsFast: the image's symbols searched, not `symMap` | VerifiedCC/Target/ImageTests `check_fast` | not measured |
| `i109-readback-own-map` | Target/ImageCheck | checkFile: the read-back with its own `labelMap` | VerifiedCC/Target/ImageTests `check_fast` (one `labelMap` in `checkFile`) | not measured |

## Issue 116 (the foreign pieces' sort and the labels' addresses)

`checkFile` builds the model by `modelFast` and runs the boundary,
export and dynamic checks by `imageProblemsFast`. `modelFast` is `model`
(`modelWith`) with `foreignPiecesFast`, which orders each foreign
piece's labels (all the foreign labels in one interval of a section
outside our pieces, which may be thousands of definitions) by
`sortByFast`, a merge sort (`List.mergeSort`),
not by `Link.sortBy`, an insertion sort; `sortByFast_eq`
(`Target/ImageFast.lean`) proves them equal, so `foreignPiecesFast_eq`
and `modelFast_eq` hold. `imageProblemsFast` runs
`boundaryProblemsWith`, `exportProblemsWith` and `dynamicProblemsWith`,
which the specifications are at `Linked.addr`, at the labels' map that
`checkFile` already builds (`labelMap_get`), so `imageProblemsFast_eq`
holds. The equality proofs catch a disagreement between a fast path and
its specification; a change to what both compute alike, in a body they
share (`modelWith`, or the `...With` checks: dropping the relocation
check from `dynamicProblemsWith`, say), changes both sides and leaves the
proofs valid, so the regression tests of the checks (the `dyn_*`,
`model_*` and boundary tests) protect the behaviour they share. The
mutations below change only the cost; `image_fast_sort` checks the
constants `checkFile`, `modelFast`, `foreignPiecesFast` and
`imageProblemsFast` use, that `checkFile` builds one `labelMap`, and
that the shared bodies use only their callbacks (no `foreignPieces`,
`Link.sortBy` or `Linked.addr`, and no `labelMap` built again), which no
equality proof can see, and that `sortByFast` is `List.mergeSort`; it
sorts 20,000 labels in ascending order, the insertion sort's worst case,
and in descending order.
`i70-image-slow-calltarget` now changes `imageProblemsFast`, the path
the driver runs; `imageProblemsFast_eq` rewrites both sides by
`callTargetProblemsFast_eq`, so the mutant reaches `call_target_fast`
(Codex round 1 on PR #137).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i116-model-slow` | Target/ImageCheck | checkFile: `model`, not `modelFast` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |
| `i116-image-slow` | Target/ImageCheck | checkFile: `imageProblems`, not `imageProblemsFast` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |
| `i116-sort-insertion` | Target/ImageCheck | foreignPiecesFast: `Link.sortBy` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |
| `i116-boundary-addr` | Target/ImageCheck | imageProblemsFast: the boundary check at `Linked.addr` | VerifiedCC/Target/ImageTests `image_fast_sort` | not measured |

**Issue #59 (Codex round 4 on PR #51).** The follow-up fixes have these
mutations; `m4s-r3-align-attr` and `m4s-r3-align-sys` were updated for
the changed texts (the scan's groups also report braces; system headers
are scanned), and `m4s-r3-enum-reach-roots` for the roots of
`checkEnumReach`, now the defined or used globals and functions only.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4s-r4-align-brace` | Driver/Frontend | alignGroupEnd: a brace in an attribute's arguments | tests/lean/DriverTests `aligned_member_at` | not measured |
| `m4s-r4-align-allow-user` | Driver/Frontend | alignedMemberAt: `max_align_t` admitted from any file | tests/lean/DriverTests `aligned_member_at` | not measured |
| `m4s-r4-member-nested-array` | Frontend/Slice | memberAlign: one level of arrays only | tests/lean/StructsTests `comp_member_nested_array` | not measured |
| `m4s-r4-enum-unused` | Frontend/Slice | checkEnumReach: unused declarations' types checked too | tests/lean/StructsTests `enum_reach_unit` | not measured |
| `m4s-r4-enum-link` | Driver/CLinkCheck | wfCheck (problem before #91): no enumerated-member check of a linked symbol's declarations | tests/lean/DriverTests `link_enum_unused` | not measured |
| `m4s-r4-enum-link-fun` | Driver/CLinkCheck | enumUnitsOK (enumOK before #91): function declarations not checked | tests/lean/DriverTests `link_enum_unused` | not measured |
| `m4s-r4-enum-link-obj` | Driver/CLinkCheck | enumUnitsOK (enumOK before #91): object declarations not checked | tests/lean/DriverTests `link_enum_unused` | not measured |
| `m4s-r4-decl-used` | Driver/CLinkCheck | declUsedB: every declaration counts as used | tests/lean/DriverTests `link_incomplete_unused` | not measured |
| `m4s-r4-enum-unused-fun` | Frontend/Slice | checkEnumReach: unused function declarations' types checked too | tests/lean/DriverTests `enum_reach_unused_fun` | not measured |
| `m4s-r4-enum-used-fun` | Frontend/Slice | checkEnumReach: a declared and called function left to the link check | tests/lean/DriverTests `enum_reach_unused_fun` | not measured |

**Issue #91 (Codex round 1 on PR #90).** `wfCheck` is now the whole link
check, `C.Linked.WF` (`wfCore`) with the enumerated-type guard, so that a
caller with elaborated units cannot skip it; `problem` is `none` exactly when
`wfCheck` holds. The enumerated-type guard walks each unit's table once
(`enumUnitsOK`), not once per declaration (`enumOK`, which now only
names the symbol at fault). `m4s-r4-enum-link`, `m4s-r4-enum-link-fun`
and `m4s-r4-enum-link-obj` were updated for the changed texts (the guard
is `enumUnitsOK`, a conjunct of `wfCheck`). `r4-link-gate` (`problem`
reporting units that do not link as linking) is removed: `problem` now
tests `wfCheck` alone, and `problem_eq_none` proves it `none` exactly
when `wfCheck` holds, so any such weakening breaks the build of
Driver/CLinkCheck.lean itself, before the test module (as weakening
`symOK` breaks `wfCore_sound`); `c_units_link` still tests it. The scan of member alignment
specifiers reports why it refuses (`AlignHit`: a member's specifier, or a
brace in an attribute's arguments, with a message of its own);
`m4s-r3-align-alignas`, `m4s-r3-align-attr`, `m4s-r3-align-sys` and
`m4s-r4-align-allow-user` were updated for the changed texts. A
comparison of alignment specifiers (`alignSpecOK`, with mutations
`i91-align-spec-equal`, `i91-align-spec-def`, `i91-plain-align-array`,
`i91-plain-align-incomplete` and `i91-wfcheck-align`) was removed after
Codex round 1 on PR #102: the units cannot tell `_Alignas` from GNU's
`aligned`, so it refused valid GNU C that main accepts; the link check
again asks only divisibility (`symOK`, proved by `wfCore_sound`, so no
mutation), and `link_align_specifiers` tests the GNU link.
`enum_units_once` counts the walks (`enumWalks`) instead of timing them.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i91-wfcheck-ast` | Driver/CLinkCheck | wfCheck: enumOK's conjunct always true, for a caller with ASTs | tests/lean/DriverTests `link_check_ast` | not measured |
| `i91-enum-per-decl` | Driver/CLinkCheck | enumWalks: one walk per root, not per unit | tests/lean/DriverTests `enum_units_once` | not measured |
| `i91-align-brace-reason` | Driver/Frontend | alignGroupHit: a brace reported as a member's specifier | tests/lean/DriverTests `aligned_brace_reason` | not measured |
| `i91-align-brace-std` | Driver/Frontend | alignedScan: no brace refusal on the `[[...]]` branch | tests/lean/DriverTests `aligned_brace_reason` | not measured |

## Issue 79 (volatile follow-ups of PR #71's third review)

The pinned frontend emits the initialisation steps of a designated
initialiser in layout order, not the list's (C17 6.7.9p19), so the
driver refuses a designator in the initialiser of an automatic object
with a volatile part (`Driver/VolInit.lean`, `[slice.volatile-designator]`;
`tests/intake/reject/volatile-designator.c`). `vol_store_not_silent`
shows that no redex rule stores to a volatile lvalue without its event.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i79-voldesig-any-type` | Driver/VolInit | volDesignators: objects with no volatile part checked too | tests/lean/DriverTests `vol_designators` | not measured |
| `i79-voldesig-none` | Driver/VolInit | volDesignators: a found initialiser never refused | tests/lean/DriverTests `vol_designators` | not measured |
| `i79-voldesig-after-comma` | Driver/VolInit | designatorAt: only a designator after `{` | tests/lean/DriverTests `vol_designators` | not measured |
| `i79-voldesig-compound` | Driver/VolInit | volDesignators: a compound literal's list looked for after `=` | tests/lean/DriverTests `vol_designators` | not measured |
| `i79-store-silent` | C/Expr | Red.assign: no non-volatile premise | VerifiedCC/C/SemTestsVolatile `vol_store_not_silent` | not measured |

## Issue 123 (items 1 and 2: volatile designated initialisers)

`vol_mixed_first` and `vol_mixed_zero_first` (VerifiedCC/C/SemTestsVolatile)
check the order of the explicit and implicit volatile writes of
`volatile int a[3] = { [0] = 1, [2] = 2 };`, whose steps the frontend
emits in layout order (`frontend_mixed_designators`); docs/C-SEMANTICS.md,
*Volatile accesses*, says where the step order differs from C17's list
order, and that `lean-cc` refuses those initialisers (issue #79).

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i123-mixed-store-order` | C/Step | initStore: no wait for earlier volatile steps | VerifiedCC/C/SemTestsVolatile `vol_mixed_zero_first` | `vol_init_list_order` (`m4v-init-order`) |
| `i123-mixed-zero-order` | C/Step | initZeroVol: no wait for earlier volatile steps | VerifiedCC/C/SemTestsVolatile `vol_mixed_first` | `vol_zero_all_in_order` (`m4v-zero-order`) |

**Issue #111 (Codex round 2 on PR #102).** `problem` computes `wfCore`
once: when it passes, only the enumerated-type guard and its diagnosis
(`enumProblem`) run, not `symOK` again (`coreProblem` explains a
`wfCore` failure). Both `problem` and `wfCheck` combine `wfCore` with the
guard through `wfCheckWith`, and `problem_eq_none` is proved without
opening it, so the mutations of the guard (`m4s-r4-enum-link`,
`i91-wfcheck-ast`, now on `wfCheckWith`) still reach their named tests.
`enumUnitsOK` is `enumUnitsOKBy` with `enumWalk`, so
that `enum_units_once` counts the walks of the guard itself.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i111-problem-core-twice` | Driver/CLinkCheck | problem: symOK searched again when only the guard fails | tests/lean/DriverTests `problem_core_once` | not measured |
| `i111-walks-bypass` | Driver/CLinkCheck | enumUnitsOK: walks without enumUnitsOKBy | tests/lean/DriverTests `enumUnitsOK_eq` | not measured |

**Issue #121 (Codex round 1 on PR #120).** `coreProblem` names the
link's target (`L.target.name`), and `enum_second_unit` puts the
offending unit second, so that a guard walking the first unit only
passes it. The C17 alignment gap is pinned with units in the slice
(`link_align_c17_gap`), and `link_enum_signature_gap` matches the
refusals' messages, not only their id.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `i121-core-target-fixed` | Driver/CLinkCheck | coreProblem: a fixed target name | tests/lean/DriverTests `core_problem_target` | not measured |
| `i121-walk-first-unit` | Driver/CLinkCheck | enumWalks: the first unit only | tests/lean/DriverTests `enum_second_unit` | not measured |

**Issue #125.** `bool_init_linear` counts the static-initialiser scans'
steps instead of timing them: `intInitBad` and `boolInitBad` are
`intInitBadBy` and `boolInitBadBy` with no counting (`intInitBad_eq`,
`boolInitBad_eq`, by `rfl`), and the test runs them in a state monad with
a tick per token visited, asking for exactly the tokens up to the one
found. A wall-clock limit of a second failed under load (1,150 to
2,078 ms at load averages over 100). Each token of the integer scan is
one call of a pure step (`initStep`) and one recursive call, so the scan
does the same work in `Id` as in the state monad (Codex round 1 on PR
#136: an ordinary step built eagerly was run at every token by `Id` and
deferred by the state monad). `m4b-boolinit-eager`, which bound the
ordinary step at every token, is removed: the scan no longer has an
ordinary step to bind. The count sees only the work done through the
tick, not a traversal in a pure helper. The hunks of the other
`m4b-boolinit-*` mutations and `m4c-boolinit-typeof` follow the new text.

## Milestone 4, volatile, part (b) (the target's volatile accesses)

The open process (`Open.Step`) has a table of volatile accesses
(`Image.vol`, from the units' objects through `Link.Linked.vols`) and the
volatile ranges of the image (`Image.volRanges`, the objects of
`Iface.vols` at their addresses). An instruction of the table steps only
by `Step.vol`, whose event is its one data access (`OutA`), matching the
entry's kind and width, with the bytes before (a read) or after (a write)
the step. An instruction outside the table that touches a volatile range,
on any outcome, has no step (`Ordinary` on `exec`), and so has any
instruction whose outcome is a fault after a touching access
(`NoVolTouch` on the fault rules). A component's entries at its symbols'
labels, which resolution erases when preempted, are dropped
(`Component.ownVols`). The tests are in VerifiedCC/Target/OpenVolTests.lean; each
mutant was run once while writing its rule. `Bounds.checkGlobal` refuses
an object with a volatile part, so that lowering, which lowers none yet
(volatile part (c)), stays total.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `m4vb-ordinary-touch` | Target/X64/Open | Ordinary: the overlap side condition dropped | VerifiedCC/Target/OpenVolTests `unlisted_touch_no_step` | not measured |
| `m4vb-ordinary-table` | Target/X64/Open | Ordinary: an instruction of the table may step silently | OpenVolTests `table_no_silent_step` | not measured |
| `m4vb-fault-touch` | Target/X64/Open | fault rules: NoVolTouch dropped | OpenVolTests `tagged_fault_after_access_no_step` | not measured |
| `m4vb-touches-edge` | Target/X64/Open | Touches: abutting counts as touching | OpenVolTests `touches_bytes` | not measured |
| `m4vb-touches-empty` | Target/X64/Open | Touches: an empty range touches | OpenVolTests `touches_bytes` | not measured |
| `m4vb-loadle-order` | Target/X64/Open | loadLE: big-endian | OpenVolTests `loadLE_bytes` | not measured |
| `m4vb-vol-entry` | Target/X64/Open | Step.vol: no entry of the table needed | OpenVolTests `vol_needs_entry` | not measured |
| `m4vb-vol-match` | Target/X64/Open | Step.vol: VolMatch dropped | OpenVolTests `vol_kind_mismatch_no_step` | not measured |
| `m4vb-volmatch-kind` | Target/X64/Open | VolMatch: a read matches a write's entry | OpenVolTests `vol_kind_mismatch_no_step` | not measured |
| `m4vb-volmatch-width` | Target/X64/Open | VolMatch: a write of any width matches | OpenVolTests `vol_width_mismatch_no_step` | not measured |
| `m4vb-vol-single` | Target/X64/Open | Step.vol: further accesses allowed | OpenVolTests `vol_two_accesses_no_step` | not measured |
| `m4vb-vol-value` | Target/X64/Open | Step.vol: a write's value read before the step | OpenVolTests `vol_write_event` | not measured |
| `m4vb-image-vol` | Target/X64/Open | image: an empty table | OpenVolTests `image_vol` | not measured |
| `m4vb-range-size` | Target/X64/Open | volRangesOf: no symbol size fallback | OpenVolTests `image_volRanges` | not measured |
| `m4vb-volsof-volatile` | Target/X64/Open | volsOf: every object volatile | OpenVolTests `iface_vols` | not measured |
| `m4vb-volsof-unused` | Target/X64/Open | volsOf: unused declarations kept | OpenVolTests `iface_vols` | not measured |
| `m4vb-link-foreign` | Target/X64/Link | link: foreign components' entries kept | OpenVolTests `link_vols_ours` | not measured |
| `m4vb-ownvols-symbol` | Target/X64/Link | ownVols: entries at symbols' labels kept | OpenVolTests `own_vols` | not measured |
| `m4vb-ownvols-label` | Target/X64/Link | ownVols: entries at no label of the component kept | OpenVolTests `own_vols` | not measured |
| `m4vb-component-vols` | Target/X64/Obj | component: the object's table dropped | OpenVolTests `component_vols` | not measured |
| `m4vb-outa-read` | Target/X64/Lift | OutA.readOk: a granted read not recorded | OpenVolTests `outA_records_read` | not measured |
| `m4vb-bounds-volatile` | Frontend/Bounds | checkGlobal: a volatile object not refused | tests/lean/IntakeTests `bounds_volatile_rejected` | not measured |
