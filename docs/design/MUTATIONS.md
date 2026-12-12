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
  definition changed; update the mutation).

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
| `x64-stackop` | X64 | `StackOp`: every other operation is a stack access | TargetTests `add_not_stackInstr` | Guard |
| `x64-onstack` | X64 | `OnStack`: any base register | Guard `load_guard_stuck` | TargetTests |
| `x64-call-explicit` | X64 | `ImplicitStackFault`: any fault of `call` | Guard `callMem_load_stuck` | none |
| `x64-ret-implicit` | X64 | `ImplicitStackFault`: no `ret` case (review 6) | Guard `ret32_load_guard` | none |
| `x64-pop-addr` | X64 | `ImplicitStackFault`: any fault of `pop` | TargetTests `popMem_store_not_stack` | none |
| `x64-push-addr` | X64 | `ImplicitStackFault`: any fault of `push` | TargetTests `pushMem_load_not_stack` | none |
| `x64-first-unmapped` | X64 | `FirstUnmappedInGuard`: earlier bytes need not be mapped | Guard `load_below_guard_stuck` | TargetTests |
| `x64-guard-lo` | X64 | `FirstUnmappedInGuard`: no lower bound `guardLo` | TargetTests `unmapped_below_guard` | CodegenProof/Steps |
| `x64-fault-kind` | X64 | `GuardFault`: every fault kind | TargetTests `only_unmapped_faults` | none |
| `x64-exec-hi` | X64 | `Image.perms`: exec bound `codeHi` dropped | TargetTests `exec_refuses_past_codeHi` | CodegenProof/Compile |
| `x64-exec-wrap` | X64 | `Image.perms`: exec span may wrap (`lower ≤ upper` dropped) | TargetTests `exec_refuses_wrap` | CodegenProof/Compile |

Seventh review, target side (`scripts/mutation-check.sh -j 4 --full` on
these four: 4/4 killed, 86 s; the whole list without `--full`: 23/23
killed, 80 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-callmem-stack` | X64 | `StackOp`: no memory forms of `call` and `jmp` | Guard `callRsp_load_guard` | TargetTests |
| `x64-jmpmem-stack` | X64 | `StackOp`: no memory form of `jmp` | TargetTests `jmpRsp_stackInstr` | none |
| `x64-extcall-slot` | X64 | `Step.extCall`: no mapped return slot needed (since review 8, the premise saving the return address is dropped, so it is also unconstrained) | TargetTests `extCall_needs_return_slot` | CodegenProof |
| `lift-one-choice` | Lift | `Out.undefined`: only the choice `from_hash 0` (with `Out.exists` and `Out.all_of` adjusted so `Lift.lean` builds) | TargetTests `undefined_all_choices` | CodegenProof/Wp, Target/Loaded |

Eighth review, source side (`scripts/mutation-check.sh -j 4 --full
mem-ptrwhole`: 1/1 killed, 53 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `mem-ptrwhole` | Mem | `Decode`: no `ptrWhole`; a whole pointer is reloaded through `ptrInts`, as a fresh integer-to-pointer cast | SemTests `held_reload_sub_only_ub` | Bridge/Access |

Eighth review, target side (`scripts/mutation-check.sh -j 4 --full
x64-extret-reload x64-extcall-slot`: 2/2 killed, 33 s; the whole list
without `--full`: 27/27 killed, 75 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-extret-reload` | X64 | `Step.extRet`: resume at the address the slot holds after the environment's accesses, not the one saved at the call (the semantics before review 8) | TargetTests `extRet_slot_rewritten` (and `extRet_resumes_saved`) | CodegenProof |

Ninth review, source side (`scripts/mutation-check.sh -j 4 --full
lang-call-indet lang-ret-indet`: 2/2 killed, 37 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lang-call-indet` | Lang | `Step.call`: no premise that the arguments are not `Val.Indet` (an uninitialised argument may be passed into the unit) | SemTests `call_undef_arg_only_ub` | Bridge/Proof, ConstPropProof |
| `lang-ret-indet` | Lang | `Step.ret`: no premise that the value is not `Val.Indet` (an indeterminate result may be returned into the unit) | SemTests `ret_mixed_only_ub` | Bridge/Proof, ConstPropProof |
Ninth review, target side (`scripts/mutation-check.sh --full
x64-extcall-above-top`: killed, 33 s; the whole list without `--full`:
29/29 killed, 76 s):

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `x64-extcall-above-top` | X64 | `Step.extCall`: drop `rsp + 8 ≤ top`, so a return slot above the stack over mapped data (a global) is accepted, and the free stack of the environment's return reaches above `top` (the semantics before review 9) | TargetTests `extCall_needs_stack_slot` | CodegenProof |


Tenth review, target side (`scripts/mutation-check.sh -j 4 --full
lift-read-unchecked lift-write-unchecked`: 2/2 killed, 10 s; the whole list
without `--full`: 33/33 killed, 81 s). The spike's
`Image.perms` grants every read and write, so before these tests nothing
checked that `Out` consults the read and write permissions; the tests use
permissions that refuse them. The "also rejected" files only fail to match
the changed arity of the mutated constructor in their proofs (as
`Lift.lean`'s own proofs would, adjusted by the mutation); no other proof
or test rejects the change of meaning.

| Mutation | File | Change | Killed by | Also rejected by |
|---|---|---|---|---|
| `lift-read-unchecked` | Lift | `Out.readOk`: no `P.read span` premise, so a refused read may also continue (with `Out.exists` and `Out.all_of` adjusted so `Lift.lean` builds) | TargetTests `read_refused` | CodegenProof/Wp, Target/Loaded (arity only) |
| `lift-write-unchecked` | Lift | `Out.writeOk`: no `P.write span` premise, so a refused write may also continue (with `Out.exists` and `Out.all_of` adjusted so `Lift.lean` builds) | TargetTests `write_refused` | CodegenProof/Wp, Target/Loaded (arity only) |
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
| `lang-scope-zero` | Lang | `MemOpUndefined` for `scope`: `0 < n ∧ ...` again, so a zero-size scope has no step (stuck, the semantics before review 10) | SemTests `scope_zero_only_ub` | Bridge/Proof, Progress |
| `lang-no-retout-ub` | Lang | `Step.retOutUB` removed: a value that cannot be converted for the environment is stuck, not UB | Progress `progress` | Bridge/Proof, ConstPropProof |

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
| `lift-exec-unchecked` | Lift | `Out.execOk`: no `P.exec span` premise, so a refused fetch may also continue (with `Out.exists` and `Out.all_of` adjusted so `Lift.lean` builds) | TargetTests `exec_refused` | CodegenProof/Wp, Target/Loaded (arity only) |
