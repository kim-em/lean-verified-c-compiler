# Merging and the merge gate

How pull requests merge with each other and with main, and which checks a merge needs. The measurements behind this are in the merge-queue design note (21 Dec 2026). Over 60 merged PRs, 69 of 302 merges of main into a PR branch stopped on a conflict, and 19 of those included a statement-deps golden.

## The goldens' merge driver

`tests/statement-deps/<NAME>.txt` lists the constants a main statement depends on, one `NAME KIND FINGERPRINT MODULE` line each, sorted by name (`scripts/statement-deps.sh`, `scripts/StatementDeps.lean`). A pull request that changes a specification definition changes that definition's line in every golden that reaches it. Two pull requests that change different definitions often change neighbouring lines: the slice's checkers, for example, sort together (`checkAt`, `checkAttrs`, `checkBackCast`). git's text merge then stops on lines that do not conflict.

`scripts/golden_merge.py` is a git merge driver that merges the goldens per constant instead, keyed by `NAME`:

* A constant changed, added or removed on one side only is taken from that side.
* A constant changed alike on both sides is taken once.
* A constant changed differently on both sides is a conflict on that line alone. The driver writes the line between conflict markers at its sorted place, and git reports the file as conflicted.
* The statement's own line merges the same way. The header must be unchanged on at least one side.
* Any input that does not parse as a golden falls back to `git merge-file`, git's own text merge. That covers a malformed line, a missing statement line, a repeated name, or a header changed on both sides.

`.gitattributes` sends `tests/statement-deps/VerifiedCC.*.txt` to the driver. `elided.txt` is hand-written and still merges as text. The same file marks the root import lists `VerifiedCC.lean` and `TrackerTheorems.lean` as `merge=union`, so concurrent additions of `import` lines keep both. A removal can come back under union. If the module is gone, the build fails on it. The specification's root, `VerifiedCCSpec.lean`, keeps the default merge.

**The driver is advisory.** A golden is what `StatementDeps.lean` prints for the merged tree, not the union of two diffs. For example, main may drop the only reference to a constant while a PR adds another path to it, and neither side's golden diff says so. So when the merge gate requires statement-deps, it regenerates the goldens on the merged tree (`scripts/statement-deps.sh --update`):

* If the regenerated files equal the driver's result, the golden change is the union of two reviewed diffs.
* If they differ, the merge changed what a statement depends on, and the difference is shown for review like any other golden change.

The driver never replaces that check. It only removes the hand-resolution step.

Replaying the 20 historical merges whose goldens conflicted under git's text merge:

* 9 resolve with no conflict.
* The other 11 have constants changed differently on both sides, which are real conflicts: hub definitions such as `Slice.checkAt` and `Slice.checkNode`, and renumbered `match_N` auxiliaries.
* In those 11, the driver reduces each golden's conflict to the lines of those constants.

### Setting it up

git reads merge drivers from its config, not from the repository. Run this once per clone; worktrees share their clone's config:

    git config merge.stmtdeps.name 'statement-deps goldens, merged per constant'
    git config merge.stmtdeps.driver 'python3 -I scripts/golden_merge.py %O %A %B'

git runs the driver from the top of the worktree being merged, so the relative path names that worktree's copy of the script. Without the config, git merges the goldens as plain text, as before.

The driver's self-test, `python3 -I scripts/golden_merge.py --selftest`, runs in `tests/run.sh`'s `scripts` area. It covers:

* the planted cases above;
* reading every golden on the tree back to itself byte for byte, which shows that its order is the tool's;
* that `.gitattributes` routes each golden the theorem lists name, and only those.
