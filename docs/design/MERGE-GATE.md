# Merging and the merge gate

How pull requests merge with each other and with main, and which checks a merge needs.

The measurements come from the merge-queue design note of 21 December 2026, which covered the 60 PRs merged up to #991. Their branches merged main 302 times. 69 of those merges stopped on a conflict, and 19 of the 69 included a statement-deps golden. One more merge, of a stacked parent's branch, also had a golden conflict. The 20 merges with golden conflicts are the replay set below.

## The goldens' merge driver

`tests/statement-deps/<S>.txt` lists the constants that the main statement `S` depends on, as `scripts/StatementDeps.lean` writes them (`scripts/statement-deps.sh`). The file has three header lines naming `S`, then the statement's own line, then one `NAME KIND FINGERPRINT MODULE` line per constant, sorted by name.

A pull request changes a constant's line in every golden that reaches it whenever it changes what the writer records for that constant: its kind, its fingerprint or its module. Two pull requests that change different constants often change neighbouring lines. The slice's checkers, for example, sort together (`checkAt`, `checkAttrs`, `checkBackCast`). git's text merge then stops on lines that do not conflict.

`scripts/golden_merge.py` is a git merge driver that merges the goldens per constant instead, keyed by `NAME`:

* A constant that only one side changed, added or removed is taken from that side.
* A constant changed alike on both sides is taken once.
* Some changes conflict on that constant's line alone:
  * a constant changed differently on both sides;
  * a change on one side against a removal on the other;
  * two different additions of the same name.

  The driver writes the conflict at the constant's sorted place, with the marker size git passes it, and git reports the file as conflicted.
* The statement's own line merges the same way.

Any input that is not exactly what the writer produces falls back to `git merge-file`, git's own text merge, with its status. If `git merge-file` refuses the input as binary, as it does a NUL byte near the start of a file, the driver leaves ours as it is and reports a conflict. The fallback cases include:

* an empty base, as in an add/add merge;
* text that is not UTF-8, or that holds a control character (C0, DEL or C1, U+0080 to U+009F);
* a header that is not the writer's for the statement line below it (the header spells the statement as its list does, so «» quotes may differ), or that differs between the three versions;
* a kind the writer does not emit, `theorem` among them, since the writer skips theorems;
* an extra or doubled space;
* rows out of order;
* a name listed twice, or a constant named as the statement.

`.gitattributes` sends the goldens (`tests/statement-deps/*.txt`) to the driver. `elided.txt` is hand-written and still merges as text. The same file marks the root import lists `VerifiedCC.lean` and `TrackerTheorems.lean` as `merge=union`, so concurrent additions of `import` lines keep both. A removal can come back under union. If its module is gone, the build fails on it. If the module is still there, the import comes back silently, so a PR that removes an import from either root should check after merging that it is still gone. The specification's root, `VerifiedCCSpec.lean`, keeps the default merge.

**The driver is advisory.** A golden is what `StatementDeps.lean` prints for the merged tree, which need not be the union of two diffs. A fingerprint, module column or statement line can differ, and so can the set of constants. For example, main may drop one path to a constant while a PR adds another path to it. Main's golden then shows the constant's removal. The PR's golden diff does not mention the constant at all, because the PR already reached it through the old path. The driver takes main's removal, but the merged tree still reaches the constant.

So when the merge gate requires statement-deps, it regenerates the goldens on the merged tree (`scripts/statement-deps.sh --update`):

* If the regenerated files equal the driver's result, the golden change is the union of two reviewed diffs.
* If they differ, the regenerated listing needs review like any other golden change.

The driver never replaces that check. It saves hand resolution of independent line changes and narrows the remaining conflicts to the lines of the constants both sides changed.

Replaying the 20 merges with golden conflicts:

* 9 resolve with no conflict in their goldens.
* The other 11 have constants that both sides changed differently, which are real conflicts. Examples are hub definitions such as `Slice.checkAt` and `Slice.checkNode`, renumbered `match_N` auxiliaries, and the `C.Step` rules of one feature chain.
* For those 11, the driver leaves conflicts on those constants' lines only.

### Setting it up

git reads merge drivers from its config, not from the repository. Run this once per clone; worktrees share their clone's config:

    git config merge.stmtdeps.name 'statement-deps goldens, merged per constant'
    git config merge.stmtdeps.driver 'python3 -I scripts/golden_merge.py %O %A %B %L'

git runs the driver from the top of the worktree being merged, so the relative path names that worktree's copy of the script. Without the config, git merges the goldens as plain text, as before.

The driver's self-test, `python3 -I scripts/golden_merge.py --selftest`, runs in `tests/run.sh`'s `scripts` area. It covers:

* the per-constant cases above, with exact results;
* each fallback case, against `git merge-file`'s exact status and result, except a NUL byte near the start of a file, which `git merge-file` refuses as binary, so the driver must leave ours as it is with status 1;
* a result that cannot be written, on both paths, leaving ours as it is with status 1;
* merging every golden on the tree with itself, which must give it back byte for byte. A golden the driver parses is merged per constant, which shows that its order is the tool's. One it does not parse (the writer can emit a control character in a «» name, or an unquoted name with a space such as `#two words`) goes through the driver and must take the fallback;
* that `.gitattributes` routes the golden of every name in `scripts/main-theorems.txt` and `scripts/main-statements.txt` to the driver, sends `elided.txt` back to the text merge, and leaves nearby paths and the specification's root alone;
* clean and conflicting merges through git itself, in a scratch repository with the configuration above.
