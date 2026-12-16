"""Mutation checks of the trusted code's regression tests (PLAN.md,
*Validation*: mutation testing of the semantics and the target lifting).

Each mutation is a small textual change to a definition of trusted code
(`trusted`: the specification, `VerifiedCCSpec/`, with the pinned
frontend, and the linked-image check; docs/design/MUTATIONS.md, *Scope*),
paired with the regression test that must reject it. For each mutation the script copies the repository
(its tracked and untracked-but-not-ignored files, and `.lake`) to a
scratch directory, applies the change there, runs `lake build` of the
test's module, and reports

* `KILLED`   the build fails with an error inside the named test;
* `ELSEWHERE` the build fails, but not in the named test (a proof or
  another declaration rejects the mutant first, so the named test is
  either not reached or still passes);
* `SURVIVED` the build succeeds;
* `NOPATCH`  the text to replace does not occur exactly once (the
  definition has changed; update the mutation);
* `COPYFAIL` the scratch copy could not be made of private files (see
  copy_private);
* `NOSPAN`   the named test's span cannot be determined (see decl_span;
  normally refused as a setup error before the mutants run).

The copies never share files with the working tree or each other:
symlinks (e.g. a `.lake/build` pointing at a shared cache) are copied
through as real files, so no mutant's build writes outside its scratch
directory; a dangling or cyclic symlink is refused (exit 2).

A test's span (decl_span) runs from its declaration to the next line that
starts a top-level command: any non-continuation line in column 0, or an
indented line starting with a command-only keyword (Lean ignores
indentation between commands). A named test that is missing, declared
twice, or whose span contains an indented line that may or may not start
a command (`open`, `set_option`, `/--`, `@[`, a modifier, `#`) is a setup
error (exit 2) before any mutant is built.

Only `KILLED` passes. With `--full`, the script then also runs a full
`lake build` of the mutant and lists the other files (proofs, other
tests) with errors, so that one sees what else rejects it. The working
tree is never modified. Before the
mutations, the unmutated copy must build every test module (`BASELINE`).

With `--shard I/N` only the mutations whose index in the list is I-1
modulo N run (or are listed), so N jobs together run the list once
(.github/workflows/mutation-weekly.yml).

Usage: python3 -I scripts/mutation_check.py [-j N] [--full] [--keep] [--list] [--shard I/N] [ID...]
(see scripts/mutation-check.sh). The mutations are documented in
docs/design/MUTATIONS.md.
"""
import fcntl
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# The trusted code the mutations may change (docs/design/MUTATIONS.md,
# *Scope*): the specification, the pinned frontend it includes, and the
# linked-image check (docs/TRUST.md, *Trusted tooling outside the
# specification*). scripts/mutation_trim.py deletes the mutations of any
# other file; tests/mutation_check_test.py checks that none is listed.
TRUSTED_DIRS = ("VerifiedCCSpec/", ".lake/packages/CFrontend/")
TRUSTED_FILES = frozenset((
    "VerifiedCC/Target/ImageCheck.lean",
    "VerifiedCC/Target/ImageUnits.lean",
    "VerifiedCC/Target/LinkCheck.lean",
    "VerifiedCC/Target/Elf.lean",
    "VerifiedCC/Target/Disasm.lean",
))


def trusted(path):
    """Whether PATH is trusted code a mutation may change: under a trusted
    directory, or one of the trusted files (by exact path: a test file
    beside them, e.g. ImageTests.lean, is not trusted). PATH must be
    normalised (no `..`, `.` or doubled `/`)."""
    if os.path.isabs(path) or os.path.normpath(path) != path:
        return False  # `VerifiedCCSpec/../Driver/X.lean` is not under VerifiedCCSpec/
    return path.startswith(TRUSTED_DIRS) or path in TRUSTED_FILES

MEM = "VerifiedCCSpec/Spike/Mem.lean"
LANG = "VerifiedCCSpec/Spike/Lang.lean"
X64 = "VerifiedCCSpec/Target/X64/Machine.lean"
SEMTESTS = "VerifiedCC/Spike/SemTests.lean"
GUARD = "VerifiedCC/Spike/CodegenProof/Guard.lean"
TGTTESTS = "VerifiedCC/Spike/TargetTests.lean"

# Each mutation: an identifier, what it breaks, the file, the hunks
# (old, new) replaced (each `old` must occur exactly once), and the test
# (file, declaration) that must reject it. Patterns are short and
# distinctive so that unrelated edits to the files do not disturb them.
MUTATIONS = [
    dict(id="mem-align",
         what="placement: blocks need no alignment (blockAlign 8 -> 1)",
         file=MEM,
         hunks=[("def blockAlign : Nat := 8", "def blockAlign : Nat := 1")],
         test=(SEMTESTS, "one_byte_no_alias")),
    dict(id="mem-nowrap",
         what="placement: a block may run past the end of the address space",
         file=MEM,
         hunks=[("pl b + blk.size < 2 ^ 64", "pl b + blk.size < 2 ^ 65"),
                ("a + blk.size < 2 ^ 64 ∧", "a + blk.size < 2 ^ 65 ∧")],
         test=(SEMTESTS, "huge_unplaceable")),
    dict(id="mem-nonzero",
         what="placement: a block may be at address 0",
         file=MEM,
         hunks=[("0 < pl b ∧", "0 ≤ pl b ∧"), ("0 < a ∧ a + blk.size", "0 ≤ a ∧ a + blk.size")],
         test=(SEMTESTS, "no_block_at_zero")),
    dict(id="mem-lifetime",
         what="placement: a dead block constrains no block, even one alive with it",
         file=MEM,
         hunks=[("  | some d => b₁.born < d", "  | some d => b₁.born < d ∧ False")],
         test=(SEMTESTS, "dead_block_constrains")),
    dict(id="mem-constraints",
         what="placement: recorded comparisons do not constrain it",
         file=MEM,
         hunks=[("∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq",
                 "∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq ∨ True")],
         test=(SEMTESTS, "observed_eq_constrains")),
    dict(id="mem-observe",
         what="observe: a comparison's outcome is not recorded",
         file=MEM,
         hunks=[("{ m with constraints := ⟨p, q, r⟩ :: m.constraints }",
                 "{ m with constraints := m.constraints }")],
         test=(SEMTESTS, "observed_eq_constrains")),
    dict(id="lang-scope",
         what="Step.scope: no placement premise (an unplaceable object is allocated)",
         file=LANG,
         hunks=[("0 < n → (∃ pl, Mem.Consistent (m.alloc n).1 pl) →\n      Step (.run (.scope",
                 "0 < n → (∃ pl, Mem.Consistent (m.alloc n).1 pl) ∨ True →\n      Step (.run (.scope")],
         test=(SEMTESTS, "huge_scope_only_ub")),
    dict(id="lang-readok",
         what="ReadOK: an environment read need not see the source's byte",
         file=LANG,
         hunks=[("(intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none) ∧",
                 "(intByte m₁ (blk.contents (a - base)) = some v ∨ intByte m₁ (blk.contents (a - base)) = none ∨ True) ∧")],
         test=(SEMTESTS, "env_read_sees_byte")),
    dict(id="mem-commit",
         what="commit: the pick of an ambiguous pointer is not recorded",
         file=MEM,
         hunks=[("{ m with ambChoice := fun j => if j = i then some second else m.ambChoice j } else m",
                 "{ m with ambChoice := fun j => m.ambChoice j } else m")],
         test=(SEMTESTS, "amb_copy_sub_only_ub")),
    dict(id="mem-bumpamb",
         what="bumpAmb: casts do not get fresh ambiguity identifiers",
         file=MEM,
         hunks=[("{ m with ambNext := m.ambNext + 1 }",
                 "{ m with ambNext := m.ambNext }")],
         test=(SEMTESTS, "amb_recast_sub")),
    dict(id="lang-ret-order",
         what="Step.retTop: the activation's objects die before the value is converted",
         file=LANG,
         hunks=[("ToAbi m [v] m₁ [i] → Step (.run (.ret e) k env stk m) none (.ret (.int i) stk (freeAll m₁ k.scopes))",
                 "ToAbi (freeAll m k.scopes) [v] m₁ [i] → Step (.run (.ret e) k env stk m) none (.ret (.int i) stk m₁)")],
         test=(SEMTESTS, "ret_local_top")),
    dict(id="x64-stackop",
         what="StackOp: operations that access memory away from their operands (movs, stos) "
              "count as stack accesses (non-stack guard faults allowed; review 15)",
         file=X64,
         hunks=[("  | some as => (Operation.ImplicitStack op ∨ as ≠ []) ∧ ∀ a ∈ as, OnStack a\n  | none => False",
                 "  | some as => (Operation.ImplicitStack op ∨ as ≠ []) ∧ ∀ a ∈ as, OnStack a\n  | none => True")],
         test=(TGTTESTS, "nonOperand_not_stackInstr")),
    dict(id="x64-onstack",
         what="OnStack: any base register is the stack (mov rax, [rbx] faults allowed)",
         file=X64,
         hunks=[(":= a.base = some (.reg .rsp) ∧ a.seg = none\n", ":= a.base ≠ none ∧ a.seg = none\n")],
         test=(GUARD, "load_guard_stuck")),
    dict(id="tgt-onstack-seg",
         what="OnStack: an fs:/gs: override is ignored, so [fs:rsp] counts as the stack (Kraken b20d114 "
              "added segment overrides)",
         file=X64,
         hunks=[(":= a.base = some (.reg .rsp) ∧ a.seg = none\n", ":= a.base = some (.reg .rsp)\n")],
         test=(TGTTESTS, "b20d114_stackInstr")),
    dict(id="tgt-bt-offset",
         what="Operation.offsetReg: bt [m], r has no word offset, so it counts as accessing m itself",
         file=X64,
         hunks=[("  | .bt (.mem _) (.regOrMem (.reg x)) | .bts (.mem _) (.regOrMem (.reg x))\n",
                 "  | .bts (.mem _) (.regOrMem (.reg x))\n")],
         test=(TGTTESTS, "b20d114_stackInstr")),
    dict(id="x64-call-explicit",
         what="ImplicitStackFault: any fault of call counts (the load of [rax] too)",
         file=X64,
         hunks=[("| .regular _ _ (.call _ _) _, .noWrite span => span.lower.val = (rsp.toBitVec - 8).toNat",
                 "| .regular _ _ (.call _ _) _, _ => True")],
         test=(GUARD, "callMem_load_stuck")),
    dict(id="x64-ret-implicit",
         what="ImplicitStackFault: no ret case (review 6)",
         file=X64,
         hunks=[("  | .regular _ _ .ret _, .noRead span => span.lower.val = rsp.toNat\n", "")],
         test=(GUARD, "ret32_load_guard")),
    dict(id="x64-pop-addr",
         what="ImplicitStackFault: any pop fault counts (the store of pop [m] too)",
         file=X64,
         hunks=[("| .regular _ _ (.pop _) _, .noRead span => span.lower.val = rsp.toNat",
                 "| .regular _ _ (.pop _) _, _ => True")],
         test=(TGTTESTS, "popMem_store_not_stack")),
    dict(id="x64-push-addr",
         what="ImplicitStackFault: any push fault counts (the load of push [m] too)",
         file=X64,
         hunks=[("| .regular _ w (.push _) _, .noWrite span => span.lower.val = (rsp.toBitVec - w.bytesv).toNat",
                 "| .regular _ _ (.push _) _, _ => True")],
         test=(TGTTESTS, "pushMem_load_not_stack")),
    dict(id="x64-first-unmapped",
         what="GuardFault: any unmapped byte of the access in the guard, not the first",
         file=X64,
         hunks=[("(∀ b, span.lower.val ≤ b → b < a → (byte m b).isSome)",
                 "(∀ b, span.lower.val ≤ b → b < span.lower.val → (byte m b).isSome)")],
         test=(GUARD, "load_below_guard_stuck")),
    dict(id="x64-guard-lo",
         what="GuardFault: no lower bound (an unmapped byte below the guard counts)",
         file=X64,
         hunks=[("I.guardLo ≤ a ∧ a < I.stackLo", "0 ≤ a ∧ a < I.stackLo")],
         test=(TGTTESTS, "unmapped_below_guard")),
    dict(id="x64-fault-kind",
         what="GuardFault: every fault kind is permitted (not only refused reads and writes)",
         file=X64,
         hunks=[("FirstUnmappedInGuard I m span ∧ I.SpanWritable span\n  | _ => False",
                 "FirstUnmappedInGuard I m span ∧ I.SpanWritable span\n  | _ => True")],
         test=(TGTTESTS, "only_unmapped_faults")),
    dict(id="x64-exec-hi",
         what="Image.canExec: no upper bound on executable spans",
         file=X64,
         hunks=[("span.upper.toBitVec.toNat ≤ I.codeHi", "span.upper.toBitVec.toNat < 2 ^ 64")],
         test=(TGTTESTS, "exec_refuses_past_codeHi")),
    dict(id="x64-exec-wrap",
         what="Image.canExec: an executable span may wrap around the address space",
         file=X64,
         hunks=[("span.lower.toBitVec.toNat ≤ span.upper.toBitVec.toNat ∧",
                 "0 ≤ span.upper.toBitVec.toNat ∧")],
         test=(TGTTESTS, "exec_refuses_wrap")),
]

# --- Seventh review, target side (kept in a block of its own) ---
LIFT = "VerifiedCCSpec/Target/X64/Lift.lean"
MUTATIONS += [
    dict(id="x64-callmem-stack",
         what="StackOp: no memory forms of call/jmp (call [rsp - 8] into the guard stuck; review 7)",
         file=X64,
         hunks=[("  | .call t _ => some (RelRegOrMem.addrs t)\n  | .jmp t _ => some (RelRegOrMem.addrs t)\n",
                 "  | .call t _ => if RelRegOrMem.addrs t = [] then some [] else none\n  | .jmp _ _ => some []\n")],
         test=(GUARD, "callRsp_load_guard")),
    dict(id="x64-jmpmem-stack",
         what="StackOp: no memory form of jmp (jmp [rsp + 8] not a stack access; review 7)",
         file=X64,
         hunks=[("  | .jmp t _ => some (RelRegOrMem.addrs t)\n", "  | .jmp _ _ => some []\n")],
         test=(TGTTESTS, "jmpRsp_stackInstr")),
    dict(id="x64-extcall-slot",
         what="Step.extCall: no mapped return slot needed; the premise saving the return "
              "address becomes `True`, keeping the constructor's arity (reviews 7, 12)",
         file=X64,
         hunks=[("      load64 s.data.dmem s.data.regs.rsp.toNat = some ra →\n", "      True →\n")],
         test=(TGTTESTS, "extCall_needs_return_slot")),
    dict(id="lift-one-choice",
         what="Out.undefined: only the choice from_hash 0, not every choice (review 7)",
         file=LIFT,
         hunks=[("Out P (ret a) o → Out P (.undefined ret) o",
                 "Out P (ret (NondetSupportingType.from_hash 0)) o → Out P (.undefined ret) o"),
                ("⟨o, .undefined ret _ h⟩", "⟨o, .undefined ret (NondetSupportingType.from_hash 0) h⟩"),
                ("exact he a)", "exact he _)"),
                # OutA alike, so that Out.outA and OutA.out still elaborate
                # (Codex round 6 on PR #142).
                ("OutA P (ret a) o accs → OutA P (.undefined ret) o accs",
                 "OutA P (ret (NondetSupportingType.from_hash 0)) o accs → OutA P (.undefined ret) o accs")],
         test=(TGTTESTS, "undefined_all_choices")),
]

# --- Eighth review, source side ---
MUTATIONS += [
    dict(id="mem-ptrwhole",
         what="Decode: a whole pointer may also be reloaded as a fresh integer-to-pointer cast "
              "(review 8; since review 12 `ptrWhole` is kept and the premise of `ptrInts` "
              "weakened in place, keeping the arity)",
         file=MEM,
         hunks=[("| ptrInts {bs m' ints p} : wholePtr bs = none → RevealFrags",
                 "| ptrInts {bs m' ints p} : (wholePtr bs = none ∨ True) → RevealFrags")],
         test=(SEMTESTS, "held_reload_sub_only_ub")),
]

# --- Eighth review, target side ---
MUTATIONS += [
    dict(id="x64-extret-reload",
         what="Step.extRet: resume at the address in the slot after the environment's writes, "
              "not the one saved at the call (review 8)",
         file=X64,
         # Since review 22 extRet has no slot premise: the mutant resumes at the
         # slot's value when the slot is mapped (same binders and premises).
         hunks=[("        (.run ⟨d', Int64.ofBitVec ra⟩ ctl)",
                 "        (.run ⟨d', Int64.ofBitVec ((load64 m' sv.rsp.toNat).getD ra)⟩ ctl)")],
         test=(TGTTESTS, "extRet_resumes_saved")),
]

# --- Ninth review, source side ---
MUTATIONS += [
    dict(id="lang-call-indet",
         what="Step.call: an indeterminate argument may be passed into the unit (review 9; "
              "the premise is weakened to `∀ v ∈ vs, True`, keeping the arity, review 12)",
         file=LANG,
         hunks=[("      vs.length = fn.params.length → (∀ v ∈ vs, ¬ v.Indet) →\n",
                 "      vs.length = fn.params.length → (∀ v ∈ vs, True) →\n")],
         test=(SEMTESTS, "call_undef_arg_only_ub")),
    dict(id="lang-ret-indet",
         what="Step.ret: an indeterminate result may be returned into the unit (review 9; "
              "the premise is weakened to `True`, keeping the arity, review 12)",
         file=LANG,
         hunks=[("      ¬ v.Indet → Step (.run (.ret e) k env stk m) none (.ret v stk (freeAll m k.scopes))",
                 "      True → Step (.run (.ret e) k env stk m) none (.ret v stk (freeAll m k.scopes))")],
         test=(SEMTESTS, "ret_mixed_only_ub")),
]

# --- Ninth review, target side ---
MUTATIONS += [
    dict(id="x64-extcall-above-top",
         what="Step.extCall: accept a return slot above `top` (mapped data), so the free stack "
              "of the environment's return reaches above the stack; the premise becomes `True`, "
              "keeping the constructor's arity (reviews 9, 12)",
         file=X64,
         hunks=[("      I.stackLo ≤ s.data.regs.rsp.toNat → s.data.regs.rsp.toNat + 8 ≤ I.top →\n",
                 "      I.stackLo ≤ s.data.regs.rsp.toNat → True →\n")],
         test=(TGTTESTS, "extCall_needs_stack_slot")),
]

# --- Tenth review, target side ---
MUTATIONS += [
    dict(id="lift-read-unchecked",
         what="Out.readOk: the read permission premise becomes `True`, so a refused read may "
              "still continue (arity kept; Out.exists passes `trivial`) (reviews 10, 12)",
         file=LIFT,
         hunks=[("| readOk {span ok o} : P.read span → Out P (ok ()) o →",
                 "| readOk {span ok o} : True → Out P (ok ()) o →"),
                ("exact ⟨o, .readOk h ho⟩", "exact ⟨o, .readOk trivial ho⟩"),
                # OutA (milestone 4, volatile part (b)) is mutated alike, so that
                # Out.outA and OutA.out still elaborate (Codex round 6 on PR #142).
                ("| readOk {span ok o accs} : P.read span → OutA P (ok ()) o accs →",
                 "| readOk {span ok o accs} : True → OutA P (ok ()) o accs →")],
         test=(TGTTESTS, "read_refused")),
    dict(id="lift-write-unchecked",
         what="Out.writeOk: the write permission premise becomes `True`, so a refused write may "
              "still continue (arity kept; Out.exists passes `trivial`) (reviews 10, 12)",
         file=LIFT,
         hunks=[("| writeOk {span ok o} : P.write span → Out P (ok ()) o →",
                 "| writeOk {span ok o} : True → Out P (ok ()) o →"),
                ("exact ⟨o, .writeOk h ho⟩", "exact ⟨o, .writeOk trivial ho⟩"),
                # OutA (milestone 4, volatile part (b)) is mutated alike, so that
                # Out.outA and OutA.out still elaborate (Codex round 6 on PR #142).
                ("| writeOk {span ok o accs} : P.write span → OutA P (ok ()) o accs →",
                 "| writeOk {span ok o accs} : True → OutA P (ok ()) o accs →")],
         test=(TGTTESTS, "write_refused")),
]

# --- Tenth review, source side ---
PROGRESS = "VerifiedCC/Spike/Progress.lean"
MUTATIONS += [
    dict(id="lang-ptrcond-ub",
         what="Mem.ptrTruth: branching on a pointer to a live object is undefined (review 10)",
         file=LANG,
         hunks=[("  | .blk b _ => if m.aliveB b then some true else none\n", "  | .blk b _ => none\n")],
         test=(SEMTESTS, "ite_live_ptr_only_true")),
    dict(id="lang-ptrcond-dangling",
         what="Mem.ptrTruth: a pointer to a dead object is true, not undefined (review 10)",
         file=LANG,
         hunks=[("  | .blk b _ => if m.aliveB b then some true else none\n", "  | .blk b _ => some true\n")],
         test=(SEMTESTS, "loop_dangling_ptr_only_ub")),
    dict(id="lang-ptrcond-null",
         what="Mem.ptrTruth: the null pointer is true (review 10)",
         file=LANG,
         hunks=[("  | .addr a => some (a != 0)", "  | .addr a => some true")],
         test=(SEMTESTS, "ite_null_only_false")),
    dict(id="lang-scope-zero",
         what="MemOpUndefined: a zero-size scope is not UB, so it is stuck (review 10; "
              "since review 12 the disjunct `n = 0` becomes `n = 0 ∧ False`, keeping the shape)",
         file=LANG,
         hunks=[("  | .scope _ n _, _, m => n = 0 ∨ ¬ ∃ pl", "  | .scope _ n _, _, m => (n = 0 ∧ False) ∨ ¬ ∃ pl")],
         test=(SEMTESTS, "scope_zero_only_ub")),
    dict(id="lang-no-retout-ub",
         what="Step.retOutUB disabled (premise `∧ False`, keeping the arity; review 12): a value "
              "that cannot be handed to the environment is stuck, not UB (review 10: caught by "
              "source progress)",
         file=LANG,
         hunks=[("      (¬ ∃ m₁ i, ToAbi m [v] m₁ [i]) → Step (.ret v stk m) none .wrong\n",
                 "      (¬ ∃ m₁ i, ToAbi m [v] m₁ [i]) ∧ False → Step (.ret v stk m) none .wrong\n")],
         test=(PROGRESS, "progress")),
]

# --- Eleventh review, target side ---
MUTATIONS += [
    dict(id="tgt-fetch-wrapped",
         what="Fetch: a directive's extent is computed modulo 2^64, so a NOP of size 2^64 "
              "passes and Step.exec takes Kraken's self-loop (review 11)",
         file=X64,
         hunks=[("pc.toBitVec.toNat + d.size ≤ I.codeHi",
                 "(pc + Int64.ofNat d.size).toBitVec.toNat ≤ I.codeHi")],
         test=(TGTTESTS, "wrapNop_no_step")),
    dict(id="lift-exec-unchecked",
         what="Out.execOk: the exec permission premise becomes `True`, so a refused fetch may "
              "still continue (arity kept; Out.exists passes `trivial`) (reviews 11, 12)",
         file=LIFT,
         hunks=[("| execOk {span ok o} : P.exec span → Out P (ok ()) o →",
                 "| execOk {span ok o} : True → Out P (ok ()) o →"),
                ("exact ⟨o, .execOk h ho⟩", "exact ⟨o, .execOk trivial ho⟩"),
                # OutA (milestone 4, volatile part (b)) is mutated alike, so that
                # Out.outA and OutA.out still elaborate (Codex round 6 on PR #142).
                ("| execOk {span ok o accs} : P.exec span → OutA P (ok ()) o accs →",
                 "| execOk {span ok o accs} : True → OutA P (ok ()) o accs →")],
         test=(TGTTESTS, "exec_refused")),
]

# --- Twelfth review, target side ---
MUTATIONS += [
    dict(id="tgt-fetch-instr-unsized",
         what="Fetch: an instruction at pc need not be sized (only some directive there), so a "
              "zero-size jmp before a sized NOP is fetched and Step.exec takes Kraken's "
              "self-loop (review 12)",
         file=X64,
         hunks=[("∀ i, d.directive = .instr i → 0 < d.size) ∧",
                 "∀ i, d.directive = .instr i → True) ∧")],
         test=(TGTTESTS, "jmp0_no_step")),
]

# --- Thirteenth review, target side ---
MUTATIONS += [
    dict(id="tgt-fetch-any-sized",
         what="Fetch: the sized directive at pc need not be an instruction, so a one-byte "
              "label before a NOP is fetched and Step.exec steps silently from the label to "
              "the NOP (review 13)",
         file=X64,
         hunks=[("(∃ i, d.directive = .instr i) ∧ 0 < d.size) ∧",
                 "True ∧ 0 < d.size) ∧")],
         test=(TGTTESTS, "sizedLabel_no_step")),
]

# --- Fourteenth review, target side ---
MUTATIONS += [
    dict(id="tgt-read-granted",
         what="Image.perms: every read is granted, whatever the mapping (`read _ := True`, keeping "
              "the field), so a load from the guard goes on to Kraken's unmapped-load fault (review 14)",
         file=X64,
         hunks=[("  read := SpanMapped m\n", "  read _ := True\n")],
         test=(TGTTESTS, "guardRead_denied")),
    dict(id="tgt-read-granted-code",
         what="Image.perms: every read is granted, so a read of the code is no longer refused "
              "(the same change as tgt-read-granted; review 14)",
         file=X64,
         hunks=[("  read := SpanMapped m\n", "  read _ := True\n")],
         test=(TGTTESTS, "codeRead_denied")),
    dict(id="tgt-write-granted",
         what="Image.perms: every write is granted, whatever the mapping (`write _ := True`), so a "
              "push into the guard ends in Kraken's unmapped-store fault, which is no guard fault: "
              "stack exhaustion is no longer witnessed (review 14)",
         file=X64,
         hunks=[("  write := fun span => SpanMapped m span ∧ I.SpanWritable span\n", "  write _ := True\n")],
         test=(TGTTESTS, "pushGuard_faults")),
]

# --- Fifteenth review, target side ---
MUTATIONS += [
    dict(id="tgt-movzx-stack",
         what="Operation.memOperands: movzx accesses memory away from its operands (`none`), so "
              "movzx rax, byte [rsp - 8] into the guard is stuck instead of faulting (review 15)",
         file=X64,
         hunks=[("  | .movzx d m => some (RegOrMem.addrs d ++ RegOrMem.addrs m)\n", "  | .movzx _ _ => none\n")],
         test=(TGTTESTS, "movzxGuard_faults")),
    dict(id="tgt-arith-stack",
         what="Operation.memOperands: the two-operand arithmetic and logic operations (add, adc, "
              "sub, sbb, and, or, xor) access memory away from their operands (`none`), so "
              "add [rsp - 8], rax into the guard is stuck (review 15)",
         file=X64,
         hunks=[("  | .add d o | .adc d o | .sub d o | .sbb d o | .and d o | .or d o | .xor d o =>\n"
                 "      some (RegOrMem.addrs d ++ Operand.addrs o)\n",
                 "  | .add _ _ | .adc _ _ | .sub _ _ | .sbb _ _ | .and _ _ | .or _ _ | .xor _ _ =>\n"
                 "      none\n")],
         test=(TGTTESTS, "addGuard_faults")),
    dict(id="tgt-onstack-movzx",
         what="OnStack: any base register is the stack, so movzx rax, byte [rbx] with rbx in the "
              "guard faults instead of being stuck (review 15)",
         file=X64,
         hunks=[(":= a.base = some (.reg .rsp) ∧ a.seg = none\n", ":= a.base ≠ none ∧ a.seg = none\n")],
         test=(TGTTESTS, "movzxRbx_stuck")),
    dict(id="tgt-btc-stack",
         what="Operation.offsetReg: btc [m], r has no word-offset register, so it counts as "
              "accessing m itself, a stack access whatever r (review 15; since review 18 the "
              "word offset is in Operation.offsetReg, not a none in Operation.memOperands)",
         file=X64,
         hunks=[(") | .btc (.mem _) (.regOrMem (.reg x)) => some x\n",
                 ") => some x\n  | .btc (.mem _) (.regOrMem (.reg _)) => none\n")],
         test=(TGTTESTS, "nonOperand_not_stackInstr")),
    dict(id="tgt-lea-stack",
         what="Operation.memOperands: lea and prefetch access the memory at their address, so "
              "lea rax, [rsp] counts as a stack access (review 15)",
         file=X64,
         hunks=[("  | .lea _ _ | .prefetch _ _ => some []\n", "  | .lea _ a | .prefetch _ a => some [a]\n")],
         test=(TGTTESTS, "nonOperand_not_stackInstr")),
]

# --- Sixteenth review, target side ---
MUTATIONS += [
    dict(id="tgt-narrow-stack",
         what="StackAddr: only the 64-bit address size keeps the stack address, so "
              "movzx rax, byte [esp - 8] with rsp at stackLo is stuck instead of faulting (review 16)",
         file=X64,
         hunks=[("  opAddrOff I aw a r p off = opAddr I .W64 { a with idx := none } r p\n",
                 "  opAddrOff I aw a r p off = opAddr I .W64 { a with idx := none } r p ∧ aw = .W64\n")],
         test=(TGTTESTS, "movzxEspGuard_faults")),
    dict(id="tgt-narrow-trunc",
         what="StackAddr: the address is ignored, so movzx rax, byte [esp - 8] whose truncated "
              "address is in the guard but whose full rsp - 8 is elsewhere faults (review 16)",
         file=X64,
         hunks=[("  opAddrOff I aw a r p off = opAddr I .W64 { a with idx := none } r p\n", "  aw = aw\n")],
         test=(TGTTESTS, "movzxEspMoved_stuck")),
    dict(id="tgt-pop-regs",
         what="Operation.accessRegs: pop addresses its destination with rsp before the increment "
              "(review 16)",
         file=X64,
         hunks=[("  | .pop _ => r.set64 .rsp (r.get64 .rsp + w.bytesv)\n",
                 "  | .pop _ => r.set64 .rsp (r.get64 .rsp)\n")],
         test=(TGTTESTS, "popEsp_accessRegs")),
    dict(id="tgt-shl-onechoice",
         what="Out.undefined: only the choice from_hash 0 (the hunks of lift-one-choice), so "
              "Step.exec from shl rax, 1 reaches one value of the adjust flag (review 16)",
         file=LIFT,
         hunks=[("Out P (ret a) o → Out P (.undefined ret) o",
                 "Out P (ret (NondetSupportingType.from_hash 0)) o → Out P (.undefined ret) o"),
                ("⟨o, .undefined ret _ h⟩", "⟨o, .undefined ret (NondetSupportingType.from_hash 0) h⟩"),
                ("exact he a)", "exact he _)"),
                # OutA alike, so that Out.outA and OutA.out still elaborate
                # (Codex round 6 on PR #142).
                ("OutA P (ret a) o accs → OutA P (.undefined ret) o accs",
                 "OutA P (ret (NondetSupportingType.from_hash 0)) o accs → OutA P (.undefined ret) o accs")],
         test=(TGTTESTS, "shl_af_both")),
]

# --- Seventeenth review, target side ---
MUTATIONS += [
    dict(id="tgt-idx-syntactic",
         what="OnStack: an indexed operand is never on the stack (the syntactic rule before review "
              "17), so movzx rax, byte [rsp + rcx*8 - 8] with rcx = 0 into the guard is stuck",
         file=X64,
         hunks=[(":= a.base = some (.reg .rsp) ∧ a.seg = none\n",
                 ":= a.base = some (.reg .rsp) ∧ a.seg = none ∧ a.idx = none\n")],
         test=(TGTTESTS, "movzxIdxGuard_faults")),
    dict(id="tgt-idx-ignored",
         what="StackAddr: compares with the 64-bit address of the operand with its index, so "
              "movzx rax, byte [rsp + rcx*8 - 8] with rcx = -1, whose address is in the guard but "
              "is not rsp - 8, faults (review 17)",
         file=X64,
         hunks=[("  opAddrOff I aw a r p off = opAddr I .W64 { a with idx := none } r p\n",
                 "  opAddrOff I aw a r p off = opAddr I .W64 { a with idx := a.idx } r p\n")],
         test=(TGTTESTS, "movzxIdxMoved_fails")),
    dict(id="tgt-hw-as-fault",
         what="Step.hwFault: a hardware fault that is no permitted exhaustion steps to fault, so a "
              "divide error counts as stack exhaustion (review 17)",
         file=X64,
         hunks=[("      Step I (.run s ctl) none (.failHw s f)\n", "      Step I (.run s ctl) none .fault\n")],
         test=(TGTTESTS, "divZero_failHw")),
    dict(id="tgt-hw-any",
         what="Step.hwFault: no side condition (`True`), so a permitted guard fault may also be "
              "recorded as a failure, and an exhausting stack access may be stuck (review 17)",
         file=X64,
         hunks=[("      ¬ (GuardFault I s.data.dmem f ∧ StackFaultAt I s.pc s.data.regs f) →\n",
                 "      True →\n")],
         test=(TGTTESTS, "movzxIdxGuard_faults")),
    dict(id="tgt-unimpl-as-hw",
         what="Step.unimpl: an unimplemented outcome is recorded as the hardware fault failHw s "
              ".divide, not apart (review 17)",
         file=X64,
         hunks=[("      Step I (.run s ctl) none (.unsupported s msg)\n",
                 "      Step I (.run s ctl) none (.failHw s .divide)\n")],
         test=(TGTTESTS, "unimpl_unsupported")),
    dict(id="tgt-failed-final",
         what="lts.final: the failed states are final, so a divide error terminates normally "
              "(review 17)",
         file=X64,
         hunks=[("  final := fun | .wait _ [] => True | _ => False\n",
                 "  final := fun | .wait _ [] => True | .failHw _ _ => True | _ => False\n")],
         test=(TGTTESTS, "failed_stuck")),
]

# --- Eighteenth review, target side ---
MUTATIONS += [
    dict(id="tgt-btc-none",
         what="Operation.memOperands: btc [m], r accesses memory away from its operand (none, the "
              "semantics before review 18), so btc qword [rsp - 8], rcx with rcx = 0 into the guard "
              "goes to failHw",
         file=X64,
         hunks=[("  | .bt d o | .bts d o | .btr d o | .btc d o => some (RegOrMem.addrs d ++ Operand.addrs o)\n",
                 "  | .bt d o | .bts d o | .btr d o => some (RegOrMem.addrs d ++ Operand.addrs o)\n"
                 "  | .btc d o => match d, o with\n"
                 "    | .mem _, .regOrMem (.reg _) => none\n"
                 "    | _, _ => some (RegOrMem.addrs d ++ Operand.addrs o)\n")],
         test=(TGTTESTS, "btcGuard_faults")),
    dict(id="tgt-btc-wordoff",
         what="StackAddr: the displacement (the word offset of btc [m], r) is ignored (0), so "
              "btc qword [rsp - 8], rcx with rcx = 64, which reads the next word, in the guard, "
              "faults (review 18)",
         file=X64,
         hunks=[("  opAddrOff I aw a r p off = opAddr I .W64 { a with idx := none } r p\n",
                 "  opAddrOff I aw a r p 0 = opAddr I .W64 { a with idx := none } r p\n")],
         test=(TGTTESTS, "btcMoved_fails")),
    dict(id="tgt-btc-bitoff",
         what="Operation.wordOffset: the bit index itself, not its word, is the byte offset, so "
              "btc qword [rsp - 8], rcx with rcx = 63, whose bit is in the word at rsp - 8, goes "
              "to failHw (review 18)",
         file=X64,
         hunks=[("  | some x => (r.get x).toInt.fdiv w.bits * w.bytes\n",
                 "  | some x => (r.get x).toInt\n")],
         test=(TGTTESTS, "btcGuard_faults")),
]

# --- Nineteenth review, target side ---
MUTATIONS += [
    dict(id="tgt-btc-trunc",
         what="Operation.wordOffset: the bit index is divided by truncation toward zero (Int.tdiv), "
              "not rounding down as Kraken does (Int.fdiv), so btc qword [rsp - 8], rcx with "
              "rcx = -1 at rsp = stackLo, which reads the word below, faults as exhaustion "
              "(review 19)",
         file=X64,
         hunks=[("  | some x => (r.get x).toInt.fdiv w.bits * w.bytes\n",
                 "  | some x => (r.get x).toInt.tdiv w.bits * w.bytes\n")],
         test=(TGTTESTS, "btcNeg_fails")),
]

# --- Twentieth review, target side ---
MUTATIONS += [
    dict(id="tgt-retout-df",
         what="Step.retOut: the direction flag need not be clear (the premise s.data.df = false "
              "becomes True, same arity), so the unit returns to the environment with DF set "
              "(review 20)",
         file=X64,
         hunks=[("      s.data.df = false →\n      Step I (.run s (.env sv :: ctl))",
                 "      True →\n      Step I (.run s (.env sv :: ctl))")],
         test=(TGTTESTS, "retOut_needs_df_clear")),
    dict(id="tgt-extcall-df",
         what="Step.extCall: the direction flag need not be clear (the premise s.data.df = false "
              "becomes True, same arity), so the unit calls out with DF set (review 20)",
         file=X64,
         hunks=[("      (s.data.regs.rsp.toNat + 8) % 16 = 0 → s.data.df = false →\n",
                 "      (s.data.regs.rsp.toNat + 8) % 16 = 0 → True →\n")],
         test=(TGTTESTS, "extCall_needs_df_clear")),
]

# --- Twentieth review, source side ---
MUTATIONS += [
    dict(id="mem-ptrload-exposes",
         what="Mem.RevealPtr: a pointer-typed load of bytes that are not one pointer's fragments in "
              "order exposes the fragments' blocks (`Reveal` becomes `Expose`, keeping the arity; "
              "the semantics before review 20), so overwriting byte 0 of a stored pointer to an "
              "unexposed object and reloading it gives a usable pointer into the object (review 20)",
         file=MEM,
         hunks=[("  | blk {b off m' a} : Reveal m b m' a → RevealPtr m (.blk b off) m'\n",
                 "  | blk {b off m' a} : Expose m b m' a → RevealPtr m (.blk b off) m'\n"),
                ("  | amb {b₁ b₂ i m' a} : Reveal m b₂ m' a → RevealPtr m (.amb b₁ b₂ i) m'\n",
                 "  | amb {b₁ b₂ i m' a} : Expose m b₂ m' a → RevealPtr m (.amb b₁ b₂ i) m'\n")],
         test=(SEMTESTS, "overwrite_reload_no_access")),
]

# --- Twenty-first review, semantics ---
MUTATIONS += [
    dict(id="tgt-fetch-inert",
         what="Fetch: a non-instruction directive at pc need not be inert as Kraken runs it "
              "(`Inert I d.directive` becomes True, same arity), so a nonempty byteArray declared "
              "with size 0 before a NOP is fetched and Step.unimpl steps to unsupported (review 21)",
         file=X64,
         hunks=[("(∀ i, d.directive ≠ .instr i) → Inert I d.directive) ∧",
                 "(∀ i, d.directive ≠ .instr i) → True) ∧")],
         test=(TGTTESTS, "zData_no_step")),
    dict(id="tgt-bnd-extaddr",
         what="Boundary.extAddr: an external need not have an address (the conclusion becomes "
              "True, same arity), so an image declaring an external with no label is loaded "
              "(review 21)",
         file=X64,
         hunks=[("  extAddr : ∀ g n, I.extArity g = some n → ∃ pc, I.addr g = some pc\n",
                 "  extAddr : ∀ g n, I.extArity g = some n → True\n")],
         test=(TGTTESTS, "extNoAddr_not_boundary")),
    dict(id="tgt-bnd-envaddr",
         what="Boundary.envAddr: envRet need not have an address when a function is exported (the "
              "conclusion becomes True, same arity), so an image whose callIn has no step is "
              "loaded (review 21)",
         file=X64,
         hunks=[("  envAddr : ∀ f, I.exported f → ∃ ret, I.addr I.envRet = some ret\n",
                 "  envAddr : ∀ f, I.exported f → True\n")],
         test=(TGTTESTS, "envNoAddr_not_boundary")),
    dict(id="tgt-bnd-entryfetch",
         what="Boundary.entryFetch: an exported function's address need not be fetchable "
              "(`Fetch I pc` becomes True, same arity), so an image whose exported label is at "
              "no instruction, stuck right after callIn, is loaded (review 21)",
         file=X64,
         hunks=[("∃ pc, I.addr f = some pc ∧ Fetch I pc\n",
                 "∃ pc, I.addr f = some pc ∧ True\n")],
         test=(TGTTESTS, "entryNoInstr_not_boundary")),
    dict(id="mem-inttoptr-distinct",
         what="IntToPtr.two: the two candidates need not be distinct (`b₁ ≠ b₂` becomes True, "
              "same arity), so casting the address of the one exposed zero-size object is also "
              "an ambiguity of the object with itself (review 21)",
         file=MEM,
         hunks=[("  | two {b₁ blk₁ a₁ b₂ blk₂ a₂} : b₁ ≠ b₂ → Cand",
                 "  | two {b₁ blk₁ a₁ b₂ blk₂ a₂} : True → Cand")],
         test=(SEMTESTS, "zero_block_cast_one")),
]

# --- Twenty-second review, semantics ---
MUTATIONS += [
    dict(id="tgt-bnd-offstack",
         what="Boundary.inCode (review 22's offStack): an intercepted address may lie anywhere, in "
              "the guard or the stack too (the conclusion becomes True, same arity), so an image "
              "whose external is at 0x10800, in the guard, is loaded, and extCall intercepts a "
              "jump into the guard (review 22; the field is inCode since review 23)",
         file=X64,
         hunks=[("  inCode : ∀ pc, Intercepted I pc → I.codeLo ≤ pc.toBitVec.toNat ∧ pc.toBitVec.toNat < I.codeHi\n",
                 "  inCode : ∀ pc, Intercepted I pc → True\n")],
         test=(TGTTESTS, "extGuard_not_boundary")),
    dict(id="tgt-bnd-arity",
         what="Boundary.arity: an external may take more than six arguments (`n ≤ 6` becomes "
              "True, same arity), so an image whose external of arity 7 is stuck at its address "
              "is loaded (review 22)",
         file=X64,
         hunks=[("  arity : ∀ g n, I.extArity g = some n → n ≤ 6\n",
                 "  arity : ∀ g n, I.extArity g = some n → True\n")],
         test=(TGTTESTS, "extSeven_not_boundary")),
    dict(id="tgt-extret-slot",
         what="Step.extRet: the environment's free stack stops below the return slot (the bound "
              "`sv.rsp + 8` becomes `sv.rsp`, same arity), so a callee that pops the return "
              "address and reuses the slot has no return (review 22: before, the slot had to "
              "hold the return address afterwards)",
         file=X64,
         hunks=[("      EnvMem I (sv.rsp.toNat + 8) s.data.dmem acc m' →\n",
                 "      EnvMem I sv.rsp.toNat s.data.dmem acc m' →\n")],
         test=(TGTTESTS, "extRet_slot_reused")),
]

# --- Twenty-third review, semantics ---
MUTATIONS += [
    dict(id="tgt-callin-slot",
         what="bound: inside an external call the environment's stack stops below the call's "
              "return slot (`sv.rsp.toNat + 8` becomes `sv.rsp.toNat`, review 22's bound), so a "
              "callback whose return address is pushed into the slot the callee popped has no "
              "callIn step (review 23)",
         file=X64,
         hunks=[("  | .ext sv _ :: _ => sv.rsp.toNat + 8\n",
                 "  | .ext sv _ :: _ => sv.rsp.toNat\n")],
         test=(TGTTESTS, "callIn_vacated_slot")),
    dict(id="tgt-bnd-incode",
         what="Boundary.inCode: an intercepted address need only lie outside the guard and the "
              "stack (review 22's offStack, same arity), so an image whose envRet is at 0x30000, "
              "in data outside the code, is loaded and retOut returns from data (review 23)",
         file=X64,
         hunks=[("  inCode : ∀ pc, Intercepted I pc → I.codeLo ≤ pc.toBitVec.toNat ∧ pc.toBitVec.toNat < I.codeHi\n",
                 "  inCode : ∀ pc, Intercepted I pc → ¬ (I.guardLo ≤ pc.toBitVec.toNat ∧ pc.toBitVec.toNat < I.top)\n")],
         test=(TGTTESTS, "envData_not_boundary")),
]

# --- Twenty-fourth review, semantics ---
MUTATIONS += [
    dict(id="tgt-loaded-extent",
         what="Loaded.extent: only the executable's start address need lie in the code (its "
              "directives' sizes are not summed), so an image whose oversized directive wraps a "
              "later instruction round onto an external's stub is loaded (review 24)",
         file=X64,
         hunks=[("    I.exe.startAddr.toBitVec.toNat + (I.exe.program.map (·.size)).sum ≤ 2 ^ 47\n",
                 "    I.exe.startAddr.toBitVec.toNat < 2 ^ 47\n")],
         test=(TGTTESTS, "wrapStub_not_loaded")),
    dict(id="src-envbad-extret",
         what="EnvViolation: a return with a bad access is a violation with no external call "
              "pending (the prerequisite becomes True), so an unsolicited return from the "
              "quiescent state steps to envWrong (review 24)",
         file=LANG,
         hunks=[("  | .extRet _ acc => (∃ x k env stk', stk = .pending x k env :: stk') ∧ Mem.EnvBadAccess m acc\n",
                 "  | .extRet _ acc => True ∧ Mem.EnvBadAccess m acc\n")],
         test=(SEMTESTS, "unsolicited_extRet_no_step")),
    dict(id="src-envbad-callin",
         what="EnvViolation: a call in with a bad access is a violation inside an internal call "
              "(the prerequisite becomes True), where Step.callIn has no step (review 24)",
         file=LANG,
         hunks=[("  | .callIn f args acc => (∀ x k env stk', stk ≠ .internal x k env :: stk') ∧ (Mem.EnvBadAccess m acc ∨\n",
                 "  | .callIn f args acc => True ∧ (Mem.EnvBadAccess m acc ∨\n")],
         test=(SEMTESTS, "callIn_internal_no_step")),
]

# --- Twenty-fifth review, semantics ---
MUTATIONS += [
    dict(id="tgt-loaded-labels",
         what="LabelsResolve: only references to external functions need resolve, so an image "
              "whose jcc targets a missing internal label is loaded and a taken jump continues at "
              "Kraken's opaque unresolvedLabel (review 25)",
         file=X64,
         hunks=[("  ∀ d ∈ I.exe.program, ∀ l ∈ Directive.usedLabels d.directive, (I.addr l).isSome\n",
                 "  ∀ d ∈ I.exe.program, ∀ l ∈ Directive.usedLabels d.directive, I.extArity l ≠ none → (I.addr l).isSome\n")],
         test=(TGTTESTS, "missJcc_not_loaded")),
    dict(id="tgt-loaded-canonical",
         what="Canonical: the code, the stack and the mapped bytes need only lie below 2 ^ 64, so an "
              "image whose code is at the non-canonical address 2 ^ 47 is loaded (review 25)",
         file=X64,
         hunks=[("  I.codeHi ≤ 2 ^ 47 ∧ I.top ≤ 2 ^ 47 ∧ ∀ a, 2 ^ 47 ≤ a → byte m a = none\n",
                 "  I.codeHi ≤ 2 ^ 64 ∧ I.top ≤ 2 ^ 64 ∧ ∀ a, 2 ^ 64 ≤ a → byte m a = none\n")],
         test=(TGTTESTS, "highCode_not_loaded")),
]

# --- Milestone 3, linking ---
LINK = "VerifiedCCSpec/Target/X64/Link.lean"
SLICE = "VerifiedCCSpec/Frontend/Slice.lean"
INTAKE_TESTS = "tests/lean/IntakeTests.lean"
LINKCHECK = "VerifiedCC/Target/LinkCheck.lean"
LINKTESTS = "VerifiedCC/Target/LinkTests.lean"
MUTATIONS += [
    dict(id="link-weak-wins",
         what="winner: a name binds to its first definition, weak or strong, so our unit's weak "
              "counter is not preempted by the foreign strong one",
         file=LINK,
         hunks=[("  match ds.find? (fun d => !d.2.weak) with\n", "  match ds.find? (fun _ => false) with\n")],
         test=(LINKTESTS, "weak_preempted")),
    dict(id="link-no-erase",
         what="erase: a preempted definition keeps its label, so the name resolves to the loser's "
              "label in the executable while the link model binds the winner",
         file=LINK,
         hunks=[("if c.defs.any (·.name == l) && preempted cs i l then", "if false then")],
         test=(LINKTESTS, "weak_preempted")),
    dict(id="link-multi-def",
         what="link: two strong definitions of a name are no error",
         file=LINK,
         hunks=[("((defsOf cs l).filter (!·.2.weak)).length ≤ 1 then none",
                 "((defsOf cs l).filter (!·.2.weak)).length ≤ 2 then none")],
         test=(LINKTESTS, "strong_twice")),
    dict(id="link-undef",
         what="link: a reference of our units to a name no component defines is no error",
         file=LINK,
         hunks=[("(c.refs.eraseDups.filter fun l => (winner cs l).isNone)",
                 "(c.refs.eraseDups.filter fun _ => false)")],
         test=(LINKTESTS, "undefined_ref")),
    dict(id="link-overlap",
         what="wfErrors: a piece may start before the previous one ends (only bases ordered)",
         file=LINK,
         hunks=[("    if p.hi ≤ q.base ∧ p.kind.rank ≤ q.kind.rank then none", 
                 "    if p.base ≤ q.base ∧ p.kind.rank ≤ q.kind.rank then none")],
         test=(LINKTESTS, "pieces_overlap")),
    dict(id="link-rank",
         what="wfErrors: pieces need not follow the section order .text, .rodata, .data, .bss",
         file=LINK,
         hunks=[("    if p.hi ≤ q.base ∧ p.kind.rank ≤ q.kind.rank then none",
                 "    if p.hi ≤ q.base then none")],
         test=(LINKTESTS, "data_before_text")),
    dict(id="link-dup-local",
         what="wfErrors: a label may be defined by two pieces",
         file=LINK,
         hunks=[("(labels.take i).contains l)", "false)")],
         test=(LINKTESTS, "dup_local")),
    dict(id="link-instr-data",
         what="wfErrors: an instruction may sit outside .text",
         file=LINK,
         hunks=[("    | _, .instr _ => false\n", "    | _, .instr _ => true\n")],
         test=(LINKTESTS, "instr_in_data")),
    dict(id="link-env-ret",
         what="link: the environment's return label need not be in the foreign code",
         file=LINK,
         hunks=[("pieces.any fun p => p.foreign && p.kind == .text && envRet ∈ p.labels",
                 "pieces.any fun p => p.kind == .text && envRet ∈ p.labels")],
         test=(LINKTESTS, "env_not_foreign")),
    dict(id="link-no-gap",
         what="layoutFrom: the gap between two pieces is dropped, so every later piece is laid "
              "out lower than its base",
         file=LINK,
         hunks=[("(if pos < p.base then [blank (p.base - pos)] else [])", "([] : List SDir)")],
         test=(LINKTESTS, "fixture_addrs")),
    dict(id="link-ro-none",
         what="toImage: the image has no read-only data, so .rodata is writable",
         file=LINK,
         hunks=[("  readOnly := if L.ofKind .rodata = [] then [] else [L.hull .rodata]\n",
                 "  readOnly := []\n")],
         test=(LINKTESTS, "fixture_image")),
    dict(id="tgt-ro-ignored",
         what="Image.perms: a write of read-only data is granted when mapped (the spike's "
              "permissions)",
         file=X64,
         hunks=[("  write := fun span => SpanMapped m span ∧ I.SpanWritable span\n",
                 "  write := fun span => SpanMapped m span ∧ True\n")],
         test=(LINKTESTS, "rodata_write_refused")),
    dict(id="tgt-ro-onstack",
         what="Loaded.readOnly: read-only data may lie on the stack",
         file=X64,
         hunks=[("  readOnly : ∀ r ∈ I.readOnly, r.2 ≤ 2 ^ 47 ∧ (r.2 ≤ I.guardLo ∨ I.top ≤ r.1)\n",
                 "  readOnly : ∀ r ∈ I.readOnly, r.2 ≤ 2 ^ 47 ∧ True\n")],
         test=(LINKTESTS, "roStack_not_loaded")),
    dict(id="chk-code-bytes",
         what="instrOk: the image's code bytes are not compared with the encoding",
         file=LINKCHECK,
         hunks=[("        | .ok bytes => bytesOf R.codeByte a n == some bytes\n",
                 "        | .ok bytes => (bytesOf R.codeByte a n).isSome || bytes.isEmpty\n")],
         test=(LINKTESTS, "check_wrong_code")),
    dict(id="chk-reloc-range",
         what="instrOk: an instruction whose relocation overflows passes when its bytes are "
              "mapped (the resolution error is ignored)",
         file=LINKCHECK,
         hunks=[("        | .error _ => false\n    | .error _ => false\n\n/-- The directive `d` of our units' code",
                 "        | .error _ => (bytesOf R.codeByte a n).isSome\n    | .error _ => false\n\n/-- The directive `d` of our units' code")],
         test=(LINKTESTS, "reloc_out_of_range")),
    dict(id="chk-symbol-value",
         what="symOk: a symbol's value in the image is not compared with its label's address",
         file=LINKCHECK,
         hunks=[("    s.value == a.toBitVec.toNat &&\n", "    (s.value == a.toBitVec.toNat || true) &&\n")],
         test=(LINKTESTS, "check_wrong_symbol")),
    dict(id="chk-wx",
         what="sectionErrors: a section may be both writable and executable",
         file=LINKCHECK,
         hunks=[("if s.write && s.exec then some", "if false then some")],
         test=(LINKTESTS, "check_text_writable")),
    dict(id="chk-outside",
         what="sectionErrors: a section of a kind may lie outside the model's range of that kind",
         file=LINKCHECK,
         hunks=[("      if s.size = 0 ∨ (L.ofKind k ≠ [] ∧ lo ≤ s.addr ∧ s.addr + s.size ≤ hi) then none\n",
                 "      if True ∨ (L.ofKind k ≠ [] ∧ lo ≤ s.addr ∧ s.addr + s.size ≤ hi) then none\n")],
         test=(LINKTESTS, "check_rodata_writable")),
]

# --- Milestone 3, C semantics ---
C_MEM = "VerifiedCCSpec/C/Mem.lean"
C_VAL = "VerifiedCCSpec/C/Value.lean"
C_PROG = "VerifiedCCSpec/C/Program.lean"
C_ENV = "VerifiedCCSpec/C/Env.lean"
C_EXPR = "VerifiedCCSpec/C/Expr.lean"
C_STEP = "VerifiedCCSpec/C/Step.lean"
C_TESTS = "VerifiedCC/C/SemTests.lean"
MUTATIONS += [
    dict(id="c-signed-overflow",
         what="intArith: signed + does not overflow (INT_MAX + 1 is defined)",
         file=C_VAL,
         hunks=[("  | .add => if signed then checkS w (a + b) else", "  | .add => if signed then some (a + b) else")],
         test=(C_TESTS, "signed_add_overflow_ub")),
    dict(id="c-unsigned-wrap",
         what="intArith: unsigned + is not reduced modulo 2^w",
         file=C_VAL,
         hunks=[("else some (wrapU w (a + b))", "else some (a + b)")],
         test=(C_TESTS, "unsigned_add_wraps")),
    dict(id="c-div-intmin",
         what="intArith: a signed quotient that is not representable (INT_MIN / -1) is defined",
         file=C_VAL,
         hunks=[("if signed then checkS w (a.tdiv b) else some (a / b)", "if signed then some (a.tdiv b) else some (a / b)")],
         test=(C_TESTS, "int_min_div_ub")),
    dict(id="c-shift-width",
         what="intArith: a left shift by the width is defined",
         file=C_VAL,
         hunks=[("  | .shl => if b < 0 ∨ (w : Int) ≤ b then none else", "  | .shl => if b < 0 ∨ (w : Int) < b then none else")],
         test=(C_TESTS, "shift_width_ub")),
    dict(id="c-shr-logical",
         what="intArith: the right shift of a negative signed value is logical, not arithmetic",
         file=C_VAL,
         hunks=[("then none else some (a / 2 ^ b.toNat)", "then none else some (wrapU w a / 2 ^ b.toNat)")],
         test=(C_TESTS, "shr_negative_arith")),
    dict(id="c-conv-signed",
         what="convInt: an out-of-range value converted to a signed type is kept, not reduced",
         file=C_VAL,
         hunks=[("else if T.isSigned k then wrapS (T.intWidth k) v", "else if T.isSigned k then v")],
         test=(C_TESTS, "conv_signed_wraps")),
    dict(id="c-truth-indet",
         what="truth: an indeterminate value is false, so branching on it is defined",
         file=C_VAL,
         hunks=[("  | v@(.c32 _ _) | v@(.c64 _ _) => cplxTruth v\n  | _ => none",
                 "  | v@(.c32 _ _) | v@(.c64 _ _) => cplxTruth v\n  | _ => some false")],
         test=(C_TESTS, "branch_mixed_ub")),
    dict(id="c-ptrtoint-range",
         what="Conv.ptrToInt: a pointer whose address does not fit the integer type converts",
         file=C_VAL,
         hunks=[("      InRange T k a.toNat → Conv T m .pointerToInt", "      True → Conv T m .pointerToInt")],
         test=(C_TESTS, "ptrToInt_out_of_range_ub")),
    dict(id="c-conflict-rw",
         what="Conflict: a write and a read of one object, unsequenced, do not conflict (only two writes do)",
         file=C_EXPR,
         hunks=[("x.Same y ∧ (x.write ∨ y.write)", "x.Same y ∧ (x.write ∧ y.write)")],
         test=(C_TESTS, "unseq_write_read_ub")),
    dict(id="c-conflict-reads",
         what="Conflict: two unsequenced reads of one object conflict",
         file=C_EXPR,
         hunks=[("x.Same y ∧ (x.write ∨ y.write)", "x.Same y")],
         test=(C_TESTS, "unseq_reads_step")),
    dict(id="c-writeclash",
         what="WriteClash: a store unsequenced with an operand's side effect on the same object is defined (i = i++)",
         file=C_EXPR,
         hunks=[("Prop := ∃ x ∈ fp, x.write ∧ x.settled = false ∧ x.Same t",
                 "Prop := ∃ x ∈ fp, x.write ∧ x.settled = false ∧ x.Same t ∧ False")],
         test=(C_TESTS, "assign_clash_ub")),
    dict(id="c-align-none",
         what="Mem.Aligned: accesses need no alignment",
         file=C_MEM,
         hunks=[("∀ pl, Consistent m pl → locOf pl p % al = 0", "∀ pl, Consistent m pl → locOf pl p % 1 = 0")],
         test=(C_TESTS, "misaligned_int_ub")),
    dict(id="c-align-word",
         what="Mem.Aligned: every access must be 8-aligned, so a byte access at offset 1 is undefined",
         file=C_MEM,
         hunks=[("∀ pl, Consistent m pl → locOf pl p % al = 0", "∀ pl, Consistent m pl → locOf pl p % 8 = 0")],
         test=(C_TESTS, "byte_access_unaligned_ok")),
    dict(id="c-store-readonly",
         what="Mem.Store: a read-only (const) object may be written",
         file=C_MEM,
         hunks=[("blk.isWritable →\n      encode c v = some bs", "True →\n      encode c v = some bs")],
         test=(C_TESTS, "store_readonly_ub")),
    dict(id="c-bool-range",
         what="Mem.Decode.bool: a _Bool holding 2 can be read",
         file=C_MEM,
         hunks=[("v.toNat ≤ 1 →\n      Decode m .bool", "v.toNat ≤ 255 →\n      Decode m .bool")],
         test=(C_TESTS, "bool_two_ub")),
    dict(id="c-relcmp-objects",
         what="Mem.SameObj: pointers into different objects compare relationally",
         file=C_MEM,
         hunks=[("| blk {b o₁ o₂} : m.isLiveObject b → SameObj m (.blk b o₁) (.blk b o₂) m b o₁ o₂",
                 "| blk {b b' o₁ o₂} : m.isLiveObject b → SameObj m (.blk b o₁) (.blk b' o₂) m b o₁ o₂")],
         test=(C_TESTS, "relcmp_distinct_ub")),
    dict(id="c-env-alloc-unshared",
         what="EnvOps.alloc: an object the environment allocates is not shared with it",
         file=C_ENV,
         hunks=[("{ blk with addr := some a, exposed := true, shared := true }) ops m' →\n      EnvOps A m (.alloc a n :: ops) m'",
                 "{ blk with addr := some a, exposed := true, shared := false }) ops m' →\n      EnvOps A m (.alloc a n :: ops) m'")],
         test=(C_TESTS, "env_alloc_shared")),
    dict(id="c-env-free-owner",
         what="EnvOps.free: the environment may free the units' objects",
         file=C_ENV,
         hunks=[("  | free {m m' a ops b blk} : m.blocks b = some blk → blk.alive → blk.owner = .envHeap → blk.addr = some a →",
                 "  | free {m m' a ops b blk} : m.blocks b = some blk → blk.alive → True → blk.addr = some a →")],
         test=(C_TESTS, "env_free_unit_rejected")),
    dict(id="c-contract-extret",
         what="Step.extRet: the pending call's contract does not restrict its return",
         file=C_STEP,
         hunks=[("      (E.contract f).allowed log args hist (.extRet r ops) → m.EnvOps E.imageArea ops m₁ →\n"
                 "      OfAbiRet L m₁ rt.ty r m₂ v → Plug",
                 "      True → m.EnvOps E.imageArea ops m₁ →\n"
                 "      OfAbiRet L m₁ rt.ty r m₂ v → Plug")],
         test=(C_TESTS, "contract_rejects_ret")),
    dict(id="c-callin-shared",
         what="CallInTarget: the environment may call functions not shared with it",
         file=C_STEP,
         hunks=[("m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ blk.addr = some fa ∧",
                 "m.blocks b = some blk ∧ blk.alive ∧ True ∧ blk.addr = some fa ∧")],
         test=(C_TESTS, "callIn_unshared_rejected")),
    dict(id="c-callext-defined",
         what="CallStep.external: a call to a function another unit defines is an external call (linking "
              "does not make it internal)",
         file=C_STEP,
         hunks=[("blk.kind = .function none sym →\n      ExtCallOK",
                 "blk.kind = .function (some 1) sym →\n      ExtCallOK")],
         test=(C_TESTS, "call_add_silent")),
    dict(id="c-symof-linkage",
         what="symOf: every symbol is global, so two units' static objects are one",
         file=C_PROG,
         hunks=[("  if l = .external then ⟨none, name⟩ else ⟨some u, name⟩", "  if l = l then ⟨none, name⟩ else ⟨some u, name⟩")],
         test=(C_TESTS, "resolve_static_distinct")),
    dict(id="c-fnunit-kind",
         what="InitBlock.fnUnit: a function the units define is a function of the environment",
         file=C_PROG,
         hunks=[("L.funDefs s = [(u, f, body)] → blk.kind = .function (some u) s.name →",
                 "L.funDefs s = [(u, f, body)] → blk.kind = .function none s.name →")],
         test=(C_TESTS, "add_block_internal")),
    dict(id="c-subobject-offset",
         what="subobject: array element i is at byte offset i, not i * sizeof(element)",
         file=C_STEP,
         hunks=[("        | some sz, some (o, t) => some (i * sz + o, t)", "        | some sz, some (o, t) => some (i + o, t)")],
         test=(C_TESTS, "table_layout")),
]

# --- PR 10 review 1, linking ---
MUTATIONS += [
    dict(id="tgt-extent-codehi",
         what="Loaded.extent: the whole executable, data directives included, must end by codeHi "
              "(as before PR 10's first review), so no linked program with data is loaded",
         file=X64,
         hunks=[("    I.exe.startAddr.toBitVec.toNat + (I.exe.program.map (·.size)).sum ≤ 2 ^ 47\n",
                 "    I.exe.startAddr.toBitVec.toNat + (I.exe.program.map (·.size)).sum ≤ I.codeHi\n")],
         test=(LINKTESTS, "fixture_loaded")),
    dict(id="tgt-ro-noncanonical",
         what="Loaded.readOnly: read-only data need only end below 2 ^ 64, outside the canonical "
              "lower half where no byte is mapped",
         file=X64,
         hunks=[("  readOnly : ∀ r ∈ I.readOnly, r.2 ≤ 2 ^ 47 ∧ (r.2 ≤ I.guardLo ∨ I.top ≤ r.1)\n",
                 "  readOnly : ∀ r ∈ I.readOnly, r.2 < 2 ^ 64 ∧ (r.2 ≤ I.guardLo ∨ I.top ≤ r.1)\n")],
         test=(LINKTESTS, "roHigh_not_loaded")),
    dict(id="link-foreign-instr",
         what="wfErrors: a foreign piece may hold any directive, an instruction included, which "
              "the check never compares with the image",
         file=LINK,
         hunks=[("      | _ => false\n    if !p.foreign || ok then none", "      | _ => true\n    if !p.foreign || ok then none")],
         test=(LINKTESTS, "foreign_instr")),
    dict(id="link-too-high",
         what="wfErrors: the image need only end below 2 ^ 64, outside the canonical lower half",
         file=LINK,
         hunks=[("  let high := if L.pieces.all (·.hi ≤ 2 ^ 47) then [] else [LinkError.tooHigh]\n",
                 "  let high := if L.pieces.all (·.hi < 2 ^ 64) then [] else [LinkError.tooHigh]\n")],
         test=(LINKTESTS, "piece_too_high")),
]

# --- PR 10 review 1, C semantics ---
C_CLOSED = "VerifiedCCSpec/C/Closed.lean"
C_TESTS_R1 = "VerifiedCC/C/SemTestsR1.lean"
C_TESTS_OVF = "VerifiedCC/C/SemTestsOverflow.lean"
MUTATIONS += [
    dict(id="c-r1-comma-settle",
         what="Red.commaL: the comma's sequence point does not settle its first operand's accesses",
         file=C_EXPR,
         hunks=[("(.seqd (.comma a b) ty fp.settle (.src b))", "(.seqd (.comma a b) ty fp (.src b))")],
         test=(C_TESTS_R1, "seq_point_settles")),
    dict(id="c-r1-writeclash-settled",
         what="WriteClash: a settled side effect clashes with the store (i = (i++, i) is undefined)",
         file=C_EXPR,
         hunks=[("∃ x ∈ fp, x.write ∧ x.settled = false ∧ x.Same t", "∃ x ∈ fp, x.write ∧ x.Same t")],
         test=(C_TESTS_R1, "assign_after_seq_ok")),
    dict(id="c-r1-conflict-settled",
         what="Conflict: a settled side effect in one operand does not conflict with an unsettled access "
              "in another ((i++, 0) + i is defined)",
         file=C_EXPR,
         hunks=[("x.Same y ∧ (x.write ∨ y.write)", "x.Same y ∧ (x.write ∨ y.write) ∧ x.settled = y.settled")],
         test=(C_TESTS_R1, "seq_sibling_conflict_ub")),
    dict(id="c-r1-call-settle",
         what="Step.retInternal: the call's sequence point does not settle its operands' accesses (i = f(i++) "
              "is undefined)",
         file=C_STEP,
         hunks=[("Passable m v → PlugRet e (.hole fp) (.val v fp.settleCall) e'", "Passable m v → PlugRet e (.hole fp) (.val v fp) e'")],
         test=(C_TESTS_R1, "call_return_settles")),
    dict(id="c-r1-incdec-clash",
         what="Red.incDec: the update is not checked against side effects in the operand (a[a[0]++]++ is defined)",
         file=C_EXPR,
         hunks=[("m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂ → ¬ WriteClash fp ⟨true, b, off, c.size, false, false, touchKind c l⟩ →",
                 "m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂ → True →")],
         test=(C_TESTS_R1, "incdec_clash_ub")),
    dict(id="c-r1-ptrincdec-clash",
         what="Red.ptrIncDec: the update is not checked against side effects in the operand",
         file=C_EXPR,
         hunks=[("      ¬ WriteClash fp ⟨true, b, off, 8, false, false, .plain⟩ →\n", "      True →\n")],
         test=(C_TESTS_R1, "ptr_incdec_clash_ub")),
    dict(id="c-r1-compat-quals",
         what="qtCompat: qualifiers are ignored (const int is compatible with int)",
         file=C_VAL,
         hunks=[("  | .mk t q _, .mk t' q' _ => q == q' && tyCompat t t'", "  | .mk t _ _, .mk t' _ _ => tyCompat t t'")],
         test=(C_TESTS_R1, "compat_semantic")),
    dict(id="c-r1-compat-written",
         what="qtCompat: the typedef name a type was written with takes part (int and I differ)",
         file=C_VAL,
         hunks=[("  | .mk t q _, .mk t' q' _ => q == q' && tyCompat t t'",
                 "  | .mk t q w, .mk t' q' w' => q == q' && tyCompat t t' && w == w'")],
         test=(C_TESTS_R1, "compat_semantic")),
    dict(id="c-r1-call-identical",
         what="CallStep.internal: the call's function type must be identical to the definition's (typedef "
              "spellings included), not compatible",
         file=C_STEP,
         hunks=[("L.funDefIn u sym = some (d, body) → L.CompatTy u a.unit (.function d.type) (.function fty) →\n"
                  "      ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))\n"
                  "        (body.params.toList.map (·.incoming.ty)) vs →\n"
                  "      (∀ v ∈ vs, Passable m v) → hasVolParam body = false →",
                 "L.funDefIn u sym = some (d, body) → fty = d.type →\n"
                  "      ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))\n"
                  "        (body.params.toList.map (·.incoming.ty)) vs →\n"
                  "      (∀ v ∈ vs, Passable m v) → hasVolParam body = false →")],
         test=(C_TESTS_R1, "call_add_enters")),
    dict(id="c-r1-call-frame",
         what="CallStep.internal: the callee runs without the caller's internal frame",
         file=C_STEP,
         hunks=[("(.stmt body.body (.endBlock bs .stop) a' (.internal e' c k a :: stk) m')",
                 "(.stmt body.body (.endBlock bs .stop) a' stk m')")],
         test=(C_TESTS_R1, "call_add_enters")),
    dict(id="c-r1-unused-decl",
         what="unitSyms: unused declarations are symbols of the program (extern double unused; blocks linking)",
         file=C_PROG,
         hunks=[("(P.globals.toList.filter fun g => g.status != .declaration || (usedSyms P).contains g.symbol).map",
                 "(P.globals.toList.filter fun _ => true).map")],
         test=(C_TESTS_R1, "unused_decl_ignored")),
    dict(id="c-r1-openinit-wf",
         what="openInit: the units need not link (Linked.WF)",
         file=C_STEP,
         hunks=[("  L.WF ∧ c.2 = [] ∧ ∃ m, InitMem L m ∧ ((StartupOK", "  True ∧ c.2 = [] ∧ ∃ m, InitMem L m ∧ ((StartupOK")],
         test=(C_TESTS_R1, "openInit_requires_WF")),
    dict(id="c-r1-ext-type",
         what="ExtCallOK: the declarations of the environment's function are not checked against its "
              "definition's type, so int f(int); called through int (*)(void) is defined",
         file=C_STEP,
         hunks=[("    (∀ d ∈ L.funDecls ⟨none, sym⟩, L.CompatTy d.1 d.1 (.function d.2.type) (.function t))\n",
                 "    True\n")],
         test=(C_TESTS_R1, "ext_call_type_ub")),
    dict(id="c-r1-ofabi-funptr",
         what="OfAbi.funPtr: a function pointer from the environment gets its provenance from the exposed "
              "objects only, so it never designates a function",
         file=C_VAL,
         hunks=[("m.IntToFunPtr a p → OfAbi T m (.pointer q) (.mk 64 a) m (.ptr p)",
                 "m.IntToPtr a p → OfAbi T m (.pointer q) (.mk 64 a) m (.ptr p)")],
         test=(C_TESTS_R1, "abi_fun_ptr_roundtrip")),
    dict(id="c-r1-static-addr",
         what="InitAddrsOK: a static address may lie a word past the end of its object (&x + 2 for int x)",
         file=C_PROG,
         hunks=[("0 ≤ off ∧ off ≤ blk.size", "0 ≤ off ∧ off ≤ blk.size + 4")],
         test=(C_TESTS_R1, "static_addr_out_of_bounds_ub")),
    dict(id="c-r1-ptradd-input",
         what="Mem.PtrAdd: the operand need not be within its object, only the result",
         file=C_MEM,
         hunks=[("      off ≤ blk.size → 0 ≤ (off : Int) + k →", "      True → 0 ≤ (off : Int) + k →")],
         test=(C_TESTS_R1, "ptradd_input_bound")),
    dict(id="c-r1-ptradd-element",
         what="Mem.PtrAdd: arithmetic is bounded by one element (the alignment stands for it), so a "
              "character view of a[0] cannot reach a[1]",
         file=C_MEM,
         hunks=[("(off : Int) + k ≤ blk.size →\n      PtrAdd m (.blk b off)", "(off : Int) + k ≤ blk.align →\n      PtrAdd m (.blk b off)")],
         test=(C_TESTS_R1, "char_view_whole_array")),
    dict(id="c-r1-conv-align",
         what="Conv.ptrToPtr: a conversion to a misaligned pointer is defined (only accesses check alignment)",
         file=C_VAL,
         hunks=[("(fromVoidPtr src = true ∨ m.Aligned (m.norm p) (ptrAlign T q)) →",
                 "(fromVoidPtr src = true ∨ m.Aligned (m.norm p) 1) →")],
         test=(C_TESTS_R1, "ptr_conv_misaligned_ub")),
    dict(id="c-r1-fallthrough",
         what="Step.nullStop: falling off a non-void function returns an indeterminate value, so returning "
              "into the caller is undefined even if the value is discarded",
         file=C_STEP,
         hunks=[("none (.ret .void .stop a stk m)", "none (.ret (if isVoid a.fn.type.ret.ty then .void else .undef) .stop a stk m)")],
         test=(C_TESTS_R1, "fallthrough_unused_ok")),
    dict(id="c-r1-dangling-arg",
         what="CallStep.internal: a pointer to a dead object may be passed (only indeterminate values are checked)",
         file=C_STEP,
         hunks=[("      (∀ v ∈ vs, Passable m v) → hasVolParam body = false →",
                 "      (∀ v ∈ vs, ¬ v.Indet) → hasVolParam body = false →")],
         test=(C_TESTS_R1, "dangling_arg_ub")),
    dict(id="c-r1-init-order",
         what="Step.initStore: initialisers are evaluated in layout order only",
         file=C_STEP,
         hunks=[("off sty} : steps[i]? = some (.store path e) →", "off sty} : steps[0]? = some (.store path e) →")],
         test=(C_TESTS_R1, "init_any_order")),
    dict(id="c-r1-env-static",
         what="InitMem: no block beyond the units' symbols, so the environment's own static storage cannot "
              "exist at startup",
         file=C_PROG,
         hunks=[("  noOther : ∀ b, m.next ≤ b → m.blocks b = none", "  noOther : ∀ b, L.syms.length ≤ b → m.blocks b = none")],
         test=(C_TESTS_R1, "env_static_startup")),
    dict(id="c-r1-main-exit",
         what="CStep.mainRet: returning from main terminates at once, with no exit processing",
         file=C_CLOSED,
         hunks=[("        (.run (.wait [exitFrame r a] m) (log ++ [.extCall \"exit\" [r]]))",
                 "        (.run .halted (log ++ [.extCall \"exit\" [r]]))")],
         test=(C_TESTS_R1, "main_return_calls_exit")),
    dict(id="c-r1-exit-returns",
         what="CStep.step: the closing environment may return from exit",
         file=C_CLOSED,
         hunks=[("      (∀ r ops args hist rt e c k a stk m, l = some (.extRet r ops) →\n"
                 "        s ≠ .wait (.pending \"exit\" args hist rt e c k a :: stk) m) →\n",
                 "      True →\n")],
         test=(C_TESTS_R1, "exit_never_returns")),
    dict(id="x64-r2-guard-readonly",
         what="GuardFault: a refused write touching read-only data counts as stack exhaustion when its first "
              "unmapped byte is in the guard",
         file=X64,
         hunks=[("  | .noWrite span => FirstUnmappedInGuard I m span ∧ I.SpanWritable span\n",
                 "  | .noWrite span => FirstUnmappedInGuard I m span ∧ True\n")],
         test=(TGTTESTS, "readOnly_write_not_guard")),
]

# --- PR 10 review 2, C semantics ---
C_TESTS_R2 = "VerifiedCC/C/SemTestsR2.lean"
MUTATIONS += [
    dict(id="c-r2-and-settle",
         what="Red.logAndL: a short-circuited && does not settle its left operand's accesses "
              "(x = (x++ && 1) is undefined)",
         file=C_EXPR,
         hunks=[("else .val (.int 0) fp.settle) m", "else .val (.int 0) fp) m")],
         test=(C_TESTS_R2, "and_short_circuit_settles")),
    dict(id="c-r2-or-settle",
         what="Red.logOrL: a short-circuited || does not settle its left operand's accesses",
         file=C_EXPR,
         hunks=[("(if t then .val (.int 1) fp.settle else", "(if t then .val (.int 1) fp else")],
         test=(C_TESTS_R2, "or_short_circuit_settles")),
    dict(id="c-r2-compound-read",
         what="Red.compound: the read of the left operand is not in the conflict check "
              "(x += (x = 3, 4) is defined)",
         file=C_EXPR,
         hunks=[("      CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, touchKind c l⟩ f₂ → m.Load c al p b off m₁ x → Conv X.L.target m₁ tc l.ty.ty ct.ty x m₂ (.int a)",
                 "      NoConflict [f₁, f₂] → m.Load c al p b off m₁ x → Conv X.L.target m₁ tc l.ty.ty ct.ty x m₂ (.int a)")],
         test=(C_TESTS_R2, "compound_read_conflict_ub")),
    dict(id="c-r2-ptrcompound-read",
         what="Red.ptrCompound: the read of the left operand is not in the conflict check",
         file=C_EXPR,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, .plain⟩ f₂ →", "NoConflict [f₁, f₂] →")],
         test=("VerifiedCC/C/SemTestsCompoundCall.lean", "ptr_comma_compound_ub")),
    dict(id="c-r2-callin-ub-event",
         what="Step.callInUB: a callback whose parameters cannot be placed is undefined before its event",
         file=C_STEP,
         hunks=[("      (¬ ∃ a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs) →\n"
                 "      Step (.wait stk m) (some (.callIn f args ops)) .wrong",
                 "      (¬ ∃ a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs) →\n"
                 "      Step (.wait stk m) none .wrong")],
         test=(C_TESTS_R2, "callIn_ub_has_event")),
    dict(id="c-r2-static-typed",
         what="InitExprsOK: the typed static initialisers are not evaluated, so (a + 3) - 2 for int a[2] "
              "is defined",
         file=C_EXPR,
         hunks=[("∀ e ∈ staticScalars i.typed, ¬ StaticExprUB L d.1 m e", "∀ e ∈ staticScalars i.typed, True")],
         test=(C_TESTS_R2, "static_init_ops_ub")),
    dict(id="c-r2-decay-check",
         what="Red.arrayDecay: the designator is not checked, so the decay of *p for a null p is defined",
         file=C_EXPR,
         hunks=[("      m.Resolve (m.norm p) n al b off →\n      Red X (.op (.conv .arrayDecay e cst fe)",
                 "      (m.Resolve (m.norm p) n al b off ∨ True) →\n      Red X (.op (.conv .arrayDecay e cst fe)")],
         test=(C_TESTS_R2, "null_array_decay_ub")),
    dict(id="c-r2-knr-entry",
         what="BindParams: a K&R parameter holds its promoted argument unconverted (_Bool b holds 2)",
         file=C_STEP,
         hunks=[("        (entryVal L.target p.incoming.ty p.var.type.ty v) (m.alloc n p.var.align (localKind p.var.type)).2 0 m₂ →",
                 "        v (m.alloc n p.var.align (localKind p.var.type)).2 0 m₂ →")],
         test=(C_TESTS_R2, "knr_bool_entry")),
    dict(id="c-r2-knr-proto",
         what="Linked.WF.knrProto: a prototype need not agree with a K&R definition's parameters",
         file=C_PROG,
         hunks=[("        L.CompatBy d'.1 d.1 (paramsCompatIn · (L.enumRel d'.1 d.1) d'.2.type.params (d.2.2.params.toList.map (·.incoming)))",
                 "        True")],
         test=(C_TESTS_R2, "knr_proto_unlinkable")),
    dict(id="c-r2-ext-def-type",
         what="ExtCallOK: the call is checked against every declaration too, so a call compatible with the "
              "definition but not with a declaration is undefined",
         file=C_STEP,
         hunks=[("ExtDefAgrees m sym t knr ∧ ExtTypeOK L u u fty argTys vs t knr\n",
                 "ExtDefAgrees m sym t knr ∧ ExtTypeOK L u u fty argTys vs t knr ∧\n"
                 "    ∀ d ∈ L.funDecls ⟨none, sym⟩, ExtTypeOK L u d.1 fty argTys vs d.2.type knr\n")],
         test=(C_TESTS_R2, "ext_call_def_type_ok")),
    dict(id="c-r2-callin-knr",
         what="CallInTarget: the environment may call only prototyped definitions, not K&R ones",
         file=C_STEP,
         hunks=[("L.funDefIn u f = some (d, body) ∧ d.type.variadic = false",
                 "L.funDefIn u f = some (d, body) ∧ d.type.prototyped ∧ d.type.variadic = false")],
         test=(C_TESTS_R2, "callIn_knr_ok")),
    dict(id="c-r2-ptrtoint-placement",
         what="RedUB.ptrToIntRange: a placement putting the address out of range is not undefined when "
              "another placement fits ((int)&x for an unrevealed x)",
         file=C_EXPR,
         hunks=[("      ¬ InRange X.L.target k a.toNat → RedUB X", "      False → RedUB X")],
         test=(C_TESTS_R2, "ptrToInt_high_placement_ub")),
    dict(id="c-r2-extern-array-size",
         what="InitBlock.objEnv: an external incomplete array may have any size (one byte for extern int a[])",
         file=C_PROG,
         hunks=[("        0 < blk.size ∧ blk.size % n = 0) →", "        True) →")],
         test=(C_TESTS_R2, "extern_array_size")),
    dict(id="c-r2-local-def",
         what="Linked.WF.localDef: a used internal-linkage function need not be defined in its unit",
         file=C_PROG,
         hunks=[("  localDef : ∀ s ∈ L.syms, s.unit.isSome → (L.objDefs s).length + (L.funDefs s).length = 1",
                 "  localDef : ∀ s ∈ L.syms, s.unit.isSome → True")],
         test=(C_TESTS_R2, "static_fn_undefined_unlinkable")),
    dict(id="c-r2-impossible-read",
         what="EnvViolation: a return the contract forbids is a violation even if a read in it disagrees "
              "with memory",
         file=C_STEP,
         hunks=[("  | .extRet r ops => m.EnvBadOps E.imageArea ops ∨ ∃ m₁, m.EnvOps E.imageArea ops m₁ ∧",
                 "  | .extRet r ops => m.EnvBadOps E.imageArea ops ∨ ∃ m₁, True ∧")],
         test=(C_TESTS_R2, "impossible_read_not_envbad")),
    dict(id="c-r2-idle-contract",
         what="Step.envIdle: the environment may compute silently only where the contract allows divergence, "
              "so an environment that computes a while before exit terminates is not matched (PR 21's second review)",
         file=C_STEP,
         hunks=[("  | envIdle {f args hist rt e c k a stk m} :\n",
                 "  | envIdle {f args hist rt e c k a stk m} : (E.contract f).diverge log args hist →\n")],
         test=(C_TESTS_R2, "exit_idle_stays")),
    dict(id="c-r2-io-output",
         what="EnvOps.output: an output operation is not a valid environment operation, so no I/O can be "
              "observed",
         file=C_ENV,
         hunks=[("  | output {m m' fd v ops} : EnvOps A m ops m' → EnvOps A m (.output fd v :: ops) m'",
                 "  | output {m m' fd v ops} : False → EnvOps A m ops m' → EnvOps A m (.output fd v :: ops) m'")],
         test=(C_TESTS_R2, "putchar_output_checked")),
]


# --- PR 10 review 3, linking ---
MUTATIONS += [
    dict(id="link-r3-plt",
         what="wfErrors: a relocation modifier (call helper@PLT) links, though Linked.exe resolves none "
              "and Kraken then uses its unresolved-symbol fallback",
         file=LINK,
         hunks=[("  | .sym m l => [(m, l)]\n", "  | .sym _ _ => []\n")],
         test=(LINKTESTS, "plt_call_rejected")),
    dict(id="link-r3-mods-unchecked",
         what="wfErrors: the relocation-modifier errors are computed but not reported",
         file=LINK,
         hunks=[("  order ++ high ++ dups ++ content ++ opq ++ arity ++ mods\n",
                 "  order ++ high ++ dups ++ content ++ opq ++ arity\n")],
         test=(LINKTESTS, "tpoff_word_rejected")),
]

# --- PR 10 review 3, C semantics ---
C_TESTS_R3 = "VerifiedCC/C/SemTestsR3.lean"
MUTATIONS += [
    dict(id="c-r3-contract-log",
         what="ContractOK: the contracts do not see the trace before the call, so exit cannot see the "
              "handlers atexit registered",
         file=C_STEP,
         hunks=[("  | .pending f args hist _ _ _ _ _ :: _, ev => (E.contract f).allowed log args hist ev",
                 "  | .pending f args hist _ _ _ _ _ :: _, ev => (E.contract f).allowed [] args hist ev")],
         test=(C_TESTS_R3, "exit_sees_atexit")),
    dict(id="c-r3-open-log",
         what="openLTS: a step does not extend the trace the contracts see",
         file=C_STEP,
         hunks=[("  step := fun c l c' => Step L E c.2 c.1 l c'.1 ∧ c'.2 = c.2 ++ l.toList",
                 "  step := fun c l c' => Step L E c.2 c.1 l c'.1 ∧ c'.2 = c.2")],
         test=(C_TESTS_R3, "open_step_logs")),
    dict(id="c-r3-closed-log",
         what="CStep.step: a step of the closed program does not extend the trace the contracts see",
         file=C_CLOSED,
         hunks=[("      CStep L E (.run s log) l (.run s' (log ++ l.toList))",
                 "      CStep L E (.run s log) l (.run s' log)")],
         test=(C_TESTS_R3, "closed_step_logs")),
    dict(id="c-r3-addr-bound",
         what="Mem.addrBound: blocks may be placed anywhere below 2^64, so (long)&x may be undefined",
         file=C_MEM,
         hunks=[("def addrBound : Nat := 2 ^ 47", "def addrBound : Nat := 2 ^ 64")],
         test=(C_TESTS_R3, "long_ptrToInt_defined")),
    dict(id="c-r3-early-conflict",
         what="KidsConflict: unsequenced conflicting accesses are undefined only when the node reduces, "
              "after the later calls",
         file=C_EXPR,
         hunks=[("kids[i]? = some ki ∧ kids[j]? = some kj ∧ Conflict ki.touched kj.touched",
                 "kids[i]? = some ki ∧ kids[j]? = some kj ∧ False")],
         test=(C_TESTS_R3, "conflict_before_calls_ub")),
    dict(id="c-r3-env-step",
         what="Step.envStep: the environment cannot make operations while a call stays pending, so the "
              "output of a function that then diverges is lost",
         file=C_STEP,
         hunks=[("  | envStep {f args hist rt e c k a stk m ops m₁} : (E.contract f).allowed log args hist (.envStep ops) →",
                 "  | envStep {f args hist rt e c k a stk m ops m₁} : False →")],
         test=(C_TESTS_R3, "output_then_diverge")),
    dict(id="c-r3-env-step-bad",
         what="EnvViolation: an envStep the contract forbids is no violation",
         file=C_STEP,
         hunks=[("        ¬ ContractOK E log stk (.envStep ops))", "        False)")],
         test=(C_TESTS_R3, "envStep_contract_checked")),
    dict(id="c-r3-ext-knr",
         what="ExtTypeOK: a call without a prototype to an old-style definition of the environment has "
              "no exceptions of 6.5.2.2p6 (f(1u) for int f(x) int x; is undefined)",
         file=C_STEP,
         hunks=[("ArgsOK L.target (L.CompatTy u u') (!fty.prototyped && knr) t.variadic",
                 "ArgsOK L.target (L.CompatTy u u') false t.variadic")],
         test=(C_TESTS_R3, "ext_knr_arg_exception")),
    dict(id="c-r3-empty-oldstyle",
         what="Linked.WF.knrProto: an empty old-style definition int f() { ... } is not checked against "
              "prototypes",
         file=C_PROG,
         hunks=[("(d.2.2.knr = true ∨ d.2.1.type.prototyped = false) →", "d.2.2.knr = true →")],
         test=(C_TESTS_R3, "empty_oldstyle_proto_unlinkable")),
    dict(id="c-r3-incomplete-decay",
         what="arrayExtent: an array of unknown length has extent 0, so a one-past designator decays",
         file=C_EXPR,
         hunks=[("  | .array (.mk t _ _) _ => ((objSize T cs t).getD 1, (objAlign T cs t).getD 1)",
                 "  | .array (.mk t _ _) _ => (0, (objAlign T cs t).getD 1)")],
         test=(C_TESTS_R3, "one_past_incomplete_decay_ub")),
    dict(id="c-r3-const-local",
         what="localKind: const automatic objects are writable, so *(int *)&x = 2 for const int x is defined",
         file=C_STEP,
         hunks=[("def localKind (t : QualType) : BlockKind := .object (!constObj t)",
                 "def localKind (t : QualType) : BlockKind := .object true")],
         test=(C_TESTS_R3, "const_local_readonly")),
    dict(id="c-r3-const-init",
         what="Step.initV: an initialiser is a store, so a const automatic object cannot be initialised",
         file=C_STEP,
         hunks=[("      m.Initialise c al (.blk b off) v b off m' →\n      Step (.expr (.val v fp) (.init b off ty) k a stk m) none (.stmt .null k a stk m')",
                 "      m.Store c al (.blk b off) v b off m' →\n      Step (.expr (.val v fp) (.init b off ty) k a stk m) none (.stmt .null k a stk m')")],
         test=(C_TESTS_R3, "const_local_init_ok")),
    dict(id="c-r3-main-type",
         what="MainDef: main's return type is not checked, so int *main(void) boots",
         file=C_CLOSED,
         hunks=[("(body.params = #[] ∨ ArgvParams body.params) ∧\n    d.type.ret.ty = .int .int ∧ d.type.variadic = false",
                 "(body.params = #[] ∨ ArgvParams body.params) ∧\n    True ∧ d.type.variadic = false")],
         test=(C_TESTS_R3, "ptr_main_not_booted")),
    dict(id="c-r3-placed-ub",
         what="RedUB.placed: a step that picks a placement and then computes is defined if some placement "
              "gives it a result (x += 4 overflowing for one placement of the exposed block is defined)",
         file=C_EXPR,
         hunks=[("  | placed {r m m₁} : Mem.RevealMore m m₁ →", "  | placed {r m m₁} : m₁ = m →")],
         test=(C_TESTS_R3, "compound_placement_ub")),
]

# --- Milestone 3, lane G ---
OPEN = "VerifiedCCSpec/Target/X64/Open.lean"
OPEN_TESTS = "VerifiedCC/Target/OpenTests.lean"
MUTATIONS += [
    dict(id="open-arg-width",
         what="abiOf: an ABI value is not the register's low bits (it is taken from bit 32 on)",
         file=OPEN,
         hunks=[("def abiOf (w : Nat) (r : BitVec 64) : AbiVal := .mk w (r.setWidth w)",
                 "def abiOf (w : Nat) (r : BitVec 64) : AbiVal := .mk w ((r >>> 32).setWidth w)")],
         test=(OPEN_TESTS, "argVals_low_bits")),
    dict(id="open-extcall-width",
         what="Step.extCall: every argument is passed as 64 bits, whatever the callee's signature",
         file=OPEN,
         hunks=[("(some (.extCall g (argVals sig.args s.data)))",
                 "(some (.extCall g (argVals (sig.args.map fun _ => .int 64) s.data)))")],
         test=(OPEN_TESTS, "extCall_widths")),
    dict(id="open-ret-width",
         what="Step.extRet: the result is all of rax, also for a void function",
         file=OPEN,
         hunks=[("(some (.extRet (retVal w d') ops))", "(some (.extRet (retVal (some (.int 64)) d') ops))")],
         test=(OPEN_TESTS, "extRet_void")),
    dict(id="open-retout-anywhere",
         what="Step.retOut: the unit returns to the environment at any address, not at the return address of the call in",
         file=OPEN,
         hunks=[("  | retOut {s sv ra w ctl h} : s.pc.toBitVec = ra → sv.Holds s.data.regs",
                 "  | retOut {s sv ra w ctl h} : sv.Holds s.data.regs")],
         test=(OPEN_TESTS, "retOut_only_at_ra")),
    dict(id="open-callin-ra",
         what="Step.callIn: the environment's return address need not be in foreign code",
         file=OPEN,
         hunks=[("      ForeignRet I ra → load64 m' d'.regs.rsp.toNat = some ra →",
                 "      load64 m' d'.regs.rsp.toNat = some ra →")],
         test=(OPEN_TESTS, "callIn_foreign_ra")),
    dict(id="open-intercept-ra",
         what="Intercepted: the return address of the innermost call in is not intercepted, so the unit may execute there",
         file=OPEN,
         hunks=[("    ∃ sv ra w ctl', ctl = .env sv ra w :: ctl' ∧ pc.toBitVec = ra", "    False")],
         test=(OPEN_TESTS, "ra_intercepted")),
    dict(id="open-alloc-unmapped",
         what="Ops.alloc: the environment may allocate unmapped bytes",
         file=OPEN,
         hunks=[("  | alloc {m h a n ops m' h'} : (∀ x, a ≤ x → x < a + n → (byte m x).isSome ∧ ¬ I.base.ReadOnlyAt x) →\n",
                 "  | alloc {m h a n ops m' h'} :\n")],
         test=(OPEN_TESTS, "alloc_needs_mapped")),
    dict(id="open-alloc-unrecorded",
         what="Ops.alloc: the allocation is not recorded, so its bytes stay private to the environment",
         file=OPEN,
         hunks=[("      Ops I m ((a, a + n) :: h) ops m' h' → Ops I m h (.alloc a n :: ops) m' h'",
                 "      Ops I m h ops m' h' → Ops I m h (.alloc a n :: ops) m' h'")],
         test=(OPEN_TESTS, "alloc_needs_mapped")),
    dict(id="open-unrecord",
         what="unrecord: a free does not end the recorded allocation",
         file=OPEN,
         hunks=[("  | r :: rs => if r.1 = a then rs else r :: unrecord a rs",
                 "  | r :: rs => if r.1 = a then r :: rs else r :: unrecord a rs")],
         test=(OPEN_TESTS, "free_unrecords")),
    dict(id="open-private-visible",
         what="Private: the bytes of the units' objects are private to the environment",
         file=OPEN,
         hunks=[("    ¬ InRanges I.visible a ∧ ¬ InRanges heap a", "    ¬ InRanges heap a")],
         test=(OPEN_TESTS, "scribble_keeps_visible")),
    dict(id="open-private-heap",
         what="Private: the bytes of the environment's live allocations are private to it",
         file=OPEN,
         hunks=[("    ¬ InRanges I.visible a ∧ ¬ InRanges heap a", "    ¬ InRanges I.visible a")],
         test=(OPEN_TESTS, "scribble_keeps_heap")),
    dict(id="open-scribble-none",
         what="Scribble: the environment may not change its private bytes unlisted",
         file=OPEN,
         hunks=[("    (¬ (I.base.stackLo ≤ a ∧ a < bound) → ¬ Private I heap a → byte m' a = byte m a)",
                 "    (¬ (I.base.stackLo ≤ a ∧ a < bound) → byte m' a = byte m a)")],
         test=(OPEN_TESTS, "scribble_changes_private")),
    dict(id="open-exit-toplevel",
         what="Step.exit: the environment may end the process only when no external call is pending",
         file=OPEN,
         hunks=[("  | exit {s ctl h st ops m' h'} : EnvMem I (bound I ctl) s.data.dmem h ops m' h' →\n      Step I (.wait s ctl h) (some (.exit st ops)) .halted",
                 "  | exit {s h st ops m' h'} : EnvMem I (bound I []) s.data.dmem h ops m' h' →\n      Step I (.wait s [] h) (some (.exit st ops)) .halted")],
         test=(OPEN_TESTS, "exit_pending")),
    dict(id="open-idle-any",
         what="Step.envIdle: the environment steps silently also when no external call is pending",
         file=OPEN,
         hunks=[("  | envIdle {s g sv ra w ctl h} :\n      Step I (.wait s (.ext g sv ra w :: ctl) h) none (.wait s (.ext g sv ra w :: ctl) h)",
                 "  | envIdle {s ctl h} :\n      Step I (.wait s ctl h) none (.wait s ctl h)")],
         test=(OPEN_TESTS, "idle_needs_pending")),
    dict(id="open-boot-name",
         what="CStep.boot: the startup call's event is at address 0, not at main's address",
         file=OPEN,
         hunks=[("Step I (init s₀) (some (.callIn s.pc.toBitVec.toNat [] []))", "Step I (init s₀) (some (.callIn 0 [] []))")],
         test=(OPEN_TESTS, "boot_calls_main")),
    dict(id="open-mainret",
         what="CStep.mainRet: the return of main is a return event, not a call of exit",
         file=OPEN,
         hunks=[('      CStep I (.run t) (some (.extCall "exit" [r])) (.run (.wait s [exitCtl s] h))',
                 '      CStep I (.run t) (some (.retOut (some r))) (.run (.wait s [exitCtl s] h))')],
         test=(OPEN_TESTS, "mainRet_exits")),
    dict(id="open-exit-returns",
         what="CStep.step: a call of exit may return",
         file=OPEN,
         hunks=[('      (∀ r ops s sv ra w ctl h, l = some (.extRet r ops) → t ≠ .wait s (.ext "exit" sv ra w :: ctl) h) →\n',
                 '      True →\n')],
         test=(OPEN_TESTS, "exit_never_returns")),
    dict(id="open-foreign-code",
         what="image: the foreign code is every text piece, our units' included",
         file=OPEN,
         hunks=[("(L.pieces.filter fun p => p.foreign && p.kind == .text)", "(L.pieces.filter fun p => p.kind == .text)")],
         test=(OPEN_TESTS, "fixture_open_image")),
    dict(id="open-local-label",
         what="entriesOf: a static function's entry is at its bare name, not its unit-qualified label",
         file=OPEN,
         hunks=[("{ label := if f.linkage == .external then f.symbol else localLabel tag f.symbol, name := f.symbol, sig }",
                 "{ label := f.symbol, name := f.symbol, sig }")],
         test=(OPEN_TESTS, "iface_two_units")),
    dict(id="open-ext-defined",
         what="extOf: a function another unit defines is foreign",
         file=OPEN,
         hunks=[("    if f.linkage == .external && f.type.prototyped && !f.type.variadic && (S.funDefs ⟨none, f.symbol⟩).isEmpty &&",
                 "    if f.linkage == .external && f.type.prototyped && !f.type.variadic &&")],
         test=(OPEN_TESTS, "iface_two_units")),
    dict(id="open-output-writes",
         what="Ops.output: an output operation writes its byte into memory at the descriptor's address",
         file=OPEN,
         hunks=[("  | output {m h fd v ops m' h'} : Ops I m h ops m' h' →",
                 "  | output {m h fd v ops m' h'} : Ops I (m.insert (BitVec.ofNat 64 fd) (UInt8.ofBitVec v)) h ops m' h' →")],
         test=(OPEN_TESTS, "output_no_memory")),
    dict(id="open-exit-ops",
         what="Step.exit: the operations of exit are not checked against the memory",
         file=OPEN,
         hunks=[("  | exit {s ctl h st ops m' h'} : EnvMem I (bound I ctl) s.data.dmem h ops m' h' →\n",
                 "  | exit {s ctl h st ops} :\n")],
         test=(OPEN_TESTS, "exit_ops_checked")),
    dict(id="open-abort-ops",
         what="Step.abort: the operations of abort are not checked against the memory",
         file=OPEN,
         hunks=[("  | abort {s ctl h ops m' h'} : EnvMem I (bound I ctl) s.data.dmem h ops m' h' →\n",
                 "  | abort {s ctl h ops} :\n")],
         test=(OPEN_TESTS, "exit_ops_checked")),
    dict(id="open-envstep-any",
         what="Step.envStep: the environment makes operations and keeps control also with no external call pending",
         file=OPEN,
         hunks=[("  | envStep {s g sv ra w ctl h ops m' h'} : EnvMem I (sv.rsp.toNat + 8) s.data.dmem h ops m' h' →\n"
                 "      Step I (.wait s (.ext g sv ra w :: ctl) h) (some (.envStep ops))\n"
                 "        (.wait { s with data := { s.data with dmem := m' } } (.ext g sv ra w :: ctl) h')",
                 "  | envStep {s ctl h ops m' h'} : EnvMem I (bound I ctl) s.data.dmem h ops m' h' →\n"
                 "      Step I (.wait s ctl h) (some (.envStep ops))\n"
                 "        (.wait { s with data := { s.data with dmem := m' } } ctl h')")],
         test=(OPEN_TESTS, "envStep_needs_pending")),
    dict(id="open-envstep-pops",
         what="Step.envStep: the environment's operations end the pending call",
         file=OPEN,
         hunks=[("        (.wait { s with data := { s.data with dmem := m' } } (.ext g sv ra w :: ctl) h')",
                 "        (.wait { s with data := { s.data with dmem := m' } } ctl h')")],
         test=(OPEN_TESTS, "envStep_stays_pending")),
    dict(id="open-boot-addr",
         what="CStep.boot: the startup code may call any entry named main (a static one of another unit), not the label main",
         file=OPEN,
         hunks=[("mainEntry ∈ I.entries → I.base.addr mainEntry.label = some s.pc →", "mainEntry ∈ I.entries →")],
         test=(OPEN_TESTS, "boot_calls_main")),
    dict(id="open-boot-int",
         what="mainEntry: the booted main returns a 64-bit value, not an int",
         file=OPEN,
         hunks=[('def mainEntry : Entry := ⟨"main", "main", ⟨[], some (.int 32)⟩⟩', 'def mainEntry : Entry := ⟨"main", "main", ⟨[], some (.int 64)⟩⟩')],
         test=(OPEN_TESTS, "boot_calls_main")),
]


# --- PR 10 review 4 (and the bridge lanes' requests), C semantics and linking ---
C_TESTS_R4 = "VerifiedCC/C/SemTestsR4.lean"
MUTATIONS += [
    dict(id="c-r4-env-ptr-init",
         what="EnvBytes: a foreign static initialiser holds only integer bytes, so int (*p)(void) = f; "
              "in a foreign unit gives no callable pointer",
         file=C_PROG,
         hunks=[("  ∀ i, i < blk.size → (∃ v, blk.contents i = .int v) ∨\n    ∃ j b off tb,",
                 "  ∀ i, i < blk.size → (∃ v, blk.contents i = .int v) ∨\n    False ∧ ∃ j b off tb,")],
         test=(C_TESTS_R4, "foreign_fnptr_bytes")),
    dict(id="c-r4-fn-ints",
         what="Decode.fnInts: integer bytes read as a function pointer find objects only (as IntToPtr), "
              "so a callback the environment stored cannot be called",
         file=C_MEM,
         hunks=[("      IntToFunPtr m' (BitVec.ofNat 64 (natOfBytes ints)) p → Decode m .fnPtr bs m' (.ptr p)",
                 "      IntToPtr m' (BitVec.ofNat 64 (natOfBytes ints)) p → Decode m .fnPtr bs m' (.ptr p)")],
         test=(C_TESTS_R4, "env_callback_bytes")),
    dict(id="c-r4-fn-chunk",
         what="chunkOf: a function pointer is accessed with the object-pointer chunk",
         file=C_VAL,
         hunks=[("  | .pointer (.mk (.function _) _ _) => some .fnPtr\n", "")],
         test=(C_TESTS_R4, "env_callback_bytes")),
    dict(id="c-r4-ext-def-agree",
         what="ExtDefAgrees: each call picks a fresh definition, so f() and f(1) both complete",
         file=C_STEP,
         hunks=[("  ∀ d, m.extDefs sym = some d → d = (t, knr)", "  True")],
         test=(C_TESTS_R4, "ext_def_fixed")),
    dict(id="c-r4-ext-def-bind",
         what="CallStep.external: the definition a call found is not recorded for later calls",
         file=C_STEP,
         hunks=[("(.wait (.pending sym abis [] fty.ret e' c k a :: stk) (m₂.bindExt sym t knr))",
                 "(.wait (.pending sym abis [] fty.ret e' c k a :: stk) m₂)")],
         test=(C_TESTS_R4, "ext_call_binds")),
    dict(id="c-r4-pre-log",
         what="CallStep.external: the precondition does not see the trace, so a second exit is defined",
         file=C_STEP,
         hunks=[("      (E.contract sym).pre log vs m.envView →", "      (E.contract sym).pre [] vs m.envView →")],
         test=(C_TESTS_R4, "second_call_pre_ub")),
    dict(id="c-r4-mainret-pre",
         what="CStep.mainRet: returning from main calls exit without checking its precondition",
         file=C_CLOSED,
         hunks=[("(.wait [] m) →\n      (E.contract \"exit\").pre log [v] m.envView →\n      CStep",
                 "(.wait [] m) →\n      True →\n      CStep")],
         test=(C_TESTS_R4, "main_ret_pre_checked")),
    dict(id="c-r4-mainret-ub",
         what="CStep.mainRetUB: a failed precondition of the implicit exit is not undefined",
         file=C_CLOSED,
         hunks=[("      ¬ (E.contract \"exit\").pre log [v] m.envView → CStep", "      False → CStep")],
         test=(C_TESTS_R4, "main_ret_pre_ub")),
    dict(id="c-r4-conflict-red",
         what="Step.exprStep: redexes still step in a conflicting expression",
         file=C_STEP,
         hunks=[("  | exprStep {e r r' e' c k a stk m m'} : ¬ ExprConflict e → Plug e r r' e' →",
                 "  | exprStep {e r r' e' c k a stk m m'} : True → Plug e r r' e' →")],
         test=(C_TESTS_R4, "conflict_only_ub")),
    dict(id="c-r4-conflict-call",
         what="Step.call: calls are still made in a conflicting expression, so a later exit ends normally",
         file=C_STEP,
         hunks=[("  | call {e c k a stk m l s} : ¬ ExprConflict e →", "  | call {e c k a stk m l s} : True →")],
         test=(C_TESTS_R4, "conflict_only_ub")),
    dict(id="c-r4-char-alias",
         what="Touch.Same: a byte access to a scalar is another object, so (x = 1) + (*(unsigned char *)&x = 2) "
              "is defined",
         file=C_EXPR,
         hunks=[("    (x.size = 1 ∧ y.off ≤ x.off ∧ x.off < y.off + y.size) ∨ (y.size = 1 ∧ x.off ≤ y.off ∧ y.off < x.off + x.size) ∨\n",
                 "    False ∨\n")],
         test=(C_TESTS_R4, "char_alias_conflicts")),
    dict(id="c-r4-char-alias-span",
         what="Touch.Same: any two accesses to one block are to one scalar, so distinct array elements conflict",
         file=C_EXPR,
         hunks=[("∨ (y.size = 1 ∧ x.off ≤ y.off ∧ y.off < x.off + x.size) ∨\n", "∨ x.blk = x.blk ∨\n")],
         test=(C_TESTS_R4, "elements_independent")),
    dict(id="c-r4-tentative-const",
         what="InitBlock.objUnit: writability from GlobalVar.readOnly, so a tentative const int x; is writable",
         file=C_PROG,
         hunks=[("      blk.kind = objKind g.type → blk.owner = .unit →", "      blk.kind = .object (!g.readOnly) → blk.owner = .unit →")],
         test=(C_TESTS_R4, "tentative_const_readonly")),
    dict(id="c-r4-extern-const",
         what="InitBlock.objEnv: writability from GlobalVar.readOnly, so extern const int y; is writable",
         file=C_PROG,
         hunks=[("      blk.kind = objKind g.type → blk.owner = .env → 0 < blk.size → InitBlock L s blk",
                 "      blk.kind = .object (!g.readOnly) → blk.owner = .env → 0 < blk.size → InitBlock L s blk")],
         test=(C_TESTS_R4, "extern_const_readonly")),
    dict(id="c-r4-void-round-trip",
         what="Conv.ptrToPtr: a conversion from void * is checked for alignment, so a void * round trip of a "
              "misaligned int * is undefined",
         file=C_VAL,
         hunks=[("(fromVoidPtr src = true ∨ m.Aligned (m.norm p) (ptrAlign T q)) →",
                 "(False ∨ m.Aligned (m.norm p) (ptrAlign T q)) →")],
         test=(C_TESTS_R4, "void_ptr_round_trip")),
    dict(id="c-r4-env-align",
         what="InitBlock.objEnv: the alignment is the witness declaration's, so _Alignas(32) on another "
              "declaration is ignored",
         file=C_PROG,
         hunks=[("      blk.align = g.align → (∀ d ∈ L.objDecls s, d.2.align ∣ blk.align) →",
                 "      blk.align = g.align → (∀ d ∈ L.objDecls s, d.2.align ∣ d.2.align) →")],
         test=(C_TESTS_R4, "env_obj_align_all_decls")),
    dict(id="c-r4-def-align",
         what="Linked.WF.alignDef: a definition less aligned than another unit's declaration links",
         file=C_PROG,
         hunks=[("∀ d' ∈ L.objDecls s, d'.2.align ∣ d.2.align", "∀ d' ∈ L.objDecls s, d'.2.align ∣ d'.2.align")],
         test=(C_TESTS_R4, "def_align_unlinkable")),
    dict(id="c-r4-idle-bad",
         what="Step.envIdleBad restored: silent divergence the contract forbids is a finite contract violation, "
              "which excuses a return the environment then makes (PR 21's second review)",
         file=C_STEP,
         hunks=[("      Step (.wait (.pending f args hist rt e c k a :: stk) m) none (.wait (.pending f args hist rt e c k a :: stk) m)\n",
                 "      Step (.wait (.pending f args hist rt e c k a :: stk) m) none (.wait (.pending f args hist rt e c k a :: stk) m)\n"
                 "  | envIdleBad {f args hist rt e c k a stk m} : ¬ (E.contract f).diverge log args hist →\n"
                 "      Step (.wait (.pending f args hist rt e c k a :: stk) m) none .envWrong\n")],
         test=(C_TESTS_R2, "exit_contract_no_idle")),
    dict(id="c-r4-callin-addr",
         what="CallInTarget: the callee is not identified by its address, so a call-in at one static f's "
              "address may run another unit's f",
         file=C_STEP,
         hunks=[("blk.alive ∧ blk.shared ∧ blk.addr = some fa ∧", "blk.alive ∧ blk.shared ∧ True ∧")],
         test=(C_TESTS_R4, "callIn_by_address")),
    dict(id="c-r4-env-alloc-overlap",
         what="ValidAddr: an allocation of the environment may overlap a live revealed block of the units",
         file=C_MEM,
         hunks=[("    lifetimesOverlap blk blk' → a + blk.size ≤ a' ∨ a' + blk'.size ≤ a) ∧",
                 "    lifetimesOverlap blk blk' → True ∨ a + blk.size ≤ a' ∨ a' + blk'.size ≤ a) ∧")],
         test=(C_TESTS_R4, "env_alloc_over_unit_bad")),
    dict(id="link-r4-no-arity",
         what="link: a foreign function our units call may have no ABI arity (it is then no external, and "
              "the call gets stuck)",
         file=LINK,
         hunks=[("  let errs := multi ++ undef ++ notLabel ++ noArity ++ L.wfErrors ++ env",
                 "  let errs := multi ++ undef ++ notLabel ++ L.wfErrors ++ env")],
         test=(LINKTESTS, "no_arity_rejected")),
    # PR 15 review 1: the first-slice intake (VerifiedCCSpec/Frontend/Slice.lean),
    # against the kernel-checked tests of tests/lean/IntakeTests.lean.
    dict(id="s1-r1-range",
         what="Slice.checkLocal: a GNU range temporary __range.N is in the slice, so a read of it may "
              "precede its assignment",
         file=SLICE,
         hunks=[("  (if isRangeTemp v then\n", "  (if false then\n")],
         test=(INTAKE_TESTS, "range_temp_rejected")),
    dict(id="s1-r1-range-source",
         what="Slice.isRangeTemp: a user's shadowed __range (renamed __range.N) is taken for a temporary",
         file=SLICE,
         hunks=[("  v.source.isEmpty && v.name.startsWith \"__range.\"", "  v.name.startsWith \"__range.\"")],
         test=(INTAKE_TESTS, "user_range_name_accepted")),
    dict(id="s1-r1-fun-align",
         what="Slice.checkFunction: GNU aligned(N) is rejected on a declaration only, not on a defined "
              "function",
         file=SLICE,
         hunks=[("    | some _, some n => reject \"slice.align\" f.loc", "    | none, some n => reject \"slice.align\" f.loc")],
         test=(INTAKE_TESTS, "fun_align_rejected")),
    dict(id="s1-r1-prune-none",
         what="Slice.prune: nothing is removed, so an unused <math.h> helper rejects the unit",
         file=SLICE,
         hunks=[("  f.body.isSome && f.linkage != .external && sys f.loc.file",
                 "  f.body.isSome && f.linkage != .external && sys f.loc.file && false")],
         test=(INTAKE_TESTS, "unused_helper_pruned")),
    dict(id="s1-r1-prune-used",
         what="Slice.prune: a used header helper is removed too, so its use is not checked",
         file=SLICE,
         hunks=[("  let fs := p.functions.filter fun f => !funPrunable sys f || kept.contains f.symbol",
                 "  let fs := p.functions.filter fun f => !funPrunable sys f")],
         test=(INTAKE_TESTS, "used_helper_kept")),
    dict(id="s1-r1-prune-transitive",
         what="Slice.reachable: only the helpers the unit's own definitions name are kept, not those they "
              "reach through other helpers",
         file=SLICE,
         hunks=[("    hit.map (·.1) ++ reachable rest (hit.flatMap (·.2))", "    hit.map (·.1) ++ reachable rest []")],
         test=(INTAKE_TESTS, "helper_via_helper_kept")),
    dict(id="s1-r1-prune-provenance",
         what="Slice.funPrunable: any unused static definition is removed, the user's own included",
         file=SLICE,
         hunks=[("  f.body.isSome && f.linkage != .external && sys f.loc.file",
                 "  f.body.isSome && f.linkage != .external")],
         test=(INTAKE_TESTS, "user_static_checked")),
    dict(id="s1-r1-prune-linkage",
         what="Slice.funPrunable: an unused header definition with external linkage is removed",
         file=SLICE,
         hunks=[("  f.body.isSome && f.linkage != .external && sys f.loc.file",
                 "  f.body.isSome && sys f.loc.file")],
         test=(INTAKE_TESTS, "external_header_def_checked")),
]

# --- The floats slice, the ABI at the target (PR 2) ---
# (docs/design/MUTATIONS.md, *The floats slice: the ABI at the target*).
OPEN_FLT_TESTS = "VerifiedCC/Target/OpenFloatTests.lean"
MUTATIONS += [
    dict(id="fabi-sse-from-gpr",
         what="argValsIn: an SSE argument is read from the next INTEGER register",
         file=OPEN,
         hunks=[("  | .sse w :: ss, rs, x :: xs => sseOf w x :: argValsIn ss rs xs\n",
                 "  | .sse w :: ss, r :: rs, xs => sseOf w (r.setWidth 512) :: argValsIn ss rs xs\n")],
         test=(OPEN_FLT_TESTS, "argVals_classes")),
    dict(id="fabi-shared-count",
         what="argValsIn: an SSE argument also uses up an INTEGER register (one count for both classes)",
         file=OPEN,
         hunks=[("  | .sse w :: ss, rs, x :: xs => sseOf w x :: argValsIn ss rs xs\n",
                 "  | .sse w :: ss, rs, x :: xs => sseOf w x :: argValsIn ss rs.tail xs\n")],
         test=(OPEN_FLT_TESTS, "argVals_classes")),
    dict(id="fabi-sse-class",
         what="sseOf: an SSE value is an INTEGER-class ABI value",
         file=OPEN,
         hunks=[("def sseOf (w : Nat) (x : BitVec 512) : AbiVal := .sse w (x.setWidth w)",
                 "def sseOf (w : Nat) (x : BitVec 512) : AbiVal := .mk w (x.setWidth w)")],
         test=(OPEN_FLT_TESTS, "argVals_classes")),
    dict(id="fabi-sse-high",
         what="sseOf: an SSE value is not the register's low bits (it is taken from bit 64 on)",
         file=OPEN,
         hunks=[("def sseOf (w : Nat) (x : BitVec 512) : AbiVal := .sse w (x.setWidth w)",
                 "def sseOf (w : Nat) (x : BitVec 512) : AbiVal := .sse w ((x >>> 64).setWidth w)")],
         test=(OPEN_FLT_TESTS, "argVals_sse_low_bits")),
    dict(id="fabi-xmm-order",
         what="xmmArgs: %xmm1 before %xmm0",
         file=OPEN,
         hunks=[("[z.zmm0, z.zmm1, z.zmm2,", "[z.zmm1, z.zmm0, z.zmm2,")],
         test=(OPEN_FLT_TESTS, "argVals_classes")),
    dict(id="fabi-ret-rax",
         what="retVal: an SSE result is read from rax",
         file=OPEN,
         hunks=[("| .sse w => sseOf w d.zmms.zmm0", "| .sse w => abiOf w d.regs.rax.toBitVec")],
         test=(OPEN_FLT_TESTS, "retVal_sse")),
    dict(id="fabi-fits-total",
         what="AbiSig.fitsRegs: at most six arguments in all, not six INTEGER ones",
         file=OPEN,
         hunks=[("  (sig.args.map (·.gprs)).sum ≤ 6 &&", "  sig.args.length ≤ 6 &&")],
         test=(OPEN_FLT_TESTS, "fitsRegs_counts")),
    dict(id="fabi-fits-sse",
         what="AbiSig.fitsRegs: no bound on the SSE arguments",
         file=OPEN,
         hunks=[("(sig.args.map (·.xmms)).sum ≤ 8 &&", "true &&")],
         test=(OPEN_FLT_TESTS, "fitsRegs_counts")),
    dict(id="fabi-fits-width",
         what="AbiSig.fitsRegs: an argument or result wider than 64 bits fits",
         file=OPEN,
         hunks=[("    (sig.args ++ sig.ret.toList).all (·.ok)", "    true")],
         test=(OPEN_FLT_TESTS, "fitsRegs_counts")),
    dict(id="fabi-extcall-fits",
         what="Step.extCall: a signature that does not fit the registers is called",
         file=OPEN,
         hunks=[("I.ext g = some sig → sig.fitsRegs → I.base.addr g = some s.pc →",
                 "I.ext g = some sig → True → I.base.addr g = some s.pc →")],
         test=(OPEN_FLT_TESTS, "extCall_needs_fit")),
    dict(id="fabi-callin-fits",
         what="Step.callIn: an entry whose signature does not fit the registers is called",
         file=OPEN,
         hunks=[("e ∈ I.entries → I.base.addr e.label = some pc → e.sig.fitsRegs →",
                 "e ∈ I.entries → I.base.addr e.label = some pc → True →")],
         test=(OPEN_FLT_TESTS, "callIn_needs_fit")),
    dict(id="fabi-slot-float",
         what="abiSlot: a floating type is an INTEGER slot",
         file=OPEN,
         hunks=[("  | .float k => (C.abiFmt T k).map fun f => .sse (8 * f.bytes)",
                 "  | .float k => (C.abiFmt T k).map fun f => .int (8 * f.bytes)")],
         test=(OPEN_FLT_TESTS, "abiSlot_types")),
    dict(id="fabi-slot-width",
         what="abiSlot: a float is passed as 64 bits",
         file=OPEN,
         hunks=[("  | .float k => (C.abiFmt T k).map fun f => .sse (8 * f.bytes)",
                 "  | .float k => (C.abiFmt T k).map fun _ => .sse 64")],
         test=(OPEN_FLT_TESTS, "abiSlot_types")),
    dict(id="fabi-slot-ldouble",
         what="abiSlot: long double is an SSE slot",
         file=OPEN,
         hunks=[("  | .float k => (C.abiFmt T k).map fun f => .sse (8 * f.bytes)",
                 "  | .float k => some (.sse (8 * ((C.fltFmt T k).map (·.bytes)).getD 8))")],
         test=(OPEN_FLT_TESTS, "abiSlot_types")),
    # Codex round 1 on PR #151.
    dict(id="fabi-xmm-alias",
         what="xmmArgs: the eighth SSE argument is read from %xmm6",
         file=OPEN,
         hunks=[("z.zmm4, z.zmm5, z.zmm6, z.zmm7]", "z.zmm4, z.zmm5, z.zmm6, z.zmm6]")],
         test=(OPEN_FLT_TESTS, "argVals_full")),
    dict(id="fabi-extcall-total",
         what="Step.extCall: at most six arguments in all",
         file=OPEN,
         hunks=[("  | extCall {s ctl h g sig ra} : I.ext g = some sig → sig.fitsRegs → I.base.addr g = some s.pc →\n",
                 "  | extCall {s ctl h g sig ra} : I.ext g = some sig → sig.fitsRegs → sig.args.length ≤ 6 → I.base.addr g = some s.pc →\n")],
         test=(OPEN_FLT_TESTS, "extCall_full_banks_steps")),
    dict(id="fabi-callin-total",
         what="Step.callIn: at most six arguments in all",
         file=OPEN,
         hunks=[("      e ∈ I.entries → I.base.addr e.label = some pc → e.sig.fitsRegs →\n",
                 "      e ∈ I.entries → I.base.addr e.label = some pc → (e.sig.fitsRegs ∧ e.sig.args.length ≤ 6) →\n")],
         test=(OPEN_FLT_TESTS, "callIn_full_banks_steps")),
    dict(id="fabi-extof-variadic",
         what="extOf: a variadic declaration is intercepted",
         file=OPEN,
         hunks=[("f.type.prototyped && !f.type.variadic && (S.funDefs ⟨none", "f.type.prototyped && (S.funDefs ⟨none")],
         test=(OPEN_FLT_TESTS, "iface_variadic")),
    dict(id="fabi-entries-variadic",
         what="entriesOf: a variadic definition is an entry",
         file=OPEN,
         hunks=[("    if f.type.variadic then none else f.body.bind fun b =>", "    if false then none else f.body.bind fun b =>")],
         test=(OPEN_FLT_TESTS, "iface_variadic")),
    dict(id="fabi-typed-variadic",
         what="Typed.check: a used declaration may be variadic",
         file="VerifiedCCSpec/Frontend/Typed.lean",
         hunks=[("f.symbol || (f.type.prototyped && !f.type.variadic)) &&", "f.symbol || (f.type.prototyped && true)) &&")],
         test=("VerifiedCC/IR/Lc/LowerTests.lean", "typed_decl_variadic")),
    # Codex round 2 on PR #151.
    dict(id="fabi-entries-fit",
         what="entriesOf: an entry whose signature does not fit the registers is listed",
         file=OPEN,
         hunks=[("        if sig.fitsRegs then\n          some { label", "        if true then\n          some { label")],
         test=(OPEN_FLT_TESTS, "iface_entries_fit")),
    dict(id="fabi-agree-xmm-order",
         what="xmmArgs: %xmm1 before %xmm0 (the agreement proof reads the registers by name)",
         file=OPEN,
         hunks=[("[z.zmm0, z.zmm1, z.zmm2,", "[z.zmm1, z.zmm0, z.zmm2,")],
         test=("VerifiedCC/Target/ClassifyAgree.lean", "xmmReg_read")),
    # Codex round 3 on PR #151.
    dict(id="fabi-retval-xmm1",
         what="retVal: an SSE result is read from %xmm1",
         file=OPEN,
         hunks=[("| .sse w => sseOf w d.zmms.zmm0", "| .sse w => sseOf w d.zmms.zmm1")],
         test=("VerifiedCC/Target/ClassifyAgree.lean", "retVal_agree")),
    dict(id="fabi-entries-declared",
         what="entriesOf: an entry's slots are the parameters' declared types, not the types passed",
         file=OPEN,
         hunks=[("      (abiSig S.target (b.params.toList.map (·.incoming.ty)) f.type.ret.ty).bind fun sig =>",
                 "      (abiSig S.target (b.params.toList.map (·.var.type.ty)) f.type.ret.ty).bind fun sig =>")],
         test=(OPEN_FLT_TESTS, "iface_knr_float")),
    dict(id="fabi-callin-ret-int",
         what="Step.callIn: the frame records an INTEGER result slot whatever the entry's",
         file=OPEN,
         hunks=[("ra e.sig.ret :: ctl) h')", "ra (e.sig.ret.map fun s => .int s.width) :: ctl) h')")],
         test=(OPEN_FLT_TESTS, "callIn_sse_ret")),
    # Codex round 4 on PR #151.
    dict(id="fabi-sse-ok-width",
         what="AbiSlot.ok: an SSE slot of any width",
         file=OPEN,
         hunks=[("  | .sse w => w == 32 || w == 64", "  | .sse w => w ≤ 64")],
         test=(OPEN_FLT_TESTS, "fitsRegs_sse_widths")),
    dict(id="fabi-slot-ldbl64",
         what="abiFmt: a binary64 long double has an ABI format (an SSE slot)",
         file="VerifiedCCSpec/C/Float.lean",
         hunks=[("def abiFmt (T : Target) : FloatKind → Option FFmt\n  | .longDouble => none\n",
                 "def abiFmt (T : Target) : FloatKind → Option FFmt\n")],
         test=(OPEN_FLT_TESTS, "abiSlot_ldouble_ldbl64")),
    dict(id="fabi-arity-total",
         what="Boundary.arity: at most six arguments in all",
         file=OPEN,
         hunks=[("  arity : ∀ g sig, I.ext g = some sig → sig.fitsRegs\n",
                 "  arity : ∀ g sig, I.ext g = some sig → sig.fitsRegs ∧ sig.args.length ≤ 6\n")],
         test=("VerifiedCC/Compile/OpenLoadedTests.lean", "full_loaded")),
    dict(id="fabi-entryarity-total",
         what="Boundary.entryArity: at most six arguments in all",
         file=OPEN,
         hunks=[("  entryArity : ∀ e ∈ I.entries, e.sig.fitsRegs\n",
                 "  entryArity : ∀ e ∈ I.entries, e.sig.fitsRegs ∧ e.sig.args.length ≤ 6\n")],
         test=("VerifiedCC/Compile/OpenLoadedTests.lean", "full_loaded")),
    dict(id="fabi-entries-total",
         what="entriesOf: an entry has at most eight arguments in all",
         file=OPEN,
         hunks=[("        if sig.fitsRegs then\n          some { label :=",
                 "        if sig.fitsRegs && sig.args.length ≤ 8 then\n          some { label :=")],
         test=(OPEN_FLT_TESTS, "iface_entries_mixed")),
]

# --- Milestone 3, lane G3 (Open after PR 10 review 4, lane E's findings) ---
MUTATIONS += [
    dict(id="open-callin-addr",
         what="Step.callIn: the event carries address 0, not the address of the entry called",
         file=OPEN,
         hunks=[("(some (.callIn pc.toBitVec.toNat (argVals e.sig.args d') ops))",
                 "(some (.callIn 0 (argVals e.sig.args d') ops))")],
         test=(OPEN_TESTS, "callIn_by_address")),
    dict(id="open-ra-ext",
         what="ForeignRet: the environment's return address may be a foreign function's address, where extCall also fires",
         file=OPEN,
         hunks=[("  (InRanges I.foreignCode ra.toNat ∨ EnvCode I ra.toNat) ∧ ∀ g sig, I.ext g = some sig → I.base.addr g ≠ some (Int64.ofBitVec ra)",
                 "  (InRanges I.foreignCode ra.toNat ∨ EnvCode I ra.toNat) ∧ True")],
         test=(OPEN_TESTS, "callIn_ra_not_ext")),
    dict(id="open-guard-min",
         what="guardMin: no guard below the stack is required",
         file=OPEN,
         hunks=[("def guardMin : Nat := 4096", "def guardMin : Nat := 0")],
         test=(OPEN_TESTS, "boundary_guard")),
    dict(id="open-objs-fit",
         what="objsFit: a foreign object smaller than our units' declaration fits",
         file=OPEN,
         hunks=[("d.name != l || d.func || decide (n ≤ d.size)", "d.name != l || d.func || true")],
         test=(OPEN_TESTS, "objs_too_small")),
    dict(id="open-loaded-objs",
         what="LinkLoaded: the fit of the declared objects is not assumed",
         file=OPEN,
         hunks=[("  objsFit : Open.objsFit L F = true\n", "")],
         test=(OPEN_TESTS, "linkLoaded_objsFit")),
    dict(id="open-ext-proto",
         what="extOf: an old-style declaration (no prototype) gives a foreign signature with no arguments",
         file=OPEN,
         hunks=[("if f.linkage == .external && f.type.prototyped && !f.type.variadic && (S.funDefs",
                 "if f.linkage == .external && !f.type.variadic && (S.funDefs")],
         test=(OPEN_TESTS, "iface_old_decl")),
    dict(id="open-objs-none",
         what="ifaceOf: the declared objects are not listed, so objsFit asks nothing",
         file=OPEN,
         hunks=[("objs := objsOf S, objAligns", "objs := [], objAligns")],
         test=(OPEN_TESTS, "iface_used_decl")),
]


# --- Milestone 3: Typed, void expressions have no value (C17 6.5.15p3, 6.5.17p2, 6.3.2.3p3) ---
TYPED = "VerifiedCCSpec/Frontend/Typed.lean"
LOWER_TESTS = "VerifiedCC/IR/Lc/LowerTests.lean"
MUTATIONS += [
    dict(id="typed1-void-cond",
         what="Typed: a void ?: may have pointer operands, whose value the C semantics keeps (Red.valR) "
              "and the lowering drops",
         file=TYPED,
         hunks=[("      (isVoidTy ty && isVoidTy a.ty && isVoidTy b.ty ||\n",
                 "      (isVoidTy ty ||\n")],
         test=(LOWER_TESTS, "typed_voidCond_operands")),
    dict(id="typed1-void-comma",
         what="Typed: a void comma may have a pointer right operand, whose value the C semantics keeps",
         file=TYPED,
         hunks=[("      (isVoidTy ty && isVoidTy b.ty || (QualType.slice? ty).isSome && tyOf b == QualType.slice? ty)",
                 "      (isVoidTy ty || (QualType.slice? ty).isSome && tyOf b == QualType.slice? ty)")],
         test=(LOWER_TESTS, "typed_voidComma_right")),
    dict(id="typed1-null-void",
         what="Typed: a null pointer constant may be a void expression",
         file=TYPED,
         hunks=[("  | .conv .nullToPointer e _ _ => expr X e && isScalar e && qIsPtr ty",
                 "  | .conv .nullToPointer e _ _ => expr X e && qIsPtr ty")],
         test=(LOWER_TESTS, "typed_null_of_value")),
]

# --- Milestone 3: Typed, the conversions of a compound assignment (C17 6.5.16.2p3) ---
MUTATIONS += [
    dict(id="typed1-compound-conv",
         what="Typed: a compound assignment may carry any conversion kinds (toBool: the C semantics "
              "computes a truth value where the lowering converts by convTo)",
         file=TYPED,
         hunks=[("      (compoundConv c₁ c₂ && !qIsBool l.ty)", "      (!qIsBool l.ty)")],
         test=(LOWER_TESTS, "typed_compound_conv")),
]

# --- Milestone 3, lane C4: the image's area (EnvSpec.imageArea) ---
MUTATIONS += [
    dict(id="c-c4-area-allocbad",
         what="EnvBadOps.allocBad: an allocation meeting the image's area is no contract violation",
         file=C_ENV,
         hunks=[("  | allocBad {m a n ops} : (n = 0 ∨ (∃ i, i < n ∧ A (a + i)) ∨",
                 "  | allocBad {m a n ops} : (n = 0 ∨ False ∨")],
         test=(C_TESTS_R4, "env_alloc_over_unrevealed_bad")),
    dict(id="c-c4-area-envops",
         what="EnvOps.alloc: the environment may allocate over the image's area (the stack, say)",
         file=C_ENV,
         hunks=[("  | alloc {m m' a n ops blk} : 0 < n → (∀ i, i < n → ¬ A (a + i)) →",
                 "  | alloc {m m' a n ops blk} : 0 < n → (∀ i, i < n → True) →")],
         test=(C_TESTS_R4, "env_alloc_over_stack_bad")),
    dict(id="c-c4-area-step",
         what="EnvViolation: the environment's operations are checked without the image's area",
         file=C_STEP,
         hunks=[("  | .extRet r ops => m.EnvBadOps E.imageArea ops ∨",
                 "  | .extRet r ops => m.EnvBadOps EnvSpec.any.imageArea ops ∨")],
         test=(C_TESTS_R4, "env_alloc_area_violation")),
]


# --- Milestone 3, lane A7: contracts do not see Mem.extDefs (Mem.envView) ---
MUTATIONS += [
    dict(id="c-a7-pre-view-call",
         what="CallStep.external: the precondition sees the definitions earlier calls bound (Mem.extDefs)",
         file=C_STEP,
         hunks=[("      (E.contract sym).pre log vs m.envView →", "      (E.contract sym).pre log vs m →")],
         test=(C_TESTS_R4, "ext_pre_blind")),
    dict(id="c-a7-pre-view-mainret",
         what="CStep.mainRet: the precondition of the implicit exit sees the definitions calls bound",
         file=C_CLOSED,
         hunks=[("(.wait [] m) →\n      (E.contract \"exit\").pre log [v] m.envView →",
                 "(.wait [] m) →\n      (E.contract \"exit\").pre log [v] m →")],
         test=(C_TESTS_R4, "main_ret_pre_blind")),
]
# --- Integration round 2: the loaded image's footprint (decision 12) ---
MUTATIONS += [
    dict(id="open-footprint-red",
         what="Open.footprint: the 16 bytes below the stack are not in the loaded image's footprint",
         file=OPEN,
         hunks=[("  (st.stackLo - 16 ≤ x ∧ x < st.top) ∨ ((L.hull .text).1 ≤ x",
                 "  (st.stackLo ≤ x ∧ x < st.top) ∨ ((L.hull .text).1 ≤ x")],
         test=(OPEN_TESTS, "footprint_below_stack")),
    dict(id="open-footprint-code",
         what="Open.footprint: the .text hull (foreign functions our units call) is not in the footprint",
         file=OPEN,
         hunks=[("  (st.stackLo - 16 ≤ x ∧ x < st.top) ∨ ((L.hull .text).1 ≤ x ∧ x < (L.hull .text).2) ∨\n",
                 "  (st.stackLo - 16 ≤ x ∧ x < st.top) ∨\n")],
         test=(OPEN_TESTS, "footprint_code")),
]

# The linked-image check of a linked file (m3-elf): the ELF reader's
# loader view, the model of a file, and the read-back by the asm library's
# decoder and by objdump (docs/design/MUTATIONS.md, *Milestone 3, the
# linked file*).
ELF = "VerifiedCC/Target/Elf.lean"
ELFTESTS = "VerifiedCC/Target/ElfTests.lean"
IMGCHECK = "VerifiedCC/Target/ImageCheck.lean"
DISASM = "VerifiedCC/Target/Disasm.lean"
IMGTESTS = "VerifiedCC/Target/ImageTests.lean"
MUTATIONS += [
    dict(id="elf-seg-write",
         what="File.rawSection: a section is writable only by its own flags, not its segment's PF_W",
         file=ELF,
         hunks=[("write := seg.write, exec := seg.exec,", "write := s.write, exec := seg.exec,")],
         test=(ELFTESTS, "elf_seg_write")),
    dict(id="elf-seg-exec",
         what="File.rawSection: a section is executable only by its own flags, not its segment's PF_X",
         file=ELF,
         hunks=[("write := seg.write, exec := seg.exec,", "write := seg.write, exec := s.exec,")],
         test=(ELFTESTS, "elf_seg_exec")),
    dict(id="elf-pages",
         what="Segment.pages: segments are compared by bytes, not pages, so two sharing a page load",
         file=ELF,
         hunks=[("(s.vaddr / 4096 * 4096, (s.vaddr + s.memsz + 4095) / 4096 * 4096)",
                 "(s.vaddr, s.vaddr + s.memsz)")],
         test=(ELFTESTS, "elf_page_overlap")),
    dict(id="elf-offset",
         what="File.rawSection: a section's file offset is not checked against its segment's mapping",
         file=ELF,
         hunks=[(" || s.offset != seg.offset + (s.addr - seg.vaddr) then", " then")],
         test=(ELFTESTS, "elf_offset")),
    dict(id="elf-nobits",
         what="File.rawSection: a SHT_NOBITS section may lie in its segment's file part",
         file=ELF,
         hunks=[("if s.addr < seg.vaddr + seg.filesz then throw (.nobitsInFile s.name)",
                 "if false then throw (.nobitsInFile s.name)")],
         test=(ELFTESTS, "elf_nobits_in_file")),
    dict(id="elf-interp",
         what="File.isDynamic: a program interpreter alone does not make the file dynamic, so it is read as static",
         file=ELF,
         hunks=[("  f.segments.any (fun g => g.type == PT_INTERP || g.type == PT_DYNAMIC) ||",
                 "  f.segments.any (fun g => g.type == PT_DYNAMIC) ||")],
         test=(ELFTESTS, "elf_interp")),
    dict(id="elf-locals",
         what="File.rawSymbols: local symbols are taken as the image's global symbols",
         file=ELF,
         hunks=[("let gs := f.definedSymbols.filter fun s => s.isGlobal && !f.versionedDynName s",
                 "let gs := f.definedSymbols.filter fun s => !f.versionedDynName s")],
         test=(ELFTESTS, "elf_ok_syms")),
    dict(id="img-reloc-got",
         what="staticRelocTypes: R_X86_64_GOTPCREL is taken as a static relocation",
         file=IMGCHECK,
         hunks=[("def staticRelocTypes : List Nat := [1, 2, 4, 10, 11]",
                 "def staticRelocTypes : List Nat := [1, 2, 4, 9, 10, 11]")],
         test=(IMGTESTS, "reloc_gotpcrel")),
    dict(id="img-subtract",
         what="subtract: a piece inside an earlier one moves the cursor back, so foreign pieces overlap ours",
         file=IMGCHECK,
         hunks=[("if b ≤ cur || hi ≤ a then (out, cur)", "if hi ≤ a then (out, cur)"),
                ("max cur b)) ([], lo)", "b)) ([], lo)")],
         test=(IMGTESTS, "subtract_nested")),
    dict(id="img-place-ambiguous",
         what="place: an anchor naming several symbols of the image is placed at the first",
         file=IMGCHECK,
         hunks=[("    | _ => throw (.anchorAmbiguous u.name l)",
                 "    | s :: _ => pure ({ foreign := false, kind := p.kind, base := s.value, dirs := p.dirs } : Piece)")],
         test=(IMGTESTS, "place_ambiguous")),
    dict(id="dis-decode-cmp",
         what="decodeErrors: the decoder's instruction is not compared with the model's",
         file=DISASM,
         hunks=[("        else if d != want then", "        else if false then")],
         test=(IMGTESTS, "decode_wrong_reg")),
    dict(id="dis-decode-len",
         what="decodeErrors: the decoder's length is not compared with the layout's",
         file=DISASM,
         hunks=[("        if len != n then some (a, s!\"the decoder reads", "        if false then some (a, s!\"the decoder reads")],
         test=(IMGTESTS, "decode_short")),
    dict(id="dis-objdump-missing",
         what="disasmErrors: an instruction objdump does not start is accepted",
         file=DISASM,
         hunks=[("    | [], _ => some (a, \"objdump starts no instruction here\")", "    | [], _ => none")],
         test=(IMGTESTS, "disasm_missing")),
    dict(id="dis-objdump-text",
         what="disasmErrors: objdump's text is not compared with the model's instruction",
         file=DISASM,
         hunks=[("        | .error e, _ => some (a, s!\"objdump reads '{r.text}': {e}\")", "        | .error _, _ => none")],
         test=(IMGTESTS, "disasm_wrong_mnem")),
]

# PR 18's first review: permissions from the segment, the entry point,
# page congruence, section indexes, relocation addresses, coverage by
# interval, non-preemptible anchors, the boundary's addresses, segments in
# the code range, ELF symbol types, and objdump's rows bound to the bytes
# and section checked (docs/design/MUTATIONS.md, *Milestone 3, the linked
# file*).
MUTATIONS += [
    dict(id="elf-perm-exec",
         what="File.rawSection: an SHF_EXECINSTR section may lie in a segment without PF_X",
         file=ELF,
         hunks=[("  if s.exec && !seg.exec then throw", "  if false then throw")],
         test=(ELFTESTS, "elf_seg_perm")),
    dict(id="elf-perm-write",
         what="File.rawSection: an SHF_WRITE section may lie in a segment without PF_W",
         file=ELF,
         hunks=[("  if s.write && !seg.write then throw", "  if false then throw")],
         test=(ELFTESTS, "elf_seg_perm")),
    dict(id="elf-perm-read",
         what="File.rawSection: a section may lie in a segment without PF_R",
         file=ELF,
         hunks=[("  unless seg.read do throw", "  unless true do throw")],
         test=(ELFTESTS, "elf_seg_perm")),
    dict(id="elf-entry",
         what="File.toRawImage: the entry point need not be in an executable section",
         file=ELF,
         hunks=[("  if (R.codeByte f.header.entry).isNone then throw", "  if false then throw")],
         test=(ELFTESTS, "elf_entry")),
    dict(id="elf-page",
         what="parseSegment: p_vaddr and p_offset need be congruent only modulo p_align, not the page",
         file=ELF,
         hunks=[("    if s.vaddr % 4096 != s.offset % 4096 then", "    if false then")],
         test=(ELFTESTS, "seg_page")),
    dict(id="elf-align-pow2",
         what="parseSegment: p_align need not be a power of two",
         file=ELF,
         hunks=[("    if s.align > 1 && s.align &&& (s.align - 1) != 0 then", "    if false then")],
         test=(ELFTESTS, "seg_align_pow2")),
    dict(id="elf-shndx",
         what="parseSymbols: a symbol's ordinary section index may be past the section table",
         file=ELF,
         hunks=[("    if shndx < SHN_LORESERVE && shndx ≥ secs.length then", "    if false then")],
         test=(ELFTESTS, "elf_shndx")),
    dict(id="elf-reloc-section",
         what="parseRelocs: a relocation's address need not be in the section sh_info names",
         file=ELF,
         hunks=[("      unless t.addr ≤ offset && offset < t.addr + t.size do", "      unless true do")],
         test=(ELFTESTS, "reloc_in_section")),
    dict(id="chk-cover",
         what="pieceOk: a piece need not be covered by sections, only every section meeting it of its kind",
         file=LINKCHECK,
         hunks=[("  R.covers p.base p.hi && R.sections.all fun s => !s.meets p.base p.hi || s.kind == some p.kind",
                 "  R.sections.all fun s => !s.meets p.base p.hi || s.kind == some p.kind")],
         test=(LINKTESTS, "check_uncovered_code")),
    dict(id="img-anchor-weak",
         what="place: a weak symbol of the unit may be an anchor",
         file=IMGCHECK,
         hunks=[("    if u.defs.any fun d => d.name == l && d.weak then throw", "    if false then throw")],
         test=(IMGTESTS, "place_weak_anchor")),
    dict(id="img-anchor-binding",
         what="place: a local anchor may match a global symbol of its name",
         file=IMGCHECK,
         hunks=[("s.name == l && s.bind == bind && s.shndx", "s.name == l && s.shndx")],
         test=(IMGTESTS, "place_local")),
    dict(id="img-symtype-object",
         what="symTypeProblems: an object of ours may have any ELF type (STT_NOTYPE)",
         file=IMGCHECK,
         hunks=[("(if d.func then Elf.STT_FUNC else Elf.STT_OBJECT)", "(if d.func then Elf.STT_FUNC else s.type)")],
         test=(IMGTESTS, "symtype_object")),
    dict(id="dis-objdump-section",
         what="disasmErrors: objdump's rows of every section at the address are read, not the image's section's",
         file=DISASM,
         hunks=[(".filter (some ·.sec == sec)", ".filter (fun _ => true)")],
         test=(IMGTESTS, "disasm_other_section")),
    dict(id="dis-objdump-bytes",
         what="disasmErrors: objdump's bytes are not compared with the image's",
         file=DISASM,
         hunks=[("      if some r.bytes != bytesOf R.codeByte a n then", "      if false then")],
         test=(IMGTESTS, "disasm_wrong_bytes")),
]

# PR 18's second review: read-only zero-fill tails, the canonical bound on
# segments, duplicate section names, the string-table scan, compressed
# debug relocations, anchors' sections and bindings, conflicting arities,
# contracts for foreign code labels, and `--` before objdump's file
# (docs/design/MUTATIONS.md, *Milestone 3, the linked file*).
MUTATIONS += [
    dict(id="elf-ro-tail",
         what="File.staticErrors: a segment that is not writable may have a zero-filled tail",
         file=ELF,
         hunks=[("    if !g.write && g.memsz > g.filesz then", "    if false then")],
         test=(ELFTESTS, "elf_ro_tail")),
    dict(id="elf-canonical",
         what="parseSegment: a loadable segment may end above 2^47",
         file=ELF,
         hunks=[("    if s.pages.2 > 2 ^ 47 then throw", "    if false then throw")],
         test=(ELFTESTS, "seg_canonical")),
    dict(id="elf-dup-section",
         what="File.rawSections: a checked section may share its name with another section",
         file=ELF,
         hunks=[("    if (f.sections.filter (·.name == r.name)).length > 1 then", "    if false then")],
         test=(ELFTESTS, "elf_dup_section")),
    dict(id="elf-str-end",
         what="str: a string may run past the end of its table",
         file=ELF,
         hunks=[("    if e < sec.offset + sec.size then", "    if true then")],
         test=(ELFTESTS, "str_unterminated")),
    dict(id="elf-reloc-compressed",
         what="parseRelocs: a relocation of a section that is not allocated (compressed, or at an address) "
              "is checked against the section's address range",
         file=ELF,
         hunks=[("    if t.alloc then\n      unless t.addr ≤ offset", "    if true then\n      unless t.addr ≤ offset")],
         test=(ELFTESTS, "reloc_compressed")),
    dict(id="img-anchor-section",
         what="place: an anchor's piece need not be inside the allocated section its symbol indexes",
         file=IMGCHECK,
         hunks=[("        if t.alloc && t.addr ≤ s.value && s.value + size ≤ t.addr + t.size then", "        if true then")],
         test=(IMGTESTS, "place_section_binding")),
    dict(id="img-anchor-bind-exact",
         what="place: a local anchor may match any binding but STB_GLOBAL (weak, GNU unique)",
         file=IMGCHECK,
         hunks=[("s.name == l && s.bind == bind && s.shndx",
                 "s.name == l && (s.bind == bind || !global && s.bind != Elf.STB_GLOBAL) && s.shndx")],
         test=(IMGTESTS, "place_section_binding")),
    dict(id="img-foreign-conflict",
         what="foreignConflicts: two arities for one foreign function are accepted",
         file=IMGCHECK,
         hunks=[("foreign.any fun g' => g'.name == g.name && g'.arity != g.arity", "foreign.any fun _ => false")],
         test=(IMGTESTS, "foreign_conflict")),
    dict(id="img-contract",
         what="contractProblems: our units may refer to a foreign code label without a contract",
         file=IMGCHECK,
         hunks=[("filter fun l => code.contains l && !foreign.any (·.name == l)", "filter fun _ => false")],
         test=(IMGTESTS, "contract_needed")),
    dict(id="dis-dashdash",
         what="listingArgs: no -- before the file, so a name starting with - is an option",
         file=DISASM,
         hunks=[('"--insn-width=16", "--", if file', '"--insn-width=16", if file')],
         test=(IMGTESTS, "listing_dashdash")),
]

# PR 18's third review: contracts and arities for every name our units
# mention (a call of a unit's own weak function), Linux's program-header
# limit, relocations of
# sections that are not allocated, .bss-only segments past the end of the
# file, section overlap before copying, objdump's prefixes, erased labels
# at exports, and the loader-only check (docs/design/MUTATIONS.md,
# *Milestone 3, the linked file*). `roSegmentProblems`, like
# `segmentProblems`, has no block: every mutant of it breaks its proof
# (`roSegmentProblems_nil`, part of `checkFile_nil`) before a test runs.
MUTATIONS += [
    dict(id="link-r5-mentions",
         what="link: noArity looks only at the names a unit leaves undefined, not a call of its own weak function",
         file=LINK,
         hunks=[("flatMap Component.mentions).eraseDups.filterMap fun l =>",
                 "flatMap Component.refs).eraseDups.filterMap fun l =>")],
         test=(LINKTESTS, "weak_self_call_no_arity")),
    dict(id="img-contract-mentions",
         what="contractProblems: only the names a unit leaves undefined need a contract",
         file=IMGCHECK,
         hunks=[("((ours.flatMap Component.mentions).eraseDups", "((ours.flatMap Component.refs).eraseDups")],
         test=(IMGTESTS, "contract_weak_self")),
    dict(id="elf-phnum-cap",
         what="File.staticErrors: a program-header table of up to 64 KiB (more than the page Linux loads) is accepted",
         file=ELF,
         hunks=[("  if 56 * f.header.phnum > 4096 then", "  if 56 * f.header.phnum > 65536 then")],
         test=(ELFTESTS, "elf_phnum")),
    dict(id="elf-phnum-zero",
         what="File.staticErrors: an executable with no program headers is accepted",
         file=ELF,
         hunks=[("  if f.header.phnum == 0 then throw", "  if false then throw")],
         test=(ELFTESTS, "elf_phnum")),
    dict(id="img-reloc-by-address",
         what="relocProblems: only relocations whose section is allocated are read, so one naming another is lost",
         file=IMGCHECK,
         hunks=[("  ((f.relocs.filter (!unloadedRelocs f ·)).flatMap (·.relocs)).filterMap fun r =>",
                 "  ((f.relocs.filter (!unloadedRelocs f ·)).flatMap fun rs => if ((f.sections[rs.target]?).map (·.alloc)).getD false then rs.relocs "
                 "else []).filterMap fun r =>")],
         test=(IMGTESTS, "reloc_by_address")),
    dict(id="elf-bss-offset",
         what="parseSegment: a segment with no file contents must have its offset inside the file",
         file=ELF,
         hunks=[("    if s.filesz > 0 && s.offset + s.filesz > b.size then", "    if s.offset + s.filesz > b.size then")],
         test=(ELFTESTS, "seg_bss_offset")),
    dict(id="elf-section-overlap",
         what="File.sectionOverlapErrors: overlapping allocated sections are copied before the overlap is found",
         file=ELF,
         hunks=[("    if t.addr < s.addr + s.size then throw (.sectionsOverlap", "    if false then throw (.sectionsOverlap")],
         test=(ELFTESTS, "elf_section_overlap")),
    dict(id="dis-prefixes",
         what="prefixesOk: objdump may print a prefix the model's instruction does not have",
         file=DISASM,
         hunks=[("    pfx.all (allowed.contains ·) && pfx.eraseDups.length", "    true && pfx.eraseDups.length")],
         test=(IMGTESTS, "disasm_prefix")),
    dict(id="dis-prefixes-twice",
         what="prefixesOk: objdump may print an allowed prefix twice",
         file=DISASM,
         hunks=[("pfx.eraseDups.length == pfx.length &&", "true &&")],
         test=(IMGTESTS, "prefixes_flags")),
    dict(id="img-fetch-erased",
         what="fetchOk: the empty data of an erased weak label at an export's address makes it unfetchable",
         file=IMGCHECK,
         hunks=[("| .byteArray arr => arr.isEmpty | _ => false) &&", "| .byteArray arr => arr.isEmpty && false | _ => false) &&")],
         test=(IMGTESTS, "export_erased_alias")),
    dict(id="img-loader-start",
         what="loaderProblems: the loader-only check does not check the startup symbol",
         file=IMGCHECK,
         hunks=[("    startProblems f.definedSymbols f.header.entry start ++", "    [] ++")],
         test=(ELFTESTS, "loader_only")),
]

# PR 18's fourth review: direct branch targets in modelled code, a
# contract for every foreign callee, weak ties the image cannot settle,
# PN_XNUM, objdump's xchg for a two-byte nop, the ELF type of the winner
# of two of our definitions, and `@` image names (docs/design/MUTATIONS.md,
# *Milestone 3, the linked file*). The string-table name cache has no
# block: it changes no result, only the memory used.
MUTATIONS += [
    dict(id="img-call-target",
         what="callTargetProblems: a branch to any address with a value passes, a foreign data object's included",
         file=IMGCHECK,
         hunks=[("if extAddrs.contains pc || fetch pc then none", "if extAddrs.contains pc || true then none")],
         test=(IMGTESTS, "call_target")),
    dict(id="img-call-target-ext",
         what="callTargetProblems: a branch to a declared foreign function is refused",
         file=IMGCHECK,
         hunks=[("if extAddrs.contains pc || fetch pc then none", "if false || fetch pc then none")],
         test=(IMGTESTS, "call_target")),
    dict(id="img-branch-targets",
         what="branchTargets: a call's or jmp's .rel operand is not a branch target",
         file=IMGCHECK,
         hunks=[("    if c == .branch then X86Asm.X86.constLabels e else []", "    if false then X86Asm.X86.constLabels e else []")],
         test=(IMGTESTS, "call_target")),
    dict(id="img-callee-contract",
         what="foreignCodeLabels: a foreign callee outside code needs no contract",
         file=IMGCHECK,
         hunks=[("(R.codeByte s.value).isSome || callees.contains s.name", "(R.codeByte s.value).isSome || false")],
         test=(IMGTESTS, "contract_callee_data")),
    dict(id="img-weak-tie",
         what="weakTies: a weak definition of ours losing to a weak foreign one passes",
         file=IMGCHECK,
         hunks=[("(fsyms.filter fun s => s.weak && weakOurs.contains s.name)", "(fsyms.filter fun s => false && weakOurs.contains s.name)")],
         test=(IMGTESTS, "weak_tie")),
    dict(id="img-weak-tie-strong",
         what="weakTies: a weak definition of ours losing to a strong foreign one is refused too",
         file=IMGCHECK,
         hunks=[("(fsyms.filter fun s => s.weak && weakOurs.contains s.name)", "(fsyms.filter fun s => weakOurs.contains s.name)")],
         test=(IMGTESTS, "weak_tie")),
    dict(id="elf-xnum",
         what="File.staticErrors: e_phnum = PN_XNUM, with the count in section 0, is accepted",
         file=ELF,
         hunks=[("  if f.header.phXnum then", "  if false then")],
         test=(ELFTESTS, "elf_xnum")),
    dict(id="elf-xnum-flag",
         what="parseHeader: PN_XNUM is not recorded once the count is read from section 0",
         file=ELF,
         hunks=[("phXnum := le b 56 2 == 0xffff }", "phXnum := false }")],
         test=(ELFTESTS, "elf_xnum")),
    dict(id="dis-nop-xchg",
         what="nopXchgOk: objdump's xchg of two different registers passes as the model's two-byte nop",
         file=DISASM,
         hunks=[('ops == [.reg "ax", .reg "ax"]', "(match ops with | [.reg _, .reg _] => true | _ => false)")],
         test=(IMGTESTS, "nop_xchg")),
    dict(id="img-symtype-winner",
         what="symTypeProblems: the first definition of a name is compared, not the link model's winner",
         file=IMGCHECK,
         hunks=[("    match winner cs l, syms.find? (fun s => s.name == l && s.isGlobal) with",
                 "    match (defsOf cs l).head?, syms.find? (fun s => s.name == l && s.isGlobal) with")],
         test=(IMGTESTS, "symtype_shared_addr")),
    dict(id="dis-at-path",
         what="listingArgs: an image name starting with @ is passed as is (objdump reads a response file)",
         file=DISASM,
         hunks=[('if file.startsWith "@" then "./" ++ file else file]', 'file]')],
         test=(IMGTESTS, "listing_at")),
]

# PR 18's fifth review: direct branches resolved at their addresses, only
# `xchg %ax,%ax` for the two-byte nop, overlapping relocation tables, the
# relocations of a section that is not loaded, the ELF type of the link
# model's winner, and the duplicate-name check by hash set
# (docs/design/MUTATIONS.md, *Milestone 3, the linked file*). The call of
# `relocOverlapErrors` in `Elf.parse` is covered by tests/link-image.sh
# only (`reldup`), since no Lean test builds a file with relocation tables.
MUTATIONS += [
    dict(id="img-call-dest-label",
         what="branchDests: a call's or jmp's destination is its operand's label's address, not the operand's value",
         file=IMGCHECK,
         hunks=[("[(hi + ·) <$> constValueWith addr lo hi c]", "((X86Asm.X86.constLabels c).map addr)")],
         test=(IMGTESTS, "call_dest")),
    dict(id="img-const-add",
         what="constValue: the right operand of an addition (helper+1's addend) is dropped",
         file=IMGCHECK,
         hunks=[("  | .add a b => do pure ((← constValueWith addr lo hi a) + (← constValueWith addr lo hi b))",
                 "  | .add a _ => constValueWith addr lo hi a")],
         test=(IMGTESTS, "call_dest")),
    dict(id="img-call-dest-none",
         what="callTargetProblems: a branch whose destination has no value passes",
         file=IMGCHECK,
         hunks=[("        | none => some (.callTarget a (branchTargets i) none)", "        | none => none")],
         test=(IMGTESTS, "call_dest")),
    dict(id="img-jcc-dest",
         what="branchDests: a jcc's or jrcxz's destination is not checked",
         file=IMGCHECK,
         hunks=[("  | .regular _ _ (.jcc _ l) _ | .regular _ _ (.jrcxz l) _ => [addr l]",
                 "  | .regular _ _ (.jcc _ _) _ | .regular _ _ (.jrcxz _) _ => []")],
         test=(IMGTESTS, "call_dest")),
    dict(id="dis-nop-xchg-self",
         what="nopXchgOk: any self-exchange (xchg %ecx,%ecx, no nop) passes as the model's two-byte nop",
         file=DISASM,
         hunks=[('ops == [.reg "ax", .reg "ax"]', "(match ops with | [.reg a, .reg b] => a == b | _ => false)")],
         test=(IMGTESTS, "nop_xchg_self")),
    dict(id="dis-nop-xchg-len",
         what="nopXchgOk: xchg %ax,%ax passes for a nop of any length",
         file=DISASM,
         hunks=[('k == 2 && mnem == "xchg"', 'mnem == "xchg"')],
         test=(IMGTESTS, "nop_xchg_self")),
    dict(id="elf-reloc-overlap",
         what="relocOverlapErrors: overlapping relocation tables are accepted",
         file=ELF,
         hunks=[("    if t.offset < r.offset + r.size then", "    if false then")],
         test=(ELFTESTS, "reloc_overlap")),
    dict(id="elf-reloc-overlap-empty",
         what="relocOverlapErrors: an empty relocation table inside another is refused",
         file=ELF,
         hunks=[("Link.sortBy (·.offset) (relas.filter (·.size > 0))", "Link.sortBy (·.offset) relas")],
         test=(ELFTESTS, "reloc_overlap")),
    dict(id="img-unloaded-relocs",
         what="relocProblems: a debug section's relocations at our addresses are read as ours",
         file=IMGCHECK,
         hunks=[("((f.relocs.filter (!unloadedRelocs f ·)).flatMap (·.relocs))", "((f.relocs).flatMap (·.relocs))")],
         test=(IMGTESTS, "reloc_unloaded")),
    dict(id="img-unloaded-name",
         what="unloadedRelocs: a relocation section of another name naming a debug section is left out",
         file=IMGCHECK,
         hunks=[('rs.name == ".rela" ++ t.name &&', "true &&")],
         test=(IMGTESTS, "reloc_unloaded")),
    dict(id="img-unloaded-alloc",
         what="unloadedRelocs: the relocations of an allocated section of the right name are left out",
         file=IMGCHECK,
         hunks=[("    !t.alloc && t.type != 0 &&", "    t.type != 0 &&")],
         test=(IMGTESTS, "reloc_unloaded")),
    dict(id="img-unloaded-null",
         what="unloadedRelocs: a relocation section naming an SHT_NULL section is left out",
         file=IMGCHECK,
         hunks=[("    !t.alloc && t.type != 0 &&", "    !t.alloc &&")],
         test=(IMGTESTS, "reloc_unloaded")),
    dict(id="img-unloaded-range",
         what="unloadedRelocs: a relocation outside its debug section's addresses is left out",
         file=IMGCHECK,
         hunks=[("rs.relocs.all fun r => t.addr ≤ r.offset && r.offset < t.addr + t.size", "true")],
         test=(IMGTESTS, "reloc_unloaded")),
    dict(id="img-unloaded-compressed",
         what="unloadedRelocs: a compressed debug section's relocations are checked against its compressed size",
         file=IMGCHECK,
         hunks=[("(t.flags &&& Elf.SHF_COMPRESSED != 0 ||", "(false ||")],
         test=(IMGTESTS, "reloc_unloaded")),
    dict(id="img-symtype-foreign-winner",
         what="symTypeProblems: a name a foreign definition wins is checked against our losing declaration",
         file=IMGCHECK,
         hunks=[("      if (cs[i]?.map (·.foreign)).getD true then none", "      if false then none")],
         test=(IMGTESTS, "symtype_object")),
    dict(id="elf-dup-seen",
         what="File.rawSymbols: the names seen are not recorded, so a duplicate global symbol passes",
         file=ELF,
         hunks=[("    if seen.contains s.name then throw (.duplicateSymbol s.name)\n    seen := seen.insert s.name\n    out := out.push\n",
                 "    if seen.contains s.name then throw (.duplicateSymbol s.name)\n    seen := seen\n    out := out.push\n")],
         test=(ELFTESTS, "elf_dup_global")),
]

# The source directory of the `Tests` library (lakefile.toml): its modules
# are named from there.
TESTS_SRC = "tests/lean/"


# --- Milestone 3, lane A15: objects of the startup memory have positive sizes (C17 6.2.6.1p2) ---
MUTATIONS += [
    dict(id="c-env-static-size",
         what="EnvStatic: the environment's own static storage may have size 0 (an object is one or more bytes)",
         file=C_PROG,
         hunks=[("blk.born = 0 ∧ blk.died = none ∧ 0 < blk.size", "blk.born = 0 ∧ blk.died = none")],
         test=(C_TESTS_R1, "env_static_zero_size")),
]

# --- Milestone 3, lane A15: globals of positive size (C17 6.7.6.2p1) ---
MUTATIONS += [
    dict(id="typed1-global-size",
         what="Typed.check: a global needs only a size, so int a[0] (size 0, a constraint violation) is accepted",
         file=TYPED,
         hunks=[("(C.objSize Target.x86_64_linux p.composites g.type.ty).any (0 < ·)",
                 "(C.objSize Target.x86_64_linux p.composites g.type.ty).isSome")],
         test=(LOWER_TESTS, "typed_global_size")),
]


# --- Milestone 3, integration J: used declarations and call types are prototyped (Typed) ---
MUTATIONS += [
    dict(id="typed1-decl-proto",
         what="Typed.check: a used declaration need not be prototyped (the lowered declaration of an int g(); "
              "has no arguments, whatever the call's signature: Lc's ExtSigOK does not follow from C's check)",
         file=TYPED,
         hunks=[("    | none => !(C.usedSyms p).contains f.symbol || (f.type.prototyped && !f.type.variadic)",
                 "    | none => !(C.usedSyms p).contains f.symbol || (true && !f.type.variadic)")],
         test=(LOWER_TESTS, "typed_decl_proto")),
    dict(id="typed1-funtype-proto",
         what="Typed.funTypeOk: a function type need not be prototyped",
         file=TYPED,
         hunks=[("  f.prototyped && f.params.all (fun q => (QualType.slice? q).isSome) &&",
                 "  true && f.params.all (fun q => (QualType.slice? q).isSome) &&")],
         test=(LOWER_TESTS, "typed_funType_proto")),
]


# Integration round 3: the loader assumption's stack alignment
# (`X64.Loaded.stackAlign`, the psABI's page size and process-entry rsp).
MUTATIONS += [
    dict(id="loaded-top-align8",
         what="Loaded.stackAlign: top need only be 8-byte aligned",
         file=X64,
         hunks=[("  stackAlign : I.stackLo % 16 = 0 ∧ I.top % 16 = 0", "  stackAlign : I.stackLo % 16 = 0 ∧ I.top % 8 = 0")],
         test=(TGTTESTS, "unaligned_stack_not_loaded")),
    dict(id="loaded-lo-align8",
         what="Loaded.stackAlign: stackLo need only be 8-byte aligned",
         file=X64,
         hunks=[("  stackAlign : I.stackLo % 16 = 0 ∧ I.top % 16 = 0", "  stackAlign : I.stackLo % 8 = 0 ∧ I.top % 16 = 0")],
         test=(TGTTESTS, "unaligned_stackLo_not_loaded")),
]

# Integration round 3: the foreign definitions of the declarations
# (`Open.declsFit`, C17 6.2.7p2, 6.7.5p7).
MUTATIONS += [
    dict(id="decls-align",
         what="declsFit: a declared object's address need not be a multiple of its alignment",
         file=OPEN,
         hunks=[("    | some a => decide (a % al = 0) &&\n", "    | some a => true &&\n")],
         test=(OPEN_TESTS, "decls_misaligned")),
    dict(id="decls-size",
         what="declsFit: a declared object need only start inside a foreign piece",
         file=OPEN,
         hunks=[("decide (p.base ≤ a) && decide (a + n ≤ p.hi)) &&", "decide (p.base ≤ a) && decide (a ≤ p.hi)) &&")],
         test=(OPEN_TESTS, "decls_too_large")),
    dict(id="decls-kind",
         what="declsFit: a declared object may lie in foreign code",
         file=OPEN,
         hunks=[("L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) && decide (a + n ≤ p.hi)) &&",
                 "L.pieces.any (fun p => p.foreign && decide (p.base ≤ a) && decide (a + n ≤ p.hi)) &&")],
         test=(OPEN_TESTS, "decls_in_text")),
    dict(id="decls-func",
         what="declsFit: a declared object's symbol may be a function",
         file=OPEN,
         hunks=[("        L.symbols.any (fun d => d.name == l && !d.func)\n", "        true\n")],
         test=(OPEN_TESTS, "decls_func_symbol")),
    dict(id="decls-disjoint",
         what="declsFit: two declared objects may overlap",
         file=OPEN,
         hunks=[("    | some a, some a' => decide (a + n ≤ a') || decide (a' + n' ≤ a)\n",
                 "    | some _, some _ => true\n")],
         test=(OPEN_TESTS, "decls_overlap")),
    dict(id="decls-extern",
         what="declsFit: an external may lie outside foreign code",
         file=OPEN,
         hunks=[("    | some a => L.pieces.any fun p => p.foreign && p.kind == .text && decide (p.base ≤ a) && decide (a < p.hi)\n",
                 "    | some _ => true\n")],
         test=(OPEN_TESTS, "decls_extern_not_text")),
    dict(id="decls-ext",
         what="declsFit: only the externals, not the interface's declared foreign functions, must lie in foreign code",
         file=OPEN,
         hunks=[("  ((F.ext.map (·.1) ++ L.externs.map (·.1)).all fun g =>", "  ((L.externs.map (·.1)).all fun g =>")],
         test=(OPEN_TESTS, "decls_ext_not_text")),
    dict(id="decls-loaded",
         what="LinkLoaded: the placement of the declarations' foreign definitions is not assumed",
         file=OPEN,
         hunks=[("  declsFit : Open.declsFit L F = true\n", "")],
         test=(OPEN_TESTS, "linkLoaded_declsFit")),
]

# Integration round 3: the pieces lie above address 0 and apart from the
# stack (`Link.LinkLoaded.pieces`, psABI 3.3.2, 3.3.4).
MUTATIONS += [
    dict(id="link-pieces-zero",
         what="LinkLoaded.pieces: a piece may lie at address 0",
         file=LINK,
         hunks=[("  pieces : ∀ p ∈ L.pieces, 0 < p.base ∧ (p.hi ≤ st.guardLo ∨ st.top ≤ p.base)",
                 "  pieces : ∀ p ∈ L.pieces, (p.hi ≤ st.guardLo ∨ st.top ≤ p.base)")],
         test=(LINKTESTS, "atZero_not_loaded")),
    dict(id="link-pieces-stack",
         what="LinkLoaded.pieces: a piece may overlap the stack",
         file=LINK,
         hunks=[("  pieces : ∀ p ∈ L.pieces, 0 < p.base ∧ (p.hi ≤ st.guardLo ∨ st.top ≤ p.base)",
                 "  pieces : ∀ p ∈ L.pieces, 0 < p.base")],
         test=(LINKTESTS, "onStack_not_loaded")),
]


# --- Milestone 3, lane E6: one base per section in the link premise ---
MAIN_CORR = "VerifiedCCSpec/Correctness.lean"
MAIN_COMPOSE = "Main/Compose.lean"
MUTATIONS += [
    dict(id="main-e6-bases-per-section",
         what="LinkedFrom: a unit's base list may be shorter than its sections (Object.component drops the rest)",
         file=MAIN_CORR,
         hunks=[("      b.length = o.sections.length ∧\n", "      b.length ≤ o.sections.length ∧\n")],
         test=(MAIN_COMPOSE, "linkedFromObj_of")),
]


# Integration round 3: the statements place each section at a multiple of
# its alignment (`LinkedFrom`), which the linked-image check checks
# (`LinkCheck.alignErrors`).
MUTATIONS += [
    dict(id="main-bases-aligned",
         what="LinkedFrom: a section may be placed off its alignment",
         file=MAIN_CORR,
         hunks=[("        base % s.align = 0) ∧", "        True) ∧")],
         test=(MAIN_COMPOSE, "linkedFromObj_of")),
    dict(id="linkcheck-align-unchecked",
         what="alignErrors: a misaligned section passes",
         file=LINKCHECK,
         hunks=[("  placed.filterMap fun (al, base) => if base % al == 0 then none else some (.misaligned base)",
                 "  placed.filterMap fun (_, base) => if true then none else some (.misaligned base)")],
         test=(LINKTESTS, "misaligned_section_rejected")),
]

# Integration round 3: the interface intercepts only the foreign functions
# the units use, with at most six parameters (`Open.extOf`), so the loader
# assumption `Boundary.arity` is not vacuous for an unused header
# declaration.
MUTATIONS += [
    dict(id="extof-unused",
         what="extOf: an unused declaration is intercepted",
         file=OPEN,
         hunks=[("        (C.usedSyms P).contains f.symbol then", "        true then")],
         test=(OPEN_TESTS, "iface_two_units")),
    dict(id="extof-arity",
         what="extOf: a declaration with more than six parameters is intercepted",
         file=OPEN,
         hunks=[("        if sig.fitsRegs then some (f.symbol, sig) else none", "        if true then some (f.symbol, sig) else none")],
         test=(OPEN_TESTS, "iface_seven_params")),
]

# Integration round 3: a function with internal linkage must be defined
# (Slice.checkStaticDecl, C17 6.9p3).
MUTATIONS += [
    dict(id="s1-static-decl",
         what="Slice.checkStaticDecl: a static function declared and never defined is accepted",
         file=SLICE,
         hunks=[("  if f.linkage != .external && f.body.isNone && used.contains f.symbol then",
                 "  if false then")],
         test=(INTAKE_TESTS, "static_undefined_rejected")),
]

# --- Milestone 3, lane E6: the environment allocates no read-only byte ---
MUTATIONS += [
    dict(id="open-e6-alloc-readonly",
         what="Open.Ops.alloc: the environment may allocate the image's read-only bytes",
         file=OPEN,
         hunks=[("(byte m x).isSome ∧ ¬ I.base.ReadOnlyAt x) →", "(byte m x).isSome ∧ True) →")],
         test=(OPEN_TESTS, "alloc_not_readOnly")),
]


# --- Milestone 3, lane E6: our modifiable objects lie outside the
#     read-only data (trusted, Target/Link.lean) ---
MUTATIONS += [
    dict(id="link-e6-readonly-object",
         what="link: an object our unit may modify may overlap the read-only data",
         file=LINK,
         hunks=[("        if a.toBitVec.toNat + n ≤ (L.hull .rodata).1 ∨ (L.hull .rodata).2 ≤ a.toBitVec.toNat then none",
                 "        if True then none")],
         test=(LINKTESTS, "writable_in_rodata_rejected")),
]


# --- Milestone 3, lane A22: a call's type is compatible with its callee's declaration (Typed) ---
MUTATIONS += [
    dict(id="typed1-callee-compat",
         what="Typed.calleeCompat: a call's function type need not be compatible with the callee's declaration "
              "(the lowered direct call's signature is not its declaration's)",
         file=TYPED,
         hunks=[("    | some d => C.funCompat d.type fty", "    | some _ => true")],
         test=(LOWER_TESTS, "typed_callee_compat")),
]


# --- Milestone 3, StartBlocksPiece: a used declaration has a function type of the slice ---
MUTATIONS += [
    dict(id="typed1-used-decl-slice",
         what="Typed.usedDeclsOk: a used function declaration may have any type, so Lower.unit may drop it "
              "from decls (sigOf? none) and the environment's function block is no declaration of the units",
         file=TYPED,
         hunks=[("f.body.isSome || !(C.usedSyms p).contains f.symbol || sliceSig f.type\n",
                 "f.body.isSome || !(C.usedSyms p).contains f.symbol || true\n")],
         test=(LOWER_TESTS, "typed_usedDecl_slice")),
]

# Every global's alignment is a positive power of two (`Typed.alignPow2`,
# docs/design/MUTATIONS.md, *Milestone 3, the bridge's startup*).
MUTATIONS += [
    dict(id="typed1-align-pow2",
         what="Bounds.checkAlign: any alignment passes, so an unused declaration of alignment 3 beside one of 2 "
              "leaves no startup block (C.InitBlock.objEnv)",
         file="VerifiedCCSpec/Frontend/Bounds.lean",
         hunks=[("  if decide (0 < g.align) && 2 ^ Nat.log2 g.align == g.align then #[] else\n",
                 "  if true then #[] else\n")],
         test=(LOWER_TESTS, "typed_align_pow2")),
]

# --- PR 21, round 1: Typed's size requirement is on the defined or used
#     objects only (trusted, Frontend/Typed.lean) ---
MUTATIONS += [
    dict(id="typed1-size-all-globals",
         what="Typed.check: every global, an unused declaration included, needs a type of positive size "
              "(an unused double or int[] declaration stops compilation)",
         file=TYPED,
         hunks=[("  (p.globals.toList.filter fun g => g.status != .declaration || (C.usedSyms p).contains g.symbol).all",
                 "  (p.globals.toList.filter fun g => true || (C.usedSyms p).contains g.symbol).all")],
         test=(LOWER_TESTS, "typed_unused_decl_unsized")),
]

# --- PR 21, round 1: the environment's objects are the live symbols'
#     declarations, incomplete ones' alignments included (trusted,
#     Target/Open.lean) ---
MUTATIONS += [
    dict(id="objsof-unused-decl",
         what="Open.objsOf: an object only declared, and used by no unit, is listed (declsFit then asks a "
              "foreign definition of it, and a normal link fails)",
         file=OPEN,
         hunks=[("S.syms.contains ⟨none, g.symbol⟩ then\n      (C.objSize S.target P.composites g.type.ty).map",
                 "true then\n      (C.objSize S.target P.composites g.type.ty).map")],
         test=(OPEN_TESTS, "iface_old_decl")),
    dict(id="declsfit-objaligns",
         what="Open.declsFit: the address of an object is not checked against the alignment of its "
              "incomplete declarations (objAligns)",
         file=OPEN,
         hunks=[("    | some a => decide (a % al = 0)\n    | none => false)",
                 "    | some _ => true\n    | none => false)")],
         test=(OPEN_TESTS, "decls_incomplete_misaligned")),
    dict(id="ifaceof-objaligns",
         what="Open.ifaceOf: no incomplete declaration's alignment is listed (objAligns := [])",
         file=OPEN,
         hunks=[("objs := objsOf S, objAligns := objAlignsOf S,\n", "objs := objsOf S, objAligns := [],\n")],
         test=(OPEN_TESTS, "iface_incomplete_align")),
]

# --- PR 21, round 1: the compiled unit's writable objects reach the link
#     (Backend/X64/Emit.lean, Obj.lean) ---
OBJ = "VerifiedCCSpec/Target/X64/Obj.lean"
LINK_PIPE_TESTS = "VerifiedCC/Compile/LinkPipelineTests.lean"
MUTATIONS += [
    dict(id="obj-component-writable",
         what="Object.component: the link component has no writable objects",
         file=OBJ,
         hunks=[("  writable := o.writable", "  writable := []")],
         test=(LINK_PIPE_TESTS, "rw_main_writable_link")),
]

# --- PR 21, round 1: the linked-image check asks each of our pieces'
#     alignment of its placement (Target/ImageCheck.lean, Driver/CUnit.lean) ---
MUTATIONS += [
    dict(id="imagecheck-no-align",
         what="ImageCheck.model: our pieces' alignment is not checked (no alignErrors of placements)",
         file=IMGCHECK,
         hunks=[("    weakTies fsyms weakOurs ++ symTypeProblems syms (ours ++ [fc]) ++\n"
                 "    (alignErrors (placements units ours)).map .image\n",
                 "    weakTies fsyms weakOurs ++ symTypeProblems syms (ours ++ [fc])\n")],
         test=(IMGTESTS, "model_piece_align")),
]
# Lane T (totality): a static function without a body is rejected whatever
# its `definition` field says (Slice.checkStaticDecl).
MUTATIONS += [
    dict(id="s1-static-bodyless",
         what="Slice.checkStaticDecl: a static function without a body whose definition field claims one is accepted",
         file=SLICE,
         hunks=[("  if f.linkage != .external && f.body.isNone && used.contains f.symbol then",
                 "  if f.linkage != .external && f.body.isNone && f.definition == .none && used.contains f.symbol then")],
         test=(INTAKE_TESTS, "static_bodyless_rejected")),
]


# --- Lane T: the frame-offset mutations frame-ldrsp-movimm and frame-strsp-movimm
#     were retired with lean-verified-asm 076f3f98, which prints `2 ^ 63`, so a
#     single movImm is now a valid alternative (PR #66). ---


# Lane T (totality): the first slice's symbol names (Frontend/Names.lean)
# and object sizes (Frontend/Bounds.lean), the implementation limits of
# Main.TotalIntakeStatement, against tests/lean/IntakeTests.lean.
NAMES = "VerifiedCCSpec/Frontend/Names.lean"
BOUNDS = "VerifiedCCSpec/Frontend/Bounds.lean"
MUTATIONS += [
    dict(id="names1-reserved",
         what="Names.nameOk: _GLOBAL_OFFSET_TABLE_ (the assembler's GOT) is taken as a symbol",
         file=NAMES,
         hunks=[("  isIdent s && !reservedNames.contains s && !s.startsWith reservedPrefix",
                 "  isIdent s && !s.startsWith reservedPrefix")],
         test=(INTAKE_TESTS, "names_got_rejected")),
    dict(id="names1-ident",
         what="Names.nameOk: any __asm__ label (.Lx, a.b) is taken as a symbol",
         file=NAMES,
         hunks=[("  isIdent s && !reservedNames.contains s && !s.startsWith reservedPrefix",
                 "  !reservedNames.contains s && !s.startsWith reservedPrefix")],
         test=(INTAKE_TESTS, "names_label_rejected")),
    dict(id="names1-prefix",
         what="Names.nameOk: a symbol may start with the compiler's label prefix __vcc_",
         file=NAMES,
         hunks=[("  isIdent s && !reservedNames.contains s && !s.startsWith reservedPrefix",
                 "  isIdent s && !reservedNames.contains s")],
         test=(INTAKE_TESTS, "names_vcc_rejected")),
    dict(id="names1-distinct",
         what="Names.check: two entities of the unit may share a symbol",
         file=NAMES,
         hunks=[("  (if (allSyms p).Nodup then #[] else", "  (if true then #[] else")],
         test=(INTAKE_TESTS, "names_distinct_rejected")),
    dict(id="names1-init",
         what="Names.names: the symbols an initialiser takes the address of are not checked",
         file=NAMES,
         hunks=[("  (keptGlobals p).flatMap (fun g => (g.symbol, g.loc) :: (initSyms g).map (·, g.loc)) ++",
                 "  (keptGlobals p).flatMap (fun g => [(g.symbol, g.loc)]) ++")],
         test=(INTAKE_TESTS, "names_init_rejected")),
    dict(id="names1-kept",
         what="Names.keptFunctions: an unused declaration's name is checked (stronger than the checker)",
         file=NAMES,
         hunks=[("  p.functions.toList.filter fun f => f.body.isSome || (C.usedSyms p).contains f.symbol",
                 "  p.functions.toList")],
         test=(INTAKE_TESTS, "names_unused_decl_accepted")),
    dict(id="bounds1-size",
         what="Bounds.maxObjSize: objects of 2^62 bytes are in the slice",
         file=BOUNDS,
         hunks=[("def maxObjSize : Nat := 2 ^ 62", "def maxObjSize : Nat := 2 ^ 62 + 1")],
         test=(INTAKE_TESTS, "bounds_size_rejected")),
    dict(id="bounds1-init",
         what="Bounds.checkGlobal: an initialiser's length is not bounded",
         file=BOUNDS,
         hunks=[("     | some i => if (i.flat.toList.map itemLen).sum < maxObjSize then #[] else",
                 "     | some i => if true then #[] else")],
         test=(INTAKE_TESTS, "bounds_init_rejected")),
    dict(id="bounds1-kept",
         what="Bounds.checkGlobal: an unused declaration's size is bounded (it is no object of the unit)",
         file=BOUNDS,
         hunks=[("  if g.status != .declaration || (VerifiedCC.C.usedSyms p).contains g.symbol then",
                 "  if true then")],
         test=(INTAKE_TESTS, "bounds_unused_decl_accepted")),
    dict(id="bounds1-used-decl",
         what="Bounds.check: a used declaration that is never called is not bounded to six parameters",
         file=BOUNDS,
         hunks=[("      if (VerifiedCC.C.usedSyms p).contains f.symbol then\n", "      if false then\n")],
         test=(INTAKE_TESTS, "bounds_used_decl_rejected")),
]

# Lane T (totality): a function without a body and with no linkage (an
# AST the frontend never gives, C17 6.2.2) is rejected like a static one.
MUTATIONS += [
    dict(id="s1-nolink-bodyless",
         what="Slice.checkStaticDecl: a bodyless function with no linkage is accepted (its internal symbol has no definition)",
         file=SLICE,
         hunks=[("  if f.linkage != .external && f.body.isNone && used.contains f.symbol then",
                 "  if f.linkage == .internal && f.body.isNone && used.contains f.symbol then")],
         test=(INTAKE_TESTS, "nolink_bodyless_rejected")),
]

# --- PR 21, round 2: the statements' initial states match the loaded image ---
MUTATIONS += [
    dict(id="imagemem-envstatic",
         what="ImageMem: a startup memory with blocks of the environment's own static storage matches the "
              "image, so the safety premise asks safety of states unrelated to it",
         file=MAIN_CORR,
         hunks=[("  m.next = (srcOf units).syms.length ∧\n", "  True ∧\n")],
         test=("tests/lean/ImageStartTests.lean", "env_static_not_image")),
]

# --- PR 21, round 2: the linked-image check carries the C units' interface ---
MUTATIONS += [
    dict(id="objsfit-size-image",
         what="objsFit: a foreign object smaller than our units' declaration fits (seen by the linked-image check)",
         file=OPEN,
         hunks=[("d.name != l || d.func || decide (n ≤ d.size)", "d.name != l || d.func || true")],
         test=(IMGTESTS, "iface_fit_checked")),
    dict(id="declsfit-align-image",
         what="declsFit: a declared object's address need not be a multiple of its alignment (seen by the "
              "linked-image check)",
         file=OPEN,
         hunks=[("    | some a => decide (a % al = 0) &&\n", "    | some a => true &&\n")],
         test=(IMGTESTS, "iface_fit_checked")),
]

# --- PR 21, round 2: the statements' premises are satisfiable ---
MUTATIONS += [
    dict(id="imagelabel-external-none",
         what="imageLabel: a symbol of external linkage has no label, so no startup memory with a revealed "
              "block matches the image (the statements' initial states are empty)",
         file=MAIN_CORR,
         hunks=[("  | none => some s.name\n  | some u => units[u]?.map", "  | none => none\n  | some u => units[u]?.map")],
         test=("tests/lean/ImageStartTests.lean", "mU_image")),
    dict(id="entries-external-local",
         what="entriesOf: a function of external linkage is entered at its unit-qualified label, which a "
              "compiled unit does not define",
         file=OPEN,
         hunks=[("{ label := if f.linkage == .external then f.symbol else localLabel tag f.symbol,",
                 "{ label := localLabel tag f.symbol,")],
         test=("VerifiedCC/Compile/LinkPipelineTests.lean", "id_unit_premises")),
    # --- PR 21, round 3 ---
    dict(id="toplevel-contract",
         what="ContractOK: a top-level response is allowed whatever the top-level caller's contract "
              "(EnvSpec.topLevel) says, so f(0) of an exported 1 / x enters the body",
         file=C_STEP,
         hunks=[("  | [], ev => E.topLevel log ev", "  | [], _ => True")],
         test=("VerifiedCC/C/SemTestsR5.lean", "toplevel_zero_envBad")),
    dict(id="extret-decode-before-ops",
         what="Step.extRet: the result is decoded in the memory before the environment's operations, so a "
              "pointer to the storage a foreign function announces has no provenance",
         file=C_STEP,
         hunks=[("      OfAbiRet L m₁ rt.ty r m₂ v → PlugRet e (.hole fp) (.val v fp.settleCall) e' →\n"
                 "      Step (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet r ops))",
                 "      OfAbiRet L m rt.ty r m₂ v → PlugRet e (.hole fp) (.val v fp.settleCall) e' →\n"
                 "      Step (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet r ops))")],
         test=("VerifiedCC/Target/ForeignStaticTests.lean", "announce_step")),
    dict(id="img-zero-piece",
         what="zeroPieceProblems: pieces at low addresses (up to 0x401000) are refused too, the fixture's "
              "main among them (the proof checkFile_nil rejects the weakening direction)",
         file=IMGCHECK,
         hunks=[("if p.base = 0 then some (.pieceAtZero", "if p.base ≤ 0x401000 then some (.pieceAtZero")],
         test=(IMGTESTS, "zero_piece_checked")),
    dict(id="img-arity-zero",
         what="arityProblems: a declaration of no arguments is refused even when the prototype has none "
              "(the proof arityProblems_nil rejects the weakening direction)",
         file=IMGCHECK,
         hunks=[("    if d.arity = sig.args.length then none else", "    if d.arity = sig.args.length ∧ d.arity ≠ 0 then none else")],
         test=(IMGTESTS, "arity_checked")),
    dict(id="img-arity-ignored",
         what="ifaceProblems: the declared arities are not compared with the prototypes",
         file=IMGCHECK,
         hunks=[("  arityProblems F foreign ++\n", "  arityProblems F [] ++\n"),
                ("    Open.objsFit L F = true ∧ Open.declsFit L F = true ∧\n"
                 "      ∀ g sig, (g, sig) ∈ F.ext → ∀ d ∈ foreign, d.name = g → d.arity = sig.args.length := by\n"
                 "  unfold ifaceProblems at h",
                 "    Open.objsFit L F = true ∧ Open.declsFit L F = true ∧\n"
                 "      ∀ g sig, (g, sig) ∈ F.ext → ∀ d ∈ ([] : List ForeignFn), d.name = g → d.arity = sig.args.length := by\n"
                 "  unfold ifaceProblems at h"),
                ("      (∀ F, iface = some F → Open.objsFit L F = true ∧ Open.declsFit L F = true ∧\n"
                 "        ∀ g sig, (g, sig) ∈ F.ext → ∀ d ∈ foreign, d.name = g → d.arity = sig.args.length) := by",
                 "      (∀ F, iface = some F → Open.objsFit L F = true ∧ Open.declsFit L F = true ∧\n"
                 "        ∀ g sig, (g, sig) ∈ F.ext → ∀ d ∈ ([] : List ForeignFn), d.name = g → d.arity = sig.args.length) := by")],
         test=(IMGTESTS, "arity_checked")),
    dict(id="s1-static-unused",
         what="Slice.checkStaticDecl: an unused static prototype is rejected too",
         file=SLICE,
         hunks=[("f.body.isNone && used.contains f.symbol then", "f.body.isNone then")],
         test=(INTAKE_TESTS, "static_unused_accepted")),
    dict(id="imagemem-foreign-bytes",
         what="ImageMem: the environment's objects need not hold the loaded bytes",
         file=MAIN_CORR,
         hunks=[("      X64.byte s₀.data.dmem (a + i) = some w ∧ blk.contents i = .int w)",
                 "      X64.byte s₀.data.dmem (a + i) = some w)")],
         test=("tests/lean/ImageStartTests.lean", "foreign_bytes_checked")),
]

# --- Lane D: dynamically linked executables (docs/design/LINKING.md) ---
MUTATIONS += [
    dict(id="open-ra-envcode",
         what="ForeignRet: the environment's return addresses lie only in the image's foreign code, not in a "
              "shared library outside the image (the real return of main in a dynamic link is no behaviour)",
         file=OPEN,
         hunks=[("  (InRanges I.foreignCode ra.toNat ∨ EnvCode I ra.toNat) ∧", "  (InRanges I.foreignCode ra.toNat) ∧")],
         test=(OPEN_TESTS, "fixture_libc_ret")),
    dict(id="open-envcode-code",
         what="EnvCode: the environment's code outside the image may lie in the code range",
         file=OPEN,
         hunks=[("def EnvCode (I : Image) (a : Nat) : Prop :=\n  a < 2 ^ 47 ∧ ¬ (I.base.codeLo ≤ a ∧ a < I.base.codeHi) ∧",
                 "def EnvCode (I : Image) (a : Nat) : Prop :=\n  a < 2 ^ 47 ∧")],
         test=(OPEN_TESTS, "fixture_libc_ret")),
    dict(id="elf-dyn-bindnow",
         what="File.dynamicErrors: lazy binding is accepted (no DT_BIND_NOW, DF_BIND_NOW or DF_1_NOW)",
         file=ELF,
         hunks=[("  unless (f.tag 24).isSome || flags &&& 8 != 0 || flags1 &&& 1 != 0 do",
                 "  unless true do")],
         test=(ELFTESTS, "dyn_lazy")),
    dict(id="elf-dyn-interp",
         what="File.dynamicErrors: any program interpreter is accepted",
         file=ELF,
         hunks=[("  unless f.bytes.extract ip.offset (ip.offset + ip.filesz) == (interpreter.toUTF8.push 0) do",
                 "  unless true do")],
         test=(ELFTESTS, "dyn_interp")),
    dict(id="elf-dyn-symtab",
         what="File.dynamicErrors: DT_SYMTAB need not be the dynamic symbol table the reader reads",
         file=ELF,
         hunks=[("  unless f.tag 6 == some st.addr && f.tag 11 == some 24 do", "  unless f.tag 11 == some 24 do")],
         test=(ELFTESTS, "dyn_tables")),
    dict(id="elf-dyn-jmprel",
         what="File.dynamicErrors: DT_JMPREL/DT_RELA need not name a dynamic relocation section",
         file=ELF,
         hunks=[("    unless n == 0 || (f.dynRelaAt a n).length == 1 do", "    unless true do")],
         test=(ELFTESTS, "dyn_tables")),
    dict(id="elf-dyn-tags",
         what="File.dynamicErrors: unknown dynamic tags (DT_TEXTREL) are accepted",
         file=ELF,
         hunks=[("    unless knownTags.contains t do throw", "    unless true do throw")],
         test=(ELFTESTS, "dyn_tables")),
    dict(id="elf-dynreloc-type",
         what="File.dynRelocErrors: R_X86_64_RELATIVE is accepted",
         file=ELF,
         hunks=[("      unless [1, 5, 6, 7].contains r.type do", "      unless [1, 5, 6, 7, 8].contains r.type do")],
         test=(ELFTESTS, "dyn_relocs")),
    dict(id="elf-dynreloc-field",
         what="File.dynRelocErrors: a dynamic relocation may write a section that is not writable",
         file=ELF,
         hunks=[("      unless f.sections.any (fun s => s.alloc && s.write && !s.exec && s.addr ≤ r.offset",
                 "      unless f.sections.any (fun s => s.alloc && s.addr ≤ r.offset")],
         test=(ELFTESTS, "dyn_relocs")),
    dict(id="elf-plt-disp",
         what="File.pltSlot: the jmp's displacement is taken from its start, not its end",
         file=ELF,
         hunks=[("    some ((p + n + 4 + d + (if d < 2 ^ 31 then 0 else 2 ^ 64 - 2 ^ 32)) % 2 ^ 64)",
                 "    some ((p + n + d + (if d < 2 ^ 31 then 0 else 2 ^ 64 - 2 ^ 32)) % 2 ^ 64)")],
         test=(ELFTESTS, "plt_symbols")),
    dict(id="elf-plt-gotcheck",
         what="File.pltSymbols: the GOT slot's initial contents are not checked against the lazy stub",
         file=ELF,
         hunks=[("            | some v => unless f.lazyStub v i do throw", "            | some v => unless true do throw")],
         test=(ELFTESTS, "plt_got")),
    dict(id="elf-dyn-meta",
         what="File.dynMeta: the dynamic symbol table is taken as part of the program",
         file=ELF,
         hunks=[("    ([SHT_HASH, SHT_GNU_HASH, SHT_DYNSYM, SHT_GNU_VERDEF,", "    ([SHT_HASH, SHT_GNU_HASH, SHT_GNU_VERDEF,")],
         test=(ELFTESTS, "dyn_meta")),
    dict(id="elf-dyn-versioned",
         what="File.versionedDynName: a versioned name is left out at any address",
         file=ELF,
         hunks=[("  | n :: _ :: _ => f.dynDefs.any fun d => d.name == n && d.value == s.value",
                 "  | n :: _ :: _ => f.dynDefs.any fun d => d.name == n")],
         test=(ELFTESTS, "dyn_meta")),
    dict(id="img-dyn-reloc",
         what="dynamicProblems: a dynamic relocation may write our pieces",
         file=IMGCHECK,
         hunks=[("  (f.dynTargets.filterMap fun (lo, hi) => if meetsOurs lo hi then",
                 "  (f.dynTargets.filterMap fun (lo, hi) => if false then")],
         test=(ELFTESTS, "dyn_problems")),
    dict(id="img-dyn-export",
         what="dynamicProblems: the dynamic symbol table may define a symbol in our pieces",
         file=IMGCHECK,
         hunks=[("  (f.dynDefs.filterMap fun d => if ours.any", "  (f.dynDefs.filterMap fun d => if false && ours.any")],
         test=(ELFTESTS, "dyn_problems")),
    dict(id="img-dyn-relro",
         what="dynamicProblems: PT_GNU_RELRO may cover our pieces",
         file=IMGCHECK,
         hunks=[("    if meetsOurs lo hi || code || objs.any (fun (a, b) => lo < b && a < hi) then some (.relro lo hi)\n",
                 "    if code || objs.any (fun (a, b) => lo < b && a < hi) then some (.relro lo hi)\n")],
         test=(ELFTESTS, "dyn_problems")),
]


# --- Milestone 3, lane F: C input through the verified pipeline in the
#     driver (Driver/CUnit.lean, Driver/Build.lean) ---
CCTESTS = "tests/lean/CompiledLoadedTests.lean"


# PR 21's fourth review (R4): the dynamic loader's tables, DT_RELACOUNT,
# the dynamic section's DT_DEBUG write and RELRO in static files.
MUTATIONS += [
    dict(id="elf-relacount",
         what="File.dynamicErrors: a nonzero DT_RELACOUNT (relative relocations the reader does not model) is accepted",
         file=ELF,
         hunks=[("  if f.dynamic.any (fun (t, v) => t == 0x6ffffff9 && v != 0) then", "  if false then")],
         test=(ELFTESTS, "dyn_relacount")),
    dict(id="elf-dyn-offset",
         what="File.loadBacked: a dynamic table's file offset is not checked against its segment's mapping",
         file=ELF,
         hunks=[("      s.offset == g.offset + (s.addr - g.vaddr)", "      true")],
         test=(ELFTESTS, "dyn_backed")),
    dict(id="elf-dyn-alloc",
         what="File.loadBacked: a dynamic table need not be allocated (the loader reads it by address, the reader by offset)",
         file=ELF,
         hunks=[("  s.alloc && !s.nobits && s.size > 0 &&\n    f.loads.any", "  !s.nobits && s.size > 0 &&\n    f.loads.any")],
         test=(ELFTESTS, "dyn_backed")),
    dict(id="elf-dynsym-backed",
         what="File.dynamicErrors: DT_SYMTAB's section is matched by address only, not tied to its loaded bytes",
         file=ELF,
         hunks=[('  unless f.loadBacked st do throw', '  unless true do throw')],
         test=(ELFTESTS, "dyn_backed")),
    dict(id="elf-dynrela-backed",
         what="File.dynamicErrors: DT_RELA's and DT_JMPREL's sections are matched by address only, not tied to their loaded bytes",
         file=ELF,
         hunks=[("      unless n == 0 || f.loadBacked s do", "      unless true do")],
         test=(ELFTESTS, "dyn_backed")),
    dict(id="img-dyn-section",
         what="dynamicProblems: the dynamic section (whose DT_DEBUG value the loader writes) may hold our pieces",
         file=IMGCHECK,
         hunks=[("    if meetsOurs s.addr (s.addr + s.size) then some (.dynSection", "    if false then some (.dynSection")],
         test=(ELFTESTS, "dyn_section_foreign")),
    dict(id="img-relro-static",
         what="dynamicProblems: PT_GNU_RELRO is checked in a static file, where no dynamic loader applies it",
         file=IMGCHECK,
         hunks=[("g.type == Elf.PT_GNU_RELRO && f.segments.any (·.type == Elf.PT_INTERP)", "g.type == Elf.PT_GNU_RELRO")],
         test=(ELFTESTS, "dyn_relro_static")),
    dict(id="img-relro-dynamic",
         what="dynamicProblems: PT_GNU_RELRO is never checked",
         file=IMGCHECK,
         hunks=[("g.type == Elf.PT_GNU_RELRO && f.segments.any (·.type == Elf.PT_INTERP)", "g.type == Elf.PT_GNU_RELRO && false")],
         test=(ELFTESTS, "dyn_relro_static")),
]

# PR 21's fourth review (R4): the image's placement of the blocks (the
# groundwork `Main.pin`), and the alignment restriction moved to Bounds.
MUTATIONS += [
    dict(id="corr-pin-drop",
         what="Main.pin: the image's placement facts are dropped, so an unrevealed static may be placed anywhere",
         file=MAIN_CORR,
         hunks=[("  { m with constraints := pins units L ++ m.constraints }", "  { m with constraints := m.constraints }")],
         test=("tests/lean/ImageStartTests.lean", "pinned_image_placement")),
    dict(id="bounds1-align-check",
         what="Bounds.check: the alignment restriction is not part of the check, so alignment 3 is an internal error again",
         file=BOUNDS,
         hunks=[("  p.globals.toList.foldl (fun acc g => acc ++ checkGlobal p g) #[] ++\n  p.globals.toList.foldl (fun acc g => acc ++ checkAlign g) #[]\n",
                 "  p.globals.toList.foldl (fun acc g => acc ++ checkGlobal p g) #[] ++\n  p.globals.toList.foldl (fun acc g => acc ++ #[]) #[]\n")],
         test=(LOWER_TESTS, "align3_rejected_not_internal")),
]

# PR 21's fourth review (lane R4): the driver's delivery path. The
# effective link options decide (Driver/Build.lean), a partial link is not
# checked, the standalone check replays the frontend options
# (Driver/CheckImage.lean), and the post-link gate checks that the C units
# link (Driver/CLinkCheck.lean); the foreign `y` of a startup witness is
# revealed at its loaded bytes (tests/lean/ImageStartTests.lean).
ISTESTS = "tests/lean/ImageStartTests.lean"
MUTATIONS += [
    dict(id="r4-image-start-bytes",
         what="ImageMem: the foreign objects' bytes are not compared with the loaded ones (any byte of y passes)",
         file="VerifiedCCSpec/Correctness.lean",
         hunks=[("      X64.byte s₀.data.dmem (a + i) = some w ∧ blk.contents i = .int w)",
                 "      X64.byte s₀.data.dmem (a + i) = some w)")],
         test=(ISTESTS, "foreign_start_witness")),
]


# PR 21's fifth review (lane R5): the reader refuses overlapping dynamic
# relocation fields and preinitializers; PT_GNU_RELRO's end is rounded
# down to a page and its pages hold no code.
MUTATIONS += [
    dict(id="r5-dyn-overlap",
         what="dynRelocErrors: two dynamic relocations may write overlapping fields (a GLOB_DAT over a jump slot)",
         file=ELF,
         hunks=[("    if b.1 < a.2 then throw (.dynamic s!\"the dynamic relocations' fields", "    if false then throw (.dynamic s!\"the dynamic relocations' fields")],
         test=(ELFTESTS, "dyn_reloc_overlap")),
    dict(id="r5-preinit",
         what="knownTags: DT_PREINIT_ARRAY and DT_PREINIT_ARRAYSZ are accepted (preinitializers run before e_entry)",
         file=ELF,
         hunks=[("23, 24, 25, 26, 27, 28, 29, 30,\n", "23, 24, 25, 26, 27, 28, 29, 30, 32, 33,\n")],
         test=(ELFTESTS, "dyn_preinit")),
    dict(id="r5-relro-round",
         what="dynamicProblems: PT_GNU_RELRO's end is not rounded down (a trailing partial page counts as protected)",
         file=IMGCHECK,
         hunks=[("    let hi := (g.vaddr + g.memsz) / 4096 * 4096\n", "    let hi := g.vaddr + g.memsz\n")],
         test=(ELFTESTS, "dyn_relro_partial")),
    dict(id="r5-relro-piece-code",
         what="dynamicProblems: PT_GNU_RELRO may cover a foreign .text piece",
         file=IMGCHECK,
         hunks=[("    let code := L.pieces.any (fun p => p.kind == .text && lo < p.hi && p.base < hi) ||",
                 "    let code := L.pieces.any (fun p => false && lo < p.hi && p.base < hi) ||")],
         test=(ELFTESTS, "dyn_relro_code")),
    dict(id="r5-relro-seg-code",
         what="dynamicProblems: PT_GNU_RELRO may cover an executable segment",
         file=IMGCHECK,
         hunks=[("  f.loads.any fun s => s.exec && s.memsz > 0 && lo < s.vaddr + s.memsz && s.vaddr < hi",
                 "  f.loads.any fun s => false && s.memsz > 0 && lo < s.vaddr + s.memsz && s.vaddr < hi")],
         test=(ELFTESTS, "dyn_relro_code")),
]


# PR 21's fifth review (lane R5): the full open loader assumption is
# inhabited for a program with an entry (Compile/OpenLoadedTests.lean), so
# an unsatisfiable new requirement of Open.Boundary is caught.
MUTATIONS += [
    dict(id="r5-boundary-unsat",
         what="Open.Boundary: a new requirement no image with an entry meets (every entry takes more than six arguments)",
         file="VerifiedCCSpec/Target/X64/Open.lean",
         hunks=[("  guard : I.base.guardLo + guardMin ≤ I.base.stackLo\n",
                 "  guard : I.base.guardLo + guardMin ≤ I.base.stackLo\n  unsat : ∀ e ∈ I.entries, 6 < e.sig.args.length\n")],
         test=("VerifiedCC/Compile/OpenLoadedTests.lean", "id_loaded")),
]

# PR 21's sixth review (lane R6): a foreign object no unit declares is
# private to the environment (Open.image's visible ranges are our pieces
# and the declared objects), so a foreign function may change it unlisted.
MUTATIONS += [
    dict(id="r6-visible-all-objects",
         what="Open.image: every object symbol is visible (a foreign function's own global cannot change unlisted)",
         file="VerifiedCCSpec/Target/X64/Open.lean",
         hunks=[("  visible := ourRanges L ++ objRanges L F.declares\n",
                 "  visible := ourRanges L ++ objRanges L fun _ => true\n")],
         test=("VerifiedCC/Target/ForeignPrivateTests.lean", "count_private")),
    dict(id="r6-visible-no-decls",
         what="Open.image: the declared foreign objects are not visible (the environment may change them unlisted)",
         file="VerifiedCCSpec/Target/X64/Open.lean",
         hunks=[("  visible := ourRanges L ++ objRanges L F.declares\n",
                 "  visible := ourRanges L ++ objRanges L fun _ => false\n")],
         test=("VerifiedCC/Target/ForeignPrivateTests.lean", "count_declared_visible")),
    dict(id="r6-footprint-decls-only",
         what="Open.footprint: only the declared objects are reserved (the environment may allocate over a foreign-only global)",
         file="VerifiedCCSpec/Target/X64/Open.lean",
         hunks=[("    InRanges (ourRanges L ++ objRanges L fun _ => true) x\n",
                 "    InRanges (image L st _F).visible x\n")],
         test=("VerifiedCC/Target/ForeignPrivateTests.lean", "count_footprint")),
    dict(id="r6-exit-frame-rsp",
         what="exitCtl: the synthetic exit frame records the post-main rsp (exit processing may change 8 bytes of the caller's stack)",
         file="VerifiedCCSpec/Target/X64/Open.lean",
         hunks=[('def exitCtl (s : MachineState) : Ctl := .ext "exit" { Saved.of s.data.regs with rsp := s.data.regs.rsp - 8 } 0 none',
                 'def exitCtl (s : MachineState) : Ctl := .ext "exit" (Saved.of s.data.regs) 0 none')],
         test=(OPEN_TESTS, "exit_bound")),
    dict(id="r6-boundary-unsat-import",
         what="Open.Boundary: a new requirement no image with an import meets (no foreign function our units call)",
         file="VerifiedCCSpec/Target/X64/Open.lean",
         hunks=[("  guard : I.base.guardLo + guardMin ≤ I.base.stackLo\n",
                 "  guard : I.base.guardLo + guardMin ≤ I.base.stackLo\n  unsat : ∀ g sig, I.ext g = some sig → False\n")],
         test=("VerifiedCC/Compile/OpenLoadedTests.lean", "tc_loaded")),
    dict(id="r6-extcall-no-slot",
         what="Open.Step.extCall: the return slot need not be in the stack (a call out with rsp at top is accepted)",
         file="VerifiedCCSpec/Target/X64/Open.lean",
         hunks=[("      I.base.stackLo ≤ s.data.regs.rsp.toNat → s.data.regs.rsp.toNat + 8 ≤ I.base.top →\n      Step I (.run s ctl h) (some (.extCall g",
                 "      I.base.stackLo ≤ s.data.regs.rsp.toNat → s.data.regs.rsp.toNat + 16 ≤ I.base.top →\n      Step I (.run s ctl h) (some (.extCall g")],
         test=("VerifiedCC/Compile/OpenLoadedTests.lean", "tc_call_out")),
]

# PR 21's sixth review (lane R6): no dynamic relocation writes the loader's
# metadata, and every page of PT_GNU_RELRO is mapped by a loadable segment.
MUTATIONS += [
    dict(id="r6-dyn-meta-reloc",
         what="dynRelocErrors: a dynamic relocation may write the loader's metadata (a writable .dynamic or .dynsym)",
         file=ELF,
         hunks=[("      if f.loaderMeta.any (fun (a, b) => r.offset < b && a < r.offset + n) then",
                 "      if false && f.loaderMeta.any (fun (a, b) => r.offset < b && a < r.offset + n) then")],
         test=(ELFTESTS, "dyn_reloc_meta")),
    dict(id="r6-dyn-meta-tags",
         what="loaderMeta: the ranges the dynamic tags name (DT_STRTAB/DT_STRSZ) are left out",
         file=ELF,
         hunks=[("  ([(7, 8), (23, 2), (5, 10)].filterMap fun (t, sz) => do", "  ([(7, 8), (23, 2)].filterMap fun (t, sz) => do")],
         test=(ELFTESTS, "dyn_reloc_meta")),
    dict(id="r6-relro-unmapped",
         what="dynamicProblems: PT_GNU_RELRO may contain a page no loadable segment maps",
         file=IMGCHECK,
         hunks=[("filterMap fun (lo, hi) => if relroCovered f lo hi then none else some (.relroUnmapped lo hi)",
                 "filterMap fun (lo, hi) => if true then none else some (.relroUnmapped lo hi)")],
         test=(ELFTESTS, "dyn_relro_unmapped")),
    dict(id="r6-relro-gap",
         what="relroCovered: a gap between the loadable segments' pages is skipped",
         file=IMGCHECK,
         hunks=[("    (fun c (a, b) => if a ≤ c then max c b else c) lo", "    (fun c (_, b) => max c b) lo")],
         test=(ELFTESTS, "dyn_relro_unmapped")),
]


# PR 21's seventh review (lane R7): the hash and version tags name the
# tables the reader checks, which stay walkable inside them, and are in
# the loader's metadata; the program headers are mapped where AT_PHDR
# says; an empty loadable segment covers no RELRO page.
MUTATIONS += [
    dict(id="r7-dyn-tag-section",
         what="dynamicErrors: a DT_GNU_HASH (or other lookup tag) naming another address than its table is accepted",
         file=ELF,
         hunks=[("    if (f.tag t).isSome then\n      let some s := f.tagSection t ty\n",
                 "    if false then\n      let some s := f.tagSection t ty\n")],
         test=(ELFTESTS, "dyn_lookup_tags")),
    dict(id="r7-dyn-meta-lookup",
         what="loaderMeta: the ranges the hash and version tags name are left out",
         file=ELF,
         hunks=[("  (lookupTags.filterMap fun (t, ty, _) => (f.tag t).map fun a =>\n    (a, a + max 1 (((f.tagSection t ty).map (·.size)).getD 1))) ++\n",
                 "")],
         test=(ELFTESTS, "dyn_lookup_meta")),
    dict(id="r7-dyn-hash-entry",
         what="lookupTableErrors: a DT_HASH bucket or chain entry may name no dynamic symbol",
         file=ELF,
         hunks=[("      unless f.secWord s (8 + 4 * i) 4 < nc do", "      unless true do")],
         test=(ELFTESTS, "dyn_lookup_walk")),
    dict(id="r7-dyn-gnu-chain-end",
         what="lookupTableErrors: the GNU hash chain's last word need not end a chain (a walk may run past the table)",
         file=ELF,
         hunks=[("    if nc > 0 && f.secWord s (s.size - 4) 4 % 2 == 0 then", "    if false then")],
         test=(ELFTESTS, "dyn_lookup_walk")),
    dict(id="r7-dyn-versym-ndx",
         what="lookupTableErrors: a DT_VERSYM entry may index a version no table defines",
         file=ELF,
         hunks=[("      unless f.secWord s (2 * i) 2 % 0x8000 ≤ hi do", "      unless true do")],
         test=(ELFTESTS, "dyn_lookup_walk")),
    dict(id="r7-dyn-verneed-len",
         what="lookupTableErrors: the version chain may continue past DT_VERNEEDNUM entries",
         file=ELF,
         hunks=[("      if (i + 1 == n) != (nx == 0) then", "      if false then")],
         test=(ELFTESTS, "dyn_lookup_walk")),
    dict(id="r7-dyn-phdr-mapped",
         what="dynamicErrors: the program-header table need not be mapped by the first loadable segment",
         file=ELF,
         hunks=[("  unless g0.read && g0.offset ≤ f.header.phoff && f.header.phoff + phSz ≤ g0.offset + g0.filesz do",
                 "  unless true do")],
         test=(ELFTESTS, "dyn_phdr_mapped")),
    dict(id="r7-dyn-pt-phdr",
         what="dynamicErrors: a PT_PHDR may give another address than AT_PHDR (a nonzero load bias)",
         file=ELF,
         hunks=[("    unless g.offset == f.header.phoff && f.phdrAddr == some g.vaddr && g.filesz == phSz && g.memsz == phSz do",
                 "    unless g.offset == f.header.phoff && g.filesz == phSz && g.memsz == phSz do")],
         test=(ELFTESTS, "dyn_phdr_mapped")),
    dict(id="r7-relro-empty",
         what="relroCovered: an empty loadable segment (p_memsz = 0) covers its rounded-out page",
         file=IMGCHECK,
         hunks=[("((f.loads.filter (·.memsz > 0)).map (·.pages))", "(f.loads.map (·.pages))")],
         test=(ELFTESTS, "dyn_relro_empty")),
]


# PR 21's seventh review (lane R7, driver): the freestanding startup's
# call reaches the compiled main.
MUTATIONS += [
    # PR 21's seventh review (R7: 8): one compiled unit meets both premises and runs a call/return trace.
    dict(id="r7-cc-foreign-in-code",
         what="Open.Boundary.foreignInCode: the foreign code must end before the end of the code",
         file=OPEN,
         hunks=[("I.base.codeLo ≤ r.1 ∧ r.2 ≤ I.base.codeHi\n", "I.base.codeLo ≤ r.1 ∧ r.2 < I.base.codeHi\n")],
         test=(CCTESTS, "cc_loaded'")),
    dict(id="r7-cc-iface-ext",
         what="Open.ifaceOf: the units' interface lists no import",
         file=OPEN,
         hunks=[("  { ext := extOf S, entries := entriesOf S tags,", "  { ext := [], entries := entriesOf S tags,")],
         test=(CCTESTS, "cc_compiled")),
    dict(id="r7-cc-linked-foreign",
         what="Main.LinkedFrom: the foreign components must be marked ours",
         file=MAIN_CORR,
         hunks=[("    (∀ c ∈ foreign, c.foreign = true) ∧\n", "    (∀ c ∈ foreign, c.foreign = false) ∧\n")],
         test=(CCTESTS, "cc_linkedFrom")),
]


# PR 21's eighth review (lane R8).
MUTATIONS += [
    dict(id="r8-model-order",
         what="ImageCheck.model: the foreign component is linked before our units (fc :: ours), not in Main.LinkedFrom's order",
         file=IMGCHECK,
         hunks=[("symTypeProblems syms (ours ++ [fc]) ++", "symTypeProblems syms (fc :: ours) ++"),
                ("  match link (ours ++ [fc]) envRet with", "  match link (fc :: ours) envRet with"),
                ("      link (ours ++ [fc]) envRet = .ok L := by", "      link (fc :: ours) envRet = .ok L := by"),
                ("        link (ours ++ [fc]) envRet = .ok L) ∧", "        link (fc :: ours) envRet = .ok L) ∧")],
         test=(IMGTESTS, "model_linkedFrom_order")),
    dict(id="r8-elf-name-offsets",
         what="dynamicErrors: DT_NEEDED, DT_RPATH and DT_RUNPATH offsets need not name strings of the dynamic string table",
         file=ELF,
         hunks=[("    if t == 1 || t == 15 || t == 29 then\n", "    if false then\n")],
         test=(ELFTESTS, "dyn_name_offsets")),
    dict(id="r8-elf-vernum-bound",
         what="lookupTableErrors: DT_VERNEEDNUM/DT_VERDEFNUM are not bounded by the table before the walk",
         file=ELF,
         hunks=[("    unless n ≤ s.size do throw", "    unless n ≤ s.size || true do throw")],
         test=(ELFTESTS, "dyn_version_count")),
    dict(id="r8-elf-debug-write",
         what="dynamicErrors: with DT_DEBUG, the dynamic section may be in a read-only loadable segment",
         file=ELF,
         hunks=[("    unless f.loads.any (fun g => g.write && g.vaddr ≤ ds.addr", "    unless f.loads.any (fun g => g.vaddr ≤ ds.addr")],
         test=(ELFTESTS, "dyn_debug_writable")),
    dict(id="r8-elf-bloom-pow2",
         what="lookupTableErrors: the GNU hash Bloom word count need not be a power of two",
         file=ELF,
         hunks=[("    unless bloom &&& (bloom - 1) == 0 do", "    unless true do")],
         test=(ELFTESTS, "dyn_gnu_bloom")),
    dict(id="r8-relro-empty-range",
         what="dynamicProblems: an empty rounded PT_GNU_RELRO range is checked for collisions (its endpoint inside a piece is refused)",
         file=IMGCHECK,
         hunks=[("  (((relroRanges f).filter fun (lo, hi) => lo < hi).filterMap fun (lo, hi) =>",
                 "  (((relroRanges f).filter fun _ => true).filterMap fun (lo, hi) =>")],
         test=(ELFTESTS, "dyn_relro_empty_range")),
    dict(id="r8-loader-relro",
         what="loaderProblems: --loader-only does not check that PT_GNU_RELRO's pages are mapped",
         file=IMGCHECK,
         hunks=[("    startProblems f.definedSymbols f.header.entry start ++ relroMapProblems f ++",
                 "    startProblems f.definedSymbols f.header.entry start ++ [] ++")],
         test=(ELFTESTS, "loader_relro_unmapped")),
    # --- PR 21's ninth review (R9) ---
    dict(id="r9-elf-rela-layout",
         what="dynamicErrors: the DT_RELA and DT_JMPREL ranges may be in any layout (glibc's merge may skip the PLT)",
         file=ELF,
         hunks=[("    unless relaLayoutOk r rs j js do\n", "    unless true do\n")],
         test=(ELFTESTS, "dyn_rela_layout")),
    dict(id="r9-elf-rela-empty-end",
         what="relaLayoutOk: an empty range at the end of the other is accepted (glibc subtracts it into an empty range)",
         file=ELF,
         hunks=[("  let within (p q n : Nat) := q < p && p ≤ q + n\n", "  let within (p q n : Nat) := q < p && p < q + n\n")],
         test=(ELFTESTS, "dyn_rela_layout")),
    dict(id="r9-elf-pltrel-alone",
         what="dynamicErrors: DT_PLTREL may come without DT_JMPREL and DT_PLTRELSZ",
         file=ELF,
         hunks=[("  unless (f.tag 23).isSome == (f.tag 2).isSome && (f.tag 23).isSome == (f.tag 20).isSome do\n",
                 "  unless (f.tag 23).isSome == (f.tag 2).isSome do\n")],
         test=(ELFTESTS, "dyn_pltrel_tags")),
    dict(id="r9-elf-interp-vaddr",
         what="dynamicErrors: PT_INTERP's p_vaddr need not map the interpreter's name",
         file=ELF,
         hunks=[("  unless f.loads.any (fun g => g.read && g.vaddr ≤ ip.vaddr", "  unless true || f.loads.any (fun g => g.read && g.vaddr ≤ ip.vaddr")],
         test=(ELFTESTS, "dyn_interp_mapped")),
    dict(id="r9-elf-interp-read",
         what="dynamicErrors: the segment mapping the interpreter's name at p_vaddr need not be readable",
         file=ELF,
         hunks=[("  unless f.loads.any (fun g => g.read && g.vaddr ≤ ip.vaddr", "  unless f.loads.any (fun g => g.vaddr ≤ ip.vaddr")],
         test=(ELFTESTS, "dyn_interp_mapped")),
    dict(id="r9-elf-hash-cycle",
         what="lookupTableErrors: a DT_HASH chain reachable from a bucket need not end at index 0 (a cycle)",
         file=ELF,
         hunks=[("    if let some b := f.hashUnendedBucket s nb nc then\n", "    if let some b := (none : Option Nat) then\n")],
         test=(ELFTESTS, "dyn_hash_chains")),
    dict(id="r9-loader-relro-exec",
         what="loaderFileProblems: --loader-only does not check that PT_GNU_RELRO meets no executable segment",
         file=IMGCHECK,
         hunks=[("relroMapProblems f ++ relroExecProblems f\n", "relroMapProblems f ++ []\n")],
         test=(ELFTESTS, "loader_relro_exec")),
    dict(id="r10-elf-phdr-unique",
         what="dynamicErrors: a second loadable segment may map e_phoff (Linux's AT_PHDR is the last one's)",
         file=ELF,
         hunks=[("  unless f.phdrLoads.length == 1 do\n", "  unless true do\n")],
         test=(ELFTESTS, "dyn_phdr_unique")),
    dict(id="r10-elf-phdr-addr",
         what="phdrAddr: AT_PHDR from the first loadable segment, whatever else maps e_phoff",
         file=ELF,
         hunks=[("  match f.phdrLoads with\n  | [g] =>", "  match f.loads.take 1 with\n  | [g] =>")],
         test=(ELFTESTS, "dyn_phdr_unique")),
    dict(id="r10-elf-versym-needed",
         what="lookupTableErrors: DT_VERNEED or DT_VERDEF without DT_VERSYM accepted (glibc reads DT_VERSYM then)",
         file=ELF,
         hunks=[("  if (need.isSome || defn.isSome) && (f.tag 0x6ffffff0).isNone then\n", "  if false then\n")],
         test=(ELFTESTS, "dyn_versym_needed")),
    dict(id="r10-elf-verdef-versym",
         what="lookupTableErrors: DT_VERDEF alone does not ask for DT_VERSYM",
         file=ELF,
         hunks=[("  if (need.isSome || defn.isSome) && (f.tag 0x6ffffff0).isNone then\n", "  if need.isSome && (f.tag 0x6ffffff0).isNone then\n")],
         test=(ELFTESTS, "dyn_versym_needed")),
    dict(id="r10-elf-rela-tail",
         what="relaLayoutOk: DT_JMPREL as DT_RELA's tail accepted (the combined range is no relocation section)",
         file=ELF,
         hunks=[("  else r + rs ≤ j || j + js ≤ r\n", "  else r + rs ≤ j || j + js ≤ r || (r < j && j + js == r + rs)\n")],
         test=(ELFTESTS, "dyn_rela_tail")),
    dict(id="r10-elf-hash-known-end",
         what="hashBuckets: a walk stopping at an index known to end is taken for a cycle",
         file=ELF,
         hunks=[("    if y == 0 || ends.getD y false then\n      hashBuckets", "    if y == 0 then\n      hashBuckets")],
         test=(ELFTESTS, "dyn_hash_many")),
    dict(id="r10-elf-hash-last-bucket",
         what="hashUnendedBucket: the last bucket's chain is not walked",
         file=ELF,
         hunks=[("  f.hashBuckets s nb nc nb 0 (Array.replicate nc false)", "  f.hashBuckets s nb nc (nb - 1) 0 (Array.replicate nc false)")],
         test=(ELFTESTS, "dyn_hash_many")),
    dict(id="r10-elf-hash-walk-bound",
         what="hashBuckets: a chain walked for fewer steps than its length (a long chain taken for a cycle)",
         file=ELF,
         hunks=[("f.hashWalk s nb ends nc (f.secWord", "f.hashWalk s nb ends (nc - 2) (f.secWord")],
         test=(ELFTESTS, "dyn_hash_many")),
    dict(id="r10-relro-empty-exec",
         what="relroMeetsExec: an empty executable segment inside PT_GNU_RELRO counts as executable bytes",
         file=IMGCHECK,
         hunks=[("  f.loads.any fun s => s.exec && s.memsz > 0 && lo < s.vaddr + s.memsz && s.vaddr < hi", "  f.loads.any fun s => s.exec && lo < s.vaddr + s.memsz && s.vaddr < hi")],
         test=(ELFTESTS, "loader_relro_empty_exec")),
]

# --- Repin to Kraken 46dc5a28c: the memory operands of the new scalar SSE,
#     SSE bitwise and FMA3 AvxOperation constructors (trusted, Target/X64.lean
#     and Target/Link.lean) ---
MUTATIONS += [
    dict(id="x64-repin-sse-scalar",
         what="AvxOperation.addrs: a scalar SSE operation's memory source is not a memory operand",
         file=X64,
         hunks=[("  | .comiss _ m | .comisd _ m\n  | .cvttss2si _ _ m | .cvttsd2si _ _ m =>\n      AvxRegOrMem.addrs m\n",
                 "  | .comiss _ m | .comisd _ m\n  | .cvttss2si _ _ m | .cvttsd2si _ _ m =>\n      []\n")],
         test=(TGTTESTS, "sse_operand_stackInstr")),
    dict(id="x64-repin-sse-bitwise",
         what="AvxOperation.addrs: an SSE bitwise operation's memory source is not a memory operand",
         file=X64,
         hunks=[("  | .xorps d m | .xorpd d m | .pand d m | .pandn d m | .por d m | .pxor d m =>\n      AvxRegOrMem.addrs d ++ AvxRegOrMem.addrs m\n",
                 "  | .xorps d m | .xorpd d m | .pand d m | .pandn d m | .por d m | .pxor d m =>\n      AvxRegOrMem.addrs d\n")],
         test=(TGTTESTS, "sse_operand_stackInstr")),
    dict(id="x64-repin-cvtsi2s",
         what="AvxOperation.addrs: cvtsi2ss/cvtsi2sd's integer memory source is not a memory operand",
         file=X64,
         hunks=[("  | .cvtsi2ss _ _ m | .cvtsi2sd _ _ m => RegOrMem.addrs m\n",
                 "  | .cvtsi2ss _ _ m | .cvtsi2sd _ _ m => []\n")],
         test=(TGTTESTS, "sse_operand_stackInstr")),
    dict(id="x64-repin-fma",
         what="AvxOperation.addrs: an FMA3 operation's memory src3 is not a memory operand",
         file=X64,
         hunks=[("  | .vfnmsub213ss _ _ m | .vfnmsub213sd _ _ m | .vfnmsub231ss _ _ m | .vfnmsub231sd _ _ m =>\n      AvxRegOrMem.addrs m\n",
                 "  | .vfnmsub213ss _ _ m | .vfnmsub213sd _ _ m | .vfnmsub231ss _ _ m | .vfnmsub231sd _ _ m =>\n      []\n")],
         test=(TGTTESTS, "sse_operand_stackInstr")),
    dict(id="link-repin-sse-scalar",
         what="AvxOperation.symMods: a scalar SSE operation's memory source is not checked for modifiers",
         file=LINK,
         hunks=[("  | .comiss _ m | .comisd _ m\n  | .cvttss2si _ _ m | .cvttsd2si _ _ m =>\n    m.symMods\n",
                 "  | .comiss _ m | .comisd _ m\n  | .cvttss2si _ _ m | .cvttsd2si _ _ m =>\n    []\n")],
         test=(LINKTESTS, "sse_got_rejected")),
    dict(id="link-repin-sse-bitwise",
         what="AvxOperation.symMods: an SSE bitwise operation's memory source is not checked for modifiers",
         file=LINK,
         hunks=[("  | .xorps d m | .xorpd d m | .pand d m | .pandn d m | .por d m | .pxor d m =>\n    d.symMods ++ m.symMods\n",
                 "  | .xorps d m | .xorpd d m | .pand d m | .pandn d m | .por d m | .pxor d m =>\n    d.symMods\n")],
         test=(LINKTESTS, "sse_got_rejected")),
    dict(id="link-repin-cvtsi2s",
         what="AvxOperation.symMods: cvtsi2ss/cvtsi2sd's integer memory source is not checked for modifiers",
         file=LINK,
         hunks=[("  | .cvtsi2ss _ _ m | .cvtsi2sd _ _ m => m.symMods\n",
                 "  | .cvtsi2ss _ _ m | .cvtsi2sd _ _ m => []\n")],
         test=(LINKTESTS, "sse_got_rejected")),
    dict(id="link-repin-fma",
         what="AvxOperation.symMods: an FMA3 operation's memory src3 is not checked for modifiers",
         file=LINK,
         hunks=[("  | .vfnmsub213ss _ _ m | .vfnmsub213sd _ _ m | .vfnmsub231ss _ _ m | .vfnmsub231sd _ _ m =>\n    m.symMods\n",
                 "  | .vfnmsub213ss _ _ m | .vfnmsub213sd _ _ m | .vfnmsub231ss _ _ m | .vfnmsub231sd _ _ m =>\n    []\n")],
         test=(LINKTESTS, "sse_got_rejected")),
]

# --- Milestone 4, lane A: the integer-types slice of the intake
# (Slice.intKindOk, Slice.checkConv, Typed), against tests/lean/IntsTests.lean.
INTS_TESTS = "tests/lean/IntsTests.lean"
MUTATIONS += [
    dict(id="m4a-bool-in",
         what="Slice.intKindOk: _Bool is not a slice type (lane A2 brought it in: the mutant is "
              "the slice of PR 47)",
         file=SLICE,
         hunks=[("  | .int128 | .uint128 | .bits .. => false", "  | .bool | .int128 | .uint128 | .bits .. => false")],
         test=(INTS_TESTS, "bool_in_int128_outside")),
    dict(id="m4a-int128-in",
         what="Slice.intKindOk: __int128 is a slice type, wider than any register the lowering uses",
         file=SLICE,
         hunks=[("  | .int128 | .uint128 | .bits .. => false", "  | .uint128 | .bits .. => false")],
         test=(INTS_TESTS, "bool_in_int128_outside")),
    dict(id="m4a-ptrconv-ints",
         what="Slice.checkConv: a pointerToPointer conversion between integer types is accepted",
         file=SLICE,
         hunks=[("    if identityConv src dst && notBoolTy dst then ok else",
                 "    if (identityConv src dst && notBoolTy dst) || intToIntConv src dst then ok else")],
         test=(INTS_TESTS, "int_conversions")),
    dict(id="m4a-data-16",
         what="Slice.DataItem.inSlice: a 16-byte integer item (an __int128 initialiser) is accepted",
         file=SLICE,
         hunks=[("  | .int w _ => w == 1 || w == 2 || w == 4 || w == 8", "  | .int w _ => w == 1 || w == 2 || w == 4 || w == 8 || w == 16")],
         test=(INTS_TESTS, "data_items")),
    dict(id="m4a-const-range",
         what="Typed: an integer constant need not be a value of its type (C17 6.4.4.1p5)",
         file=TYPED,
         hunks=[("  | .intConst v => qIsIntTy ty && constOk ty v", "  | .intConst v => qIsIntTy ty")],
         test=(INTS_TESTS, "const_in_range")),
    dict(id="m4a-arith-kind",
         what="Typed.arithOk: arithmetic may be made at any kind, not its operands' type's",
         file=TYPED,
         hunks=[("  | some (.int ik) => ik != .bool && decide (k = kindOf ik)", "  | some (.int ik) => ik != .bool")],
         test=(INTS_TESTS, "arith_kind")),
    dict(id="m4a-right-operand",
         what="Typed.rightOk: the right operand of a non-shift operator may have another integer type",
         file=TYPED,
         hunks=[("  | _ => tyOf b == tyOf a\n", "  | _ => isIntTy b\n")],
         test=(INTS_TESTS, "right_operand")),
    dict(id="m4a-cmp-int",
         what="Typed: a comparison may have any integer type, not int (C17 6.5.8p6)",
         file=TYPED,
         hunks=[("      isIntTy a && tyOf b == tyOf a && qIsInt ty", "      isIntTy a && tyOf b == tyOf a && qIsIntTy ty")],
         test=(INTS_TESTS, "cmp_is_int")),
    dict(id="m4a-ptradd-size",
         what="Typed: pointer arithmetic at element size 0, where an index beyond ptrdiff_t is defined in C "
              "but wraps in the lowering",
         file=TYPED,
         hunks=[("isPtr p && isIntTy i && qIsPtr ty && decide (0 < sz)", "isPtr p && isIntTy i && qIsPtr ty")],
         test=(INTS_TESTS, "ptr_add_index")),
]


# PR 21's eleventh review (issue #40) and issue #39.
MUTATIONS += [
    dict(id="r11-elf-verneed-file",
         what="lookupTableErrors: a DT_VERNEED entry's vn_file need not name a DT_NEEDED dependency",
         file=ELF,
         hunks=[("        unless file.any needed.contains do\n",
                 "        unless true do\n")],
         test=(ELFTESTS, "dyn_verneed_file")),
]

# PR #43, Codex round 1.
MUTATIONS += [
    dict(id="p43-elf-verneed-offset",
         what="lookupTableErrors: vn_file compared with the DT_NEEDED offsets, not their names",
         file=ELF,
         hunks=[("        unless file.any needed.contains do\n",
                 "        unless f.dynamic.any (fun (t, v) => t == 1 && v == off) do\n")],
         test=(ELFTESTS, "dyn_verneed_file")),
]

# PR #43, Codex round 2.
MUTATIONS += [
    dict(id="p43r2-elf-verneed-token",
         what="lookupTableErrors: a vn_file with a dynamic string token matched against DT_NEEDED as written",
         file=ELF,
         hunks=[("        if file.any hasDst then\n", "        if false then\n")],
         test=(ELFTESTS, "dyn_verneed_file")),
]

# --- Milestone 4, lane S: structures and unions, step 1 (layout and member
# access): the semantics' layout functions, subobjects and `Red.member`
# (VerifiedCC/C/SemTestsStructs.lean), and the intake's and the link
# check's rules for structures (tests/lean/StructsTests.lean).
C_TESTS_STRUCTS = "VerifiedCC/C/SemTestsStructs.lean"
STRUCTS_TESTS = "tests/lean/StructsTests.lean"
MUTATIONS += [
    dict(id="m4s-compsize-complete",
         what="compSize: an incomplete structure has a size (its table entry's 0), so an object of it is allocated",
         file=C_VAL,
         hunks=[("  | some d => if d.complete then some d.size else none", "  | some d => some d.size")],
         test=(C_TESTS_STRUCTS, "incomplete_no_size")),
    dict(id="m4s-objsize-array",
         what="objSize: an array of structures has one element's size",
         file=C_VAL,
         hunks=[("  | .array (.mk t _ _) (.fixed n) => (objSize T cs t).map (n * ·)",
                 "  | .array (.mk t _ _) (.fixed n) => (objSize T cs t).map (1 * ·)")],
         test=(C_TESTS_STRUCTS, "struct_layout")),
    dict(id="m4s-elemsize-comp",
         what="objSize: a structure has no size (it is read as a scalar)",
         file=C_VAL,
         hunks=[("  | .composite c => compSize cs c\n", "")],
         test=(C_TESTS_STRUCTS, "struct_layout")),
    dict(id="m4s-memberof-index",
         what="memberOf: member i is the table entry's member i + 1",
         file=C_VAL,
         hunks=[("  | some d => d.members[i]?", "  | some d => d.members[i + 1]?")],
         test=(C_TESTS_STRUCTS, "struct_layout")),
    dict(id="m4s-subobject-member-offset",
         what="subobject: a member of a structure is at the structure's offset, not the member's",
         file=C_STEP,
         hunks=[("(subobject T cs mb.type rest).map fun (o, t) => (mb.offset + o, t)",
                 "(subobject T cs mb.type rest).map fun (o, t) => (o, t)")],
         test=(C_TESTS_STRUCTS, "struct_subobject")),
    dict(id="m4s-subobject-elem-rest",
         what="subobject: a subobject of an array element is at the element's offset",
         file=C_STEP,
         hunks=[("        | some sz, some (o, t) => some (i * sz + o, t)", "        | some sz, some (_, t) => some (i * sz, t)")],
         test=(C_TESTS_STRUCTS, "struct_subobject")),
    dict(id="m4s-subobject-bitfield",
         what="subobject: an initialiser step stores into a bit-field member as into an ordinary one",
         file=C_STEP,
         hunks=[("if mb.bitField.isNone then", "if true then")],
         test=(C_TESTS_STRUCTS, "bitfield_no_subobject")),
    dict(id="m4s-red-member-offset",
         what="Red.member: the member designates the start of the structure",
         file=C_EXPR,
         hunks=[("      m.PtrAdd (m.norm p) mb.offset p' →", "      m.PtrAdd (m.norm p) 0 p' →")],
         test=(C_TESTS_STRUCTS, "member_offset")),
    dict(id="m4s-red-member-bounds",
         what="Red.member: the member need not lie within the object (p->y through a pointer to a smaller object)",
         file=C_EXPR,
         hunks=[("      m.PtrAdd (m.norm p) mb.offset p' →", "      True →")],
         test=(C_TESTS_STRUCTS, "member_beyond_ub")),
    dict(id="m4s-member-lvalue",
         what="NodeInSlice: a member of a structure value that is no lvalue is a node of the slice",
         file=C_EXPR,
         hunks=[("  | .member e _ _, _ => e.cat = .lvalue", "  | .member _ _ _, _ => True")],
         test=(C_TESTS_STRUCTS, "member_needs_lvalue")),
    dict(id="m4s-store-padding",
         what="setBytes: a store overwrites every byte after the stored ones (a member store clobbers padding)",
         file=C_MEM,
         hunks=[("if off ≤ j ∧ j < off + bs.length then", "if off ≤ j then")],
         test=(C_TESTS_STRUCTS, "member_store_keeps_padding")),
    dict(id="m4s-compok-packed",
         what="Slice.compOk: a packed structure (whose members may be misaligned for their types) is in the slice",
         file=SLICE,
         hunks=[("d.complete && decide (0 < d.size) && !d.packed && !d.hasFlexibleArray",
                 "d.complete && decide (0 < d.size) && !d.hasFlexibleArray")],
         test=(STRUCTS_TESTS, "comp_ok")),
    dict(id="m4s-compok-fam",
         what="Slice.compOk: a structure with a flexible array member is in the slice",
         file=SLICE,
         hunks=[("d.complete && decide (0 < d.size) && !d.packed && !d.hasFlexibleArray",
                 "d.complete && decide (0 < d.size) && !d.packed")],
         test=(STRUCTS_TESTS, "comp_ok")),
    dict(id="m4s-compok-empty",
         what="Slice.compOk: an empty structure (of size 0, a GNU extension) is in the slice",
         file=SLICE,
         hunks=[("d.complete && decide (0 < d.size) && !d.packed && !d.hasFlexibleArray",
                 "d.complete && !d.packed && !d.hasFlexibleArray")],
         test=(STRUCTS_TESTS, "comp_ok")),
    dict(id="m4s-member-offset-bound",
         what="Slice.checkMember: a member at an offset of 2^62 bytes or more is accepted",
         file=SLICE,
         hunks=[("if decide (mb.offset < maxMemberOffset) then ok else", "if true then ok else")],
         test=(STRUCTS_TESTS, "member_ok")),
    dict(id="m4s-typed1-member",
         what="Typed.memberOk: a member at an offset of 2^62 bytes or more is accepted",
         file=TYPED,
         hunks=[("  | some mb => decide (mb.offset < 2 ^ 62)", "  | some mb => true")],
         test=(STRUCTS_TESTS, "typed_member_ok")),
    dict(id="m4s-compobj-array16",
         what="Slice.checkCompObj: a structure (not an array of at least 16 bytes) may be aligned to 16",
         file=SLICE,
         hunks=[("if align == a || (isArr && sz * n ≥ 16 && align == max a 16) then ok else",
                 "if align == a || align == max a 16 then ok else")],
         test=(STRUCTS_TESTS, "comp_obj_align")),
    dict(id="m4s-align-le-16",
         what="Slice.checkAlign: an object of structure type may have any alignment",
         file=SLICE,
         hunks=[("  | none => if align ≤ 16 then ok else", "  | none => if true then ok else")],
         test=(STRUCTS_TESTS, "comp_align_le_16")),
]

# Milestone 4, structures and unions: Codex round 1 on PR #51.
MUTATIONS += [
    dict(id="m4s-r1-member-const",
         what="Slice.memberOk: a structure with a const member is of the slice",
         file=SLICE,
         hunks=[("  !QualType.constHeld m.type && !QualType.volatileHeld m.type &&", "  !QualType.volatileHeld m.type &&")],
         test=(STRUCTS_TESTS, "comp_const_member")),
    dict(id="m4s-r1-member-align",
         what="Slice.memberOk: a member misaligned for its type (its own packed attribute) is of the slice",
         file=SLICE,
         hunks=[("      | some a => decide (0 < a) && m.align == a && m.offset % a == 0 && d.align % a == 0",
                 "      | some a => decide (0 < a) && m.align == a")],
         test=(STRUCTS_TESTS, "comp_member_misaligned")),
    dict(id="m4s-r1-comp-deep",
         what="Slice.deepAll: a structure holding one outside the slice is of it",
         file=SLICE,
         hunks=[("      else p d && deepAllGo cs p fuel (d.members.toList.filterMap (fun m => QualType.heldComp? m.type) ++ todo)",
                 "      else p d && deepAllGo cs p fuel todo")],
         test=(STRUCTS_TESTS, "comp_deep")),
    dict(id="m4s-r1-comp-align16",
         what="Slice.compShallowOk: a structure aligned to 32 (more than the frame's 16) is of the slice",
         file=SLICE,
         hunks=[("    decide (0 < d.align) && 16 % d.align == 0 && d.members.all (memberOk cs d)",
                 "    decide (0 < d.align) && d.members.all (memberOk cs d)")],
         test=(STRUCTS_TESTS, "comp_ok")),
    dict(id="m4s-r1-ptr-comp",
         what="Slice.checkPtrComp: pointer arithmetic on a pointer to a structure outside the slice is accepted",
         file=SLICE,
         hunks=[("    if compOk cs c then ok else\n      reject \"slice.type\" loc \"pointer arithmetic",
                 "    if true then ok else\n      reject \"slice.type\" loc \"pointer arithmetic")],
         test=(STRUCTS_TESTS, "ptr_comp")),
    dict(id="m4s-r1-union-init",
         what="Slice.checkCompInit: a local structure or union needs no initialiser",
         file=SLICE,
         hunks=[("  | some _ => if inits.contains v.name then ok else",
                 "  | some _ => if true then ok else")],
         test=(STRUCTS_TESTS, "comp_init")),
    dict(id="m4s-r1-compobj-arr1",
         what="Slice.checkCompObj: an array of one 16-byte structure may not be aligned to 16",
         file=SLICE,
         hunks=[("(isArr && sz * n ≥ 16 && align == max a 16)", "(n > 1 && sz * n ≥ 16 && align == max a 16)")],
         test=(STRUCTS_TESTS, "comp_arr1_align")),
    dict(id="m4s-r1-local-align",
         what="C.localAlign: a local array of 16 bytes or more has its element's alignment",
         file=C_STEP,
         hunks=[("  | .array _ _, some n => if 16 ≤ n then max lv.align 16 else lv.align",
                 "  | .array _ _, some n => lv.align")],
         test=(C_TESTS_STRUCTS, "local_array_align")),
    dict(id="m4s-r1-member-fit",
         what="Red.member: the structure need not fit in the object (a member of a one-past pointer is defined)",
         file=C_EXPR,
         hunks=[("      compSize (X.L.comps X.act.unit) c = some sz → m.PtrAdd (m.norm p) sz q → mb.offset ≤ sz →\n",
                 "      compSize (X.L.comps X.act.unit) c = some sz → m.PtrAdd (m.norm p) 0 q → mb.offset ≤ sz →\n")],
         test=(C_TESTS_STRUCTS, "member_one_past_ub")),
    dict(id="mc-red-member-commit",
         what="Red.member: an ambiguous base is committed by the member's offset, not the structure's size (nothing at offset 0)",
         file=C_EXPR,
         hunks=[("      Red X (.op (.member e c i) ty [.loc p fp]) m (.loc p' fp) (m.commitAdd p sz)",
                 "      Red X (.op (.member e c i) ty [.loc p fp]) m (.loc p' fp) (m.commitAdd p mb.offset)")],
         test=(C_TESTS_STRUCTS, "member_amb_sub_ub")),
    dict(id="mc-red-member-within",
         what="Red.member: a member need not lie within its structure (offset beyond the size)",
         file=C_EXPR,
         hunks=[("m.PtrAdd (m.norm p) sz q → mb.offset ≤ sz →\n", "m.PtrAdd (m.norm p) sz q → True →\n")],
         test=(C_TESTS_STRUCTS, "member_outside_struct_ub")),
    dict(id="m4s-r1-init-agg-zero",
         what="Step.initAgg: the bytes of a union the initialiser does not set are indeterminate",
         file=C_STEP,
         hunks=[("          (m.update b (Mem.setBytes blk 0 (List.replicate n (.int 0)))))",
                 "          (m.update b (Mem.setBytes blk 0 (List.replicate n .undef))))")],
         test=(C_TESTS_STRUCTS, "union_init_zeroes")),
    dict(id="m4s-r1-init-s-comp",
         what="Step.initS: a structure or union may also be initialised without zeroing it first",
         file=C_STEP,
         hunks=[("a.localVar x = some lv → holdsComp lv.type.ty = false →\n", "a.localVar x = some lv →\n")],
         test=(C_TESTS_STRUCTS, "union_init_zeroes")),
    dict(id="m4s-r1-compmatch-name",
         what="C.compMatch: members are matched across units by position, not name",
         file=C_VAL,
         hunks=[("          mm.1.name == mm.2.name && mm.1.offset == mm.2.offset &&",
                 "          mm.1.offset == mm.2.offset &&")],
         test=(STRUCTS_TESTS, "link_structural")),
    dict(id="m4s-r1-compmatch-offset",
         what="C.compMatch: members at different offsets match across units",
         file=C_VAL,
         hunks=[("          mm.1.name == mm.2.name && mm.1.offset == mm.2.offset &&",
                 "          mm.1.name == mm.2.name &&")],
         test=(STRUCTS_TESTS, "link_structural")),
    dict(id="m4s-r1-compmatch-type",
         what="C.compMatch: members of incompatible types match across units",
         file=C_VAL,
         hunks=[("            mm.1.align == mm.2.align && qtCompatIn R E mm.1.type mm.2.type))",
                 "            mm.1.align == mm.2.align))")],
         test=(C_TESTS_STRUCTS, "compat_members_deep")),
    dict(id="m4s-r1-compatby-diag",
         what="Linked.CompatBy: within one unit, two table entries with the same members are one type",
         file=C_PROG,
         hunks=[("  ∃ R, L.CompRel u₁ u₂ R ∧ (u₁ = u₂ → ∀ a b, R a b = true → a = b) ∧ P R = true",
                 "  ∃ R, L.CompRel u₁ u₂ R ∧ P R = true")],
         test=(C_TESTS_STRUCTS, "compat_same_unit_by_entry")),
]


JUMPTESTS = "VerifiedCC/C/SemTestsJump.lean"
MUTATIONS += [
    dict(id="m4-break-switch",
         what="Cont.breakOut: break passes over the end of a switch to the enclosing loop",
         file=C_STEP,
         hunks=[("  | .seq _ k | .initRest _ _ _ k => k.breakOut", "  | .seq _ k | .initRest _ _ _ k | .endSwitch k => k.breakOut"),
                ("  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k | .endSwitch k => some ([], k)",
                 "  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ _ k => some ([], k)")],
         test=(JUMPTESTS, "break_leaves_switch")),
    dict(id="m4-continue-switch",
         what="Cont.continueAt: continue stops at the end of a switch",
         file=C_STEP,
         hunks=[("  | .seq _ k | .initRest _ _ _ k | .endSwitch k => k.continueAt",
                 "  | .seq _ k | .initRest _ _ _ k => k.continueAt\n  | .endSwitch k => some ([], .endSwitch k)")],
         test=(JUMPTESTS, "continue_skips_switch")),
    dict(id="m4-nested-case",
         what="seek: the case labels of a nested switch count for the enclosing one",
         file=C_STEP,
         hunks=[("    | .label _ => (seek J b).map fun (fs, t) => (.endSwitch :: fs, t)\n    | _ => none",
                 "    | _ => (seek J b).map fun (fs, t) => (.endSwitch :: fs, t)")],
         test=(JUMPTESTS, "nested_case_hidden")),
    dict(id="m4-default-first",
         what="selectCase: the default label wins over a matching case",
         file=C_STEP,
         hunks=[("(seek (.case v) body).orElse fun _ => seek .dflt body", "(seek .dflt body).orElse fun _ => seek (.case v) body")],
         test=(JUMPTESTS, "case_before_default")),
    dict(id="m4-range-hi",
         what="JumpTo.hits: a case range has no upper end",
         file=C_STEP,
         hunks=[("decide (lo ≤ v) && decide (v ≤ hi)", "decide (lo ≤ v)")],
         test=(JUMPTESTS, "case_range")),
    dict(id="m4-kept-dead",
         what="keptOf: a block is kept by any instance of its objects, also a dead one",
         file=C_STEP,
         hunks=[("    | some b => if b ∈ keep then some b else none", "    | some b => some b")],
         test=(JUMPTESTS, "goto_dead_instance_not_kept")),
    dict(id="m4-seq-rest",
         what="seekList: the jump forgets the rest of the compound statement after its target",
         file=C_STEP,
         hunks=[("    | some (fs, t) => some (.seq ss :: fs, t)", "    | some (fs, t) => some (.seq [] :: fs, t)")],
         test=(JUMPTESTS, "duff_case_in_loop")),
    dict(id="m4-loop-frame",
         what="seek: a jump into the body of a do loop does not run the loop on",
         file=C_STEP,
         hunks=[("  | .doWhile b c => (seek J b).map fun (fs, t) => (.loopDo b c :: fs, t)", "  | .doWhile b c => seek J b")],
         test=(JUMPTESTS, "duff_case_in_loop")),
    dict(id="m4-switch-indet",
         what="Step.switchUB: a switch on an indeterminate value is not undefined",
         file=C_STEP,
         hunks=[("  | switchUB {v fp body k a stk m} : (∀ n, v ≠ .int n) →", "  | switchUB {v fp body k a stk m} : (∀ n, v ≠ .int n) → v ≠ .undef →")],
         test=(JUMPTESTS, "switch_indet_ub")),
    dict(id="m4-goto-nofree",
         what="Step.gotoLeave: leaving a block by goto does not end its objects",
         file=C_STEP,
         hunks=[("        (.stmt (.goto l) k₁ a stk (m.freeAll (k.scopes.filter (· ∉ k₁.scopes))))",
                 "        (.stmt (.goto l) k₁ a stk m)")],
         test=(JUMPTESTS, "goto_out_frees")),
    dict(id="m4-goto-keep-all",
         what="Step.gotoS: a goto enters every block of its path anew, also those it does not leave",
         file=C_STEP,
         hunks=[("      keptPart a k.scopes fs k.base = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) →\n      Enter L a m rest k₁ a' m' k' →",
                 "      keptPart a [] fs k.base = (k₁, rest) → (∀ b ∈ k.scopes, b ∈ k₁.scopes) →\n      Enter L a m rest k₁ a' m' k' →")],
         test=(JUMPTESTS, "goto_back_keeps")),
]


# PR 49, Codex round 1: a switch on a missing value, and the blocks
# switchV enters.
MUTATIONS += [
    dict(id="m4-switch-void",
         what="Step.switchUB: a switch on the missing value of a call is not undefined",
         file=C_STEP,
         hunks=[("  | switchUB {v fp body k a stk m} : (∀ n, v ≠ .int n) →", "  | switchUB {v fp body k a stk m} : (∀ n, v ≠ .int n) → v ≠ .void →")],
         test=(JUMPTESTS, "switch_void_ub")),
    dict(id="m4-switchv-path",
         what="Step.switchV: the jump enters none of the blocks on its path",
         file=C_STEP,
         hunks=[("      Enter L a m fs (.endSwitch k) a' m' k' →\n      Step (.expr (.val (.int n) fp) (.switchCond body) k a stk m) none (.stmt t k' a' stk m')",
                 "      Enter L a m [] (.endSwitch k) a' m' k' →\n      Step (.expr (.val (.int n) fp) (.switchCond body) k a stk m) none (.stmt t k' a' stk m')")],
         test=(JUMPTESTS, "switch_enters_scope")),
]

# PR 49, Codex round 1: the frontend's case conversion and duplicate
# check (mutated in the scratch copy's CFrontend package; the package
# itself is not changed), and the jump kinds and exit depth of Lc.
JUMPFE_TESTS = "VerifiedCC/C/SemTestsJumpFrontend.lean"
CFE_BODY = ".lake/packages/CFrontend/CFrontend/Elab/Body.lean"
MUTATIONS += [
    dict(id="m4-fe-case-noconv",
         what="the frontend's addCase: case values not converted to the promoted controlling type",
         file=CFE_BODY,
         hunks=[("  let lo ← wrapCase lo\n  let hi ← wrapCase hi", "  let lo := lo\n  let hi := hi")],
         test=(JUMPFE_TESTS, "frontend_case_converted")),
    dict(id="m4-fe-case-nodup",
         what="the frontend's addCase: duplicate case values accepted",
         file=CFE_BODY,
         hunks=[('  if clash then\n    error pos "stmt.duplicate-case"', '  if false then\n    error pos "stmt.duplicate-case"')],
         test=(JUMPFE_TESTS, "frontend_case_duplicate")),
]

# Issue 55: a switch from its statement, and a jump that can be placed is
# not also undefined.
MUTATIONS += [
    dict(id="m4-switchS-discard",
         what="Step.switchS: the controlling expression's value is discarded",
         file=C_STEP,
         hunks=[("      (.expr (.src e) (.switchCond body) k a stk m)", "      (.expr (.src e) .discard k a stk m)")],
         test=(JUMPTESTS, "switch_entry_skip")),
    dict(id="m4-switch-enterub-always",
         what="Step.switchEnterUB: a jump whose blocks can be placed may be undefined too",
         file=C_STEP,
         hunks=[("      (¬ ∃ a' m' k', Enter L a m fs (.endSwitch k) a' m' k') →\n", "")],
         test=(JUMPTESTS, "switch_placed_defined")),
]

# Milestone 4, lane B2a: do, for, break and continue in the intake.
SCOPE = "VerifiedCCSpec/Frontend/Scoped.lean"
SCOPE_TESTS = "VerifiedCC/Proof/Progress/ScopeTests.lean"
MUTATIONS += [
    dict(id="m4-jumps-anywhere",
         what="Typed.jumps: break may be outside every loop and switch (Cont.breakOut finds none)",
         file=TYPED,
         hunks=[("  | .break => brk\n", "  | .break => true\n")],
         test=(LOWER_TESTS, "typed_jumps")),
    dict(id="m4-jumps-loop-context",
         what="Typed.jumps: a loop's body has the context of the loop, not inside it",
         file=TYPED,
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b _ => jumps true true b",
                 "  | .while _ b | .doWhile b _ | .for _ _ b _ => jumps brk cont b")],
         test=(LOWER_TESTS, "typed_jumps")),
    dict(id="m4-func-jumps",
         what="Typed.func: a function body's break and continue need not be inside a loop",
         file=TYPED,
         hunks=[("  stmtScoped (b.params.toList.map (·.var.name)) b.body &&\n  jumps false false b.body",
                 "  stmtScoped (b.params.toList.map (·.var.name)) b.body")],
         test=(LOWER_TESTS, "typed_func_jumps")),
    dict(id="m4-dowhile-scalar",
         what="Typed.stmt: the condition of a do statement need not be scalar",
         file=TYPED,
         hunks=[("  | .doWhile b c => expr X c && isScalar c && stmt X ret b",
                 "  | .doWhile b c => expr X c && stmt X ret b")],
         test=(LOWER_TESTS, "typed_loop_conds")),
    dict(id="m4-dowhile-body",
         what="Typed.stmt: the body of a do statement is not typed",
         file=TYPED,
         hunks=[("  | .doWhile b c => expr X c && isScalar c && stmt X ret b",
                 "  | .doWhile b c => expr X c && isScalar c")],
         test=(LOWER_TESTS, "typed_loop_parts")),
    dict(id="m4-for-scalar",
         what="Typed.stmt: the condition of a for statement need not be scalar",
         file=TYPED,
         hunks=[("      | some c => expr X c && isScalar c\n", "      | some c => expr X c\n")],
         test=(LOWER_TESTS, "typed_loop_conds")),
    dict(id="m4-for-step",
         what="Typed.stmt: the step of a for statement is not typed",
         file=TYPED,
         hunks=[("      | some e => expr X e\n", "      | some e => true\n")],
         test=(LOWER_TESTS, "typed_loop_parts")),
    dict(id="m4-for-scoped",
         what="Typed.stmtScoped: the condition of a for statement is not scoped",
         file=TYPED,
         hunks=[("      | some c => exprScoped inScope c\n", "      | some c => true\n")],
         test=(LOWER_TESTS, "typed_loop_scoped")),
    dict(id="m4-dowhile-scoped",
         what="Typed.stmtScoped: the condition of a do statement is not scoped",
         file=TYPED,
         hunks=[("  | .while c b | .doWhile b c => exprScoped inScope c && stmtScoped inScope b",
                 "  | .while c b => exprScoped inScope c && stmtScoped inScope b\n  | .doWhile b _ => stmtScoped inScope b")],
         test=(LOWER_TESTS, "typed_loop_scoped")),
    dict(id="m4-slice1-dowhile-cond",
         what="Slice.checkStmt: the condition of a do statement is not checked",
         file=SLICE,
         hunks=[("  | .doWhile b c => checkStmt loc b ++ checkExpr c", "  | .doWhile b c => checkStmt loc b")],
         test=(INTAKE_TESTS, "doWhile_parts_checked")),
    dict(id="m4-slice1-for-step",
         what="Slice.checkStmt: the step of a for statement is not checked",
         file=SLICE,
         hunks=[("      | some e => checkDiscarded e ++ checkExpr e (discarded := true)\n      | none => ok) ++ checkStmt loc b",
                 "      | some e => checkDiscarded e\n      | none => ok) ++ checkStmt loc b")],
         test=(INTAKE_TESTS, "for_parts_checked")),
    dict(id="m4-slice1-for-body",
         what="Slice.checkStmt: the body of a for statement is not checked",
         file=SLICE,
         hunks=[("      | none => ok) ++ checkStmt loc b", "      | none => ok)")],
         test=(INTAKE_TESTS, "for_parts_checked")),
    dict(id="m4-scoped1-for-cond",
         what="Scoped (scS): the condition of a for statement is not scoped",
         file=SCOPE,
         hunks=[("      | some c => scE B c\n", "      | some c => true\n")],
         test=(SCOPE_TESTS, "scS_loops")),
    dict(id="m4-scoped1-dowhile-cond",
         what="Scoped (scS): the condition of a do statement is not scoped",
         file=SCOPE,
         hunks=[("  | .while c b | .doWhile b c => scE B c && scS B b",
                 "  | .while c b => scE B c && scS B b\n  | .doWhile b _ => scS B b")],
         test=(SCOPE_TESTS, "scS_loops")),
]

# --- Milestone 4, lane B2a, review round 1: for clause 1 declares only
#     objects (Driver/Frontend.lean), continue in do and step-only for
#     loops (C/Step.lean), loop bodies scoped on their own ---
MUTATIONS += [
    dict(id="m4-do-continue-body",
         what="nullDo: the end of a do loop's body (and continue) runs the body again without the condition",
         file=C_STEP,
         hunks=[("      (.expr (.src c) (.doCond body c) k a stk m)\n", "      (.stmt (.doWhile body c) k a stk m)\n")],
         test=(JUMPTESTS, "continue_do_cond")),
    dict(id="m4-for-continue-no-step",
         what="nullForStep: the end of a for loop's body (and continue) skips the step",
         file=C_STEP,
         hunks=[("      (.expr (.src e) (.forStep cond (some e) body i) k a stk m)\n", "      (.stmt (.for cond (some e) body i) k a stk m)\n")],
         test=(JUMPTESTS, "for_no_cond_step")),
    dict(id="m4-dowhile-scoped-body",
         what="Typed.stmtScoped: the body of a do statement is not scoped",
         file=TYPED,
         hunks=[("  | .while c b | .doWhile b c => exprScoped inScope c && stmtScoped inScope b",
                 "  | .while c b => exprScoped inScope c && stmtScoped inScope b\n  | .doWhile _ c => exprScoped inScope c")],
         test=(LOWER_TESTS, "typed_loop_scoped")),
    dict(id="m4-scoped1-dowhile-body",
         what="Scoped (scS): the body of a do statement is not scoped",
         file=SCOPE,
         hunks=[("  | .while c b | .doWhile b c => scE B c && scS B b",
                 "  | .while c b => scE B c && scS B b\n  | .doWhile _ c => scE B c")],
         test=(SCOPE_TESTS, "scS_loops")),
]

# Milestone 4, structures and unions: Codex round 2 on PR #51.
MUTATIONS += [
    dict(id="m4s-r2-member-enum",
         what="Slice.memberOk: a member of an enumerated type (compared across units by index) is of the slice",
         file=SLICE,
         hunks=[("!QualType.volatileHeld m.type && !QualType.hasEnum m.type &&", "!QualType.volatileHeld m.type &&")],
         test=(STRUCTS_TESTS, "comp_member_align_enum")),
    dict(id="m4s-r2-member-explicit-align",
         what="Slice.memberOk: a member aligned beyond its type's alignment is of the slice",
         file=SLICE,
         hunks=[("decide (0 < a) && m.align == a && m.offset % a == 0", "decide (0 < a) && m.offset % a == 0")],
         test=(STRUCTS_TESTS, "comp_member_align_enum")),
    dict(id="m4s-r2-deep-seen",
         what="Slice.deepAllGo: an entry is visited once per path to it (exponential in shared entries)",
         file=SLICE,
         hunks=[("      if seen[c]?.getD false then deepAllGo cs p fuel todo seen", "      if false then deepAllGo cs p fuel todo seen")],
         test=(STRUCTS_TESTS, "comp_shared_linear")),
    dict(id="m4s-r2-init-dest",
         what="Slice.compInitStep: a store into a subobject of a type outside the slice (volatile) is accepted",
         file=SLICE,
         hunks=[("       if (QualType.slice? sty).isSome && initFits cs ty off sty ||",
                 "       if initFits cs ty off sty ||")],
         test=(STRUCTS_TESTS, "init_dest")),
    dict(id="m4s-r2-init-dest-obj",
         what="Slice.compInitStep: the initialisers of an object whose type is outside the slice are refused "
              "as well as its type",
         file=SLICE,
         hunks=[("         (QualType.object? ty).isNone && (QualType.compObject? ty).isNone then ok else",
                 "         false then ok else")],
         test=(STRUCTS_TESTS, "init_dest_bad_object")),
]
# Milestone 4, structures and unions: Codex round 3 on PR #51.
MUTATIONS += [
    dict(id="m4s-r3-member-volatile",
         what="Slice.memberOk: a volatile member is of the slice",
         file=SLICE,
         hunks=[("  !QualType.constHeld m.type && !QualType.volatileHeld m.type &&", "  !QualType.constHeld m.type &&")],
         test=(STRUCTS_TESTS, "comp_volatile_member")),
    dict(id="m4s-r3-enum-reach-ptr",
         what="Slice.reachAllGo: only members held by value are followed (not pointer members)",
         file=SLICE,
         hunks=[("      else p d && reachAllGo cs p fuel (d.members.toList.flatMap (fun m => QualType.comps m.type) ++ todo)",
                 "      else p d && reachAllGo cs p fuel (d.members.toList.filterMap (fun m => QualType.heldComp? m.type) ++ todo)")],
         test=(STRUCTS_TESTS, "enum_reach")),
    dict(id="m4s-r3-enum-reach-seen",
         what="Slice.reachAllGo: an entry is visited once per path to it (exponential in shared entries)",
         file=SLICE,
         hunks=[("      if seen[c]?.getD false then reachAllGo cs p fuel todo seen",
                 "      if false then reachAllGo cs p fuel todo seen")],
         test=(STRUCTS_TESTS, "comp_shared_linear")),
    dict(id="m4s-r3-enum-reach-unit",
         what="Slice.checkLinkReach: the walk from the unit's types is skipped",
         file=SLICE,
         hunks=[("  if reachAll p.composites linkFree roots then ok else", "  if true then ok else")],
         test=(STRUCTS_TESTS, "enum_reach_unit")),
    dict(id="m4s-r3-enum-reach-roots",
         what="Slice.checkLinkReach: the globals' types are no roots",
         file=SLICE,
         hunks=[("  let roots := gs.flatMap globalRoots ++ fs.flatMap funRoots",
                 "  let roots := fs.flatMap funRoots")],
         test=(STRUCTS_TESTS, "enum_reach_unit")),
    dict(id="m4s-r3-comp-init-struct",
         what="Slice.checkCompInit: a local of the first table entry (a structure, not a union) needs no initialiser",
         file=SLICE,
         hunks=[("  | some _ => if inits.contains v.name then ok else",
                 "  | some c => if c == 0 || inits.contains v.name then ok else")],
         test=(STRUCTS_TESTS, "comp_init")),
]

# --- Milestone 4, lane A2: the follow-ups of the integer slice (issue #48)
# and _Bool, against tests/lean/DriverTests.lean and tests/lean/BoolTests.lean.
BOOL_TESTS = "tests/lean/BoolTests.lean"
MUTATIONS += [
    dict(id="m4b-tobool-any",
         what="Slice.toBoolConv: a toBool conversion to a type other than _Bool is accepted",
         file=SLICE,
         hunks=[("(QualType.slice? src).isSome && QualType.slice? dst == some (.int .bool)",
                 "(QualType.slice? src).isSome")],
         test=(BOOL_TESTS, "bool_intake")),
    dict(id="m4b-intconv-bool",
         what="Slice.intToIntConv: an integer conversion to _Bool is accepted, which C makes a "
              "comparison with 0 and the lowering a truncation",
         file=SLICE,
         hunks=[("  | some (.int _), some (.int k) => k != .bool", "  | some (.int _), some (.int k) => true")],
         test=(BOOL_TESTS, "bool_intake")),
    dict(id="m4b-compound-bool",
         what="Slice.checkExpr: a compound assignment to a _Bool is accepted",
         file=SLICE,
         hunks=[("    (if notBoolTy a.ty then ok else\n      reject \"slice.expr\" loc \"a compound assignment",
                 "    (if true then ok else\n      reject \"slice.expr\" loc \"a compound assignment")],
         test=(BOOL_TESTS, "bool_intake")),
    dict(id="m4b-incdec-bool",
         what="Slice.checkExpr: '++' or '--' of a _Bool is accepted",
         file=SLICE,
         hunks=[("    (if notBoolTy a.ty then ok else\n      reject \"slice.expr\" loc \"'++'",
                 "    (if true then ok else\n      reject \"slice.expr\" loc \"'++'")],
         test=(BOOL_TESTS, "bool_intake")),
    dict(id="m4b-boolparam",
         what="Slice.checkFunction: a definition with a _Bool parameter is accepted (Typed then "
              "refuses it as an internal error, not a diagnostic)",
         file=SLICE,
         hunks=[("      (if notBoolTy p.var.type then ok else", "      (if true then ok else")],
         test=(BOOL_TESTS, "bool_intake")),
    dict(id="m4b-typed-tobool",
         what="Typed: a toBool conversion of any type is typed",
         file=TYPED,
         hunks=[("  | .conv .toBool e _ _ => expr X e && isScalar e && qIsBool ty",
                 "  | .conv .toBool e _ _ => expr X e && isScalar e")],
         test=(BOOL_TESTS, "bool_typed")),
    dict(id="m4b-arith-bool",
         what="Typed.arithOk: arithmetic is typed in _Bool",
         file=TYPED,
         hunks=[("  | some (.int ik) => ik != .bool && decide (k = kindOf ik)",
                 "  | some (.int ik) => decide (k = kindOf ik)")],
         test=(BOOL_TESTS, "bool_typed")),
]


# PR #43, Codex round 4: publication only into a stable output directory.
MUTATIONS += [
    dict(id="p43r4-dst-any-dollar",
         what="hasDst: every $ taken for a dynamic string token (a literal $debug refused)",
         file=ELF,
         hunks=[("      braced || bare || go rest\n    | _ :: rest => go rest\n  go cs\n",
                 "      braced || bare || go rest\n    | _ :: rest => go rest\n  s.contains '$'\n")],
         test=(ELFTESTS, "dst_tokens")),
    dict(id="p43r4-dst-boundary",
         what="hasDst: an unbraced token name may go on ($ORIGINAL taken for $ORIGIN)",
         file=ELF,
         hunks=[("          !((rest.drop n.length).head?.any fun c => c.isAlphanum || c == '_')\n", "          true\n")],
         test=(ELFTESTS, "dst_tokens")),
    dict(id="p43r4-dst-braced",
         what="hasDst: a braced token (${ORIGIN}) not recognised",
         file=ELF,
         hunks=[("      braced || bare || go rest\n", "      bare || go rest\n")],
         test=(ELFTESTS, "dst_tokens")),
]


# --- Milestone 4, lane B2b: switch, case and default in the first slice
#     (Frontend/Slice.lean, Frontend/Typed.lean, Proof/Progress/Scope.lean,
#     C/Step.lean) ---
MUTATIONS += [
    dict(id="m4-slice1-switch-init",
         what="Slice.checkStmt: a switch label past an initialisation is not refused (slice.jump-init)",
         file=SLICE,
         hunks=[("      (if casePastInit false b then", "      (if false then")],
         test=(INTAKE_TESTS, "switch_past_init_rejected")),
    dict(id="m4-slice1-switch-init-seq",
         what="casePastInitList: the initialisations earlier in a block are forgotten",
         file=SLICE,
         hunks=[("  | s :: ss => casePastInit seen s || casePastInitList (seen || initsAt s) ss",
                 "  | s :: ss => casePastInit seen s || casePastInitList seen ss")],
         test=(INTAKE_TESTS, "switch_past_init_rejected")),
    dict(id="m4-slice1-switch-init-block",
         what="casePastInit: a nested block forgets the initialisations of the blocks around it",
         file=SLICE,
         hunks=[("  | .block _ body => casePastInitArr seen body", "  | .block _ body => casePastInitArr false body")],
         test=(INTAKE_TESTS, "switch_past_init_rejected")),
    dict(id="m4-slice1-switch-init-loop",
         what="casePastInit: the labels inside a loop of the switch body are not looked at",
         file=SLICE,
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b _ => casePastInit seen b\n",
                 "  | .while _ _ | .doWhile _ _ | .for _ _ _ _ => false\n")],
         test=(INTAKE_TESTS, "switch_past_init_rejected")),
    dict(id="m4-slice1-switch-init-nested",
         what="casePastInit: the labels of a nested switch count for the outer one",
         file=SLICE,
         hunks=[("  | .switch _ _ | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null\n",
                 "  | .switch _ b => casePastInit seen b\n  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null\n")],
         test=(INTAKE_TESTS, "switch_accepted")),
    dict(id="m4-slice1-switch-body",
         what="Slice.checkStmt: the body of a switch is not checked",
         file=SLICE,
         hunks=[("    checkExpr e ++ checkStmt e.loc b ++\n", "    checkExpr e ++\n")],
         test=(INTAKE_TESTS, "switch_parts_checked")),
    dict(id="m4-typed1-switch-int",
         what="Typed.stmt: the controlling expression of a switch need not have an integer type",
         file=TYPED,
         hunks=[("  | .switch e b => expr X e && isIntTy e && stmt X ret b &&", "  | .switch e b => expr X e && stmt X ret b &&")],
         test=(LOWER_TESTS, "typed_switch")),
    dict(id="m4-typed1-case-fits",
         what="Typed.stmt: a case value need not be a value of the controlling expression's type",
         file=TYPED,
         hunks=[("      (caseRanges b).all fun r => constOk e.ty r.1 && constOk e.ty r.2\n",
                 "      (caseRanges b).all fun r => constOk e.ty r.1\n")],
         test=(LOWER_TESTS, "typed_switch")),
    dict(id="m4-typed1-switch-body",
         what="Typed.stmt: the statement of a default label is not typed",
         file=TYPED,
         hunks=[("  | .case _ _ s | .default s | .label _ s => stmt X ret s\n  | .goto _ => true",
                 "  | .case _ _ s | .label _ s => stmt X ret s\n  | .default _ => true\n  | .goto _ => true")],
         test=(LOWER_TESTS, "typed_switch")),
    dict(id="m4-typed1-jumps-switch-cont",
         what="Typed.jumps: a continue inside a switch needs no loop",
         file=TYPED,
         hunks=[("  | .switch _ b => jumps true cont b", "  | .switch _ b => jumps true true b")],
         test=(LOWER_TESTS, "typed_jumps")),
    dict(id="m4-typed1-jumps-switch-brk",
         what="Typed.jumps: a break inside a switch needs a loop",
         file=TYPED,
         hunks=[("  | .switch _ b => jumps true cont b", "  | .switch _ b => jumps brk cont b")],
         test=(LOWER_TESTS, "typed_jumps")),
    dict(id="m4-scoped1-switch-cond",
         what="Scoped (scS): the controlling expression of a switch is not scoped",
         file=SCOPE,
         hunks=[("  | .switch e b => scE B e && scS B b", "  | .switch _ b => scS B b")],
         test=(SCOPE_TESTS, "scS_switch")),
    dict(id="m4-scoped1-case-body",
         what="Scoped (scS): the statement of a case label is not scoped",
         file=SCOPE,
         hunks=[("  | .case _ _ s | .default s | .label _ s => scS B s", "  | .case _ _ _ => true\n  | .default s | .label _ s => scS B s")],
         test=(SCOPE_TESTS, "scS_switch")),
    dict(id="m4-switch-ptr-ub",
         what="switchUB: a switch on a pointer has no rule",
         file=C_STEP,
         hunks=[("  | switchUB {v fp body k a stk m} : (∀ n, v ≠ .int n) →", "  | switchUB {v fp body k a stk m} : (∀ n p, v ≠ .int n ∧ v ≠ .ptr p) →")],
         test=(JUMPTESTS, "switch_ptr_ub")),
]


# Milestone 4, lane B2b: labels and goto in the first slice (the intake's
# checkGotos, Typed.labelsOk, and the scoping of a labelled statement).
MUTATIONS += [
    dict(id="m4-slice1-goto-missing",
         what="Slice.gotoProblems: a goto with no label in its function is not refused (slice.goto)",
         file=SLICE,
         hunks=[("  | none => reject \"slice.goto\" loc s!\"'goto {g.name}' has no label '{g.name}' in its function\"",
                 "  | none => ok")],
         test=(INTAKE_TESTS, "goto_rejected")),
    dict(id="m4-slice1-label-twice",
         what="Slice.checkGotos: a label defined twice in a function is not refused (slice.goto)",
         file=SLICE,
         hunks=[("  (if (labels.map (·.name)).Nodup then ok else", "  (if true then ok else")],
         test=(INTAKE_TESTS, "goto_rejected")),
    dict(id="m4-slice1-goto-init",
         what="Slice.gotoProblems: a goto into an object's scope past its initialisation is not refused (slice.jump-init)",
         file=SLICE,
         hunks=[("    (if l.inits.all (· ∈ g.inits) then ok else", "    (if true then ok else")],
         test=(INTAKE_TESTS, "goto_rejected")),
    dict(id="m4-slice1-goto-init-seq",
         what="Slice.sitesList: the initialisations earlier in a block are forgotten",
         file=SLICE,
         hunks=[("    let b := sitesList (inits ++ initNames s) blks scope a.1 ss", "    let b := sitesList inits blks scope a.1 ss")],
         test=(INTAKE_TESTS, "goto_rejected")),
    dict(id="m4-slice1-goto-loop",
         what="Slice.sites: the labels inside a loop or switch are not found",
         file=SLICE,
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => sites inits blks scope n b",
                 "  | .while _ _ | .doWhile _ _ | .for _ _ _ _ | .switch _ _ => (n, [])")],
         test=(INTAKE_TESTS, "goto_rejected")),
    dict(id="m4-slice1-goto-back",
         what="Slice.gotoProblems: a goto back inside a block with an object without an initialiser is not refused (slice.goto-back)",
         file=SLICE,
         hunks=[("    (if l.pos < g.pos && l.blocks.any (· ∈ g.blocks) then", "    (if false then")],
         test=(INTAKE_TESTS, "goto_rejected")),
    dict(id="m4-slice1-goto-back-uninit",
         what="Slice.sites: no block counts as having an object without an initialiser",
         file=SLICE,
         hunks=[("    let uninit := xs.toList.any fun x => !(body.toList.any fun s => x ∈ initNames s)",
                 "    let uninit := false")],
         test=(INTAKE_TESTS, "goto_rejected")),
    dict(id="m4-slice1-goto-back-forward",
         what="Slice.gotoProblems: a forward goto inside a block with an object without an initialiser is refused as going back",
         file=SLICE,
         hunks=[("    (if l.pos < g.pos && l.blocks.any (· ∈ g.blocks) then", "    (if l.blocks.any (· ∈ g.blocks) then")],
         test=(INTAKE_TESTS, "goto_accepted")),
    dict(id="m4-slice1-goto-reinit",
         what="Slice.gotoProblems: a goto back over the initialisation of an aggregate in a block it stays in is not refused (slice.goto-reinit)",
         file=SLICE,
         hunks=[("    (if g.inits.any (fun x => x ∈ agg && x ∉ l.inits && x ∈ l.scope) then", "    (if false then")],
         test=(INTAKE_TESTS, "goto_reinit_rejected")),
    dict(id="m4-slice1-goto-reinit-agg",
         what="Slice.checkFunction: no local counts as an aggregate",
         file=SLICE,
         hunks=[("      | .array .. | .composite .. => some v.name", "      | .array .. | .composite .. => none")],
         test=(INTAKE_TESTS, "goto_reinit_rejected")),
    dict(id="m4-slice1-goto-reinit-scope",
         what="Slice.sites: a block's objects are not in scope inside it",
         file=SLICE,
         hunks=[("    sitesArr inits (if uninit then n :: blks else blks) (scope ++ xs.toList) (n + 1) body",
                 "    sitesArr inits (if uninit then n :: blks else blks) scope (n + 1) body")],
         test=(INTAKE_TESTS, "goto_reinit_rejected")),
    dict(id="m4-typed1-labels-nodup",
         what="Typed.labelsOk: the labels of a function body need not be distinct",
         file=TYPED,
         hunks=[("  (labelNames body).Nodup && (gotoNames body).all (· ∈ labelNames body)",
                 "  (gotoNames body).all (· ∈ labelNames body)")],
         test=(LOWER_TESTS, "typed_labels")),
    dict(id="m4-typed1-labels-goto",
         what="Typed.labelsOk: a goto need not name a label of the function body",
         file=TYPED,
         hunks=[("  (labelNames body).Nodup && (gotoNames body).all (· ∈ labelNames body)",
                 "  (labelNames body).Nodup")],
         test=(LOWER_TESTS, "typed_labels")),
    dict(id="m4-typed1-labelnames-loop",
         what="Typed.labelNames: the labels inside a loop or switch are not found",
         file=TYPED,
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => labelNames b",
                 "  | .while _ _ | .doWhile _ _ | .for _ _ _ _ | .switch _ _ => []")],
         test=(LOWER_TESTS, "typed_labels")),
    dict(id="m4-typed1-label-body",
         what="Typed.stmt: the statement of a label is not typed",
         file=TYPED,
         hunks=[("  | .case _ _ s | .default s | .label _ s => stmt X ret s\n  | .goto _ => true",
                 "  | .case _ _ s | .default s => stmt X ret s\n  | .label _ _ | .goto _ => true")],
         test=(LOWER_TESTS, "typed_labels")),
    dict(id="m4-scoped1-label-body",
         what="Scoped (scS): the statement of a label is not scoped",
         file=SCOPE,
         hunks=[("  | .case _ _ s | .default s | .label _ s => scS B s", "  | .case _ _ s | .default s => scS B s")],
         test=(SCOPE_TESTS, "scS_label")),
]


# Milestone 4, volatile, part (a): the semantics of volatile accesses.
VOL_TESTS = "VerifiedCC/C/SemTestsVolatile.lean"
VOLFE_TESTS = "VerifiedCC/C/SemTestsVolatileFrontend.lean"
MUTATIONS += [
    dict(id="m4v-read-stored",
         what="VolStep.load: a volatile read's value is not tied to the value stored",
         file=C_STEP,
         hunks=[("      accessOf L.target e.ty = some (c, al) → m.Load c al p b off m₁ v → m₁.Reveal b m₂ base →",
                 "      accessOf L.target e.ty = some (c, al) → (∃ v', m.Load c al p b off m₁ v') → m₁.Reveal b m₂ base →")],
         test=(VOL_TESTS, "vol_read_only_stored")),
    dict(id="m4v-read-silent",
         what="Red.load: a volatile lvalue is read silently, without its event",
         file=C_EXPR,
         hunks=[("  | load {e cst fe ty p fp m c al b off m' v} : e.ty.quals.volatile = false →",
                 "  | load {e cst fe ty p fp m c al b off m' v} : True →")],
         test=(VOL_TESTS, "vol_read_not_silent")),
    dict(id="m4v-read-addr",
         what="VolStep.load: the event has the block's address, not the accessed byte's",
         file=C_STEP,
         hunks=[("      VolStep (.op (.conv .lvalue e cst fe) ty [.loc p fp]) m (.vol false (base + off) av)",
                 "      VolStep (.op (.conv .lvalue e cst fe) ty [.loc p fp]) m (.vol false base av)")],
         test=(VOL_TESTS, "vol_read_stored_value")),
    dict(id="m4v-store-value",
         what="VolStep.store: the event's value is not tied to the stored value",
         file=C_STEP,
         hunks=[("      VolAbi L.target m₂ l.ty.ty v m₃ av →\n", "      (VolAbi L.target m₂ l.ty.ty v m₃ av ∨ m₃ = m₂) →\n")],
         test=(VOL_TESTS, "vol_store_value_is_event")),
    dict(id="m4v-store-clash",
         what="VolStep.store: a volatile store unsequenced with a side effect on its object is defined",
         file=C_STEP,
         hunks=[("      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, touchKind c l⟩ → m₁.Reveal b m₂ base →",
                 "      m₁.Reveal b m₂ base →")],
         test=(VOL_TESTS, "vol_store_clash_ub")),
    dict(id="m4v-comma-settle",
         what="Red.commaL: the comma's sequence point does not settle its first operand, so "
              "`v = (v = 1, 2)` is undefined",
         file=C_EXPR,
         hunks=[("      Red X (.op (.comma a b) ty [k]) m (.seqd (.comma a b) ty fp.settle (.src b)) m",
                 "      Red X (.op (.comma a b) ty [k]) m (.seqd (.comma a b) ty fp (.src b)) m")],
         test=(VOL_TESTS, "vol_comma_order")),
    dict(id="m4v-ub-none",
         what="VolRedex: a volatile read with no step is not undefined (stuck instead)",
         file=C_STEP,
         hunks=[("  | .op (.conv .lvalue e _ _) _ [.loc _ _] =>\n      e.ty.quals.volatile = true ∧ (accessOf T e.ty).isSome",
                 "  | .op (.conv .lvalue e _ _) _ [.loc _ _] =>\n      False ∧ (accessOf T e.ty).isSome")],
         test=(VOL_TESTS, "vol_misaligned_ub")),
    dict(id="m4v-not-recorded",
         what="Step.vol: a volatile access in a callback is not in the pending call's history",
         file=C_STEP,
         hunks=[("      Step (.expr e c k a stk m) (some ev) (.expr e' c k a (recordEv stk ev) m')",
                 "      Step (.expr e c k a stk m) (some ev) (.expr e' c k a stk m')")],
         test=(VOL_TESTS, "vol_step_event")),
    dict(id="m4v-record-internal",
         what="recordEv: an event under an internal call's frame is not recorded for the pending call below it",
         file=C_STEP,
         hunks=[("  | .internal e c k a :: stk, ev => .internal e c k a :: recordEv stk ev",
                 "  | .internal e c k a :: stk, _ => .internal e c k a :: stk")],
         test=(VOL_TESTS, "vol_step_event_internal")),
    dict(id="m4v-init-silent",
         what="Step.initV: initialising a volatile object is silent",
         file=C_STEP,
         hunks=[("  | initV {v fp b off ty k a stk m c al m'} : accessOf L.target ty = some (c, al) → ty.quals.volatile = false →",
                 "  | initV {v fp b off ty k a stk m c al m'} : accessOf L.target ty = some (c, al) →")],
         test=(VOL_TESTS, "vol_init_not_silent")),
    dict(id="m4v-init-noevent",
         what="Step.initVol: the initialisation of a volatile object makes no event",
         file=C_STEP,
         hunks=[("      Step (.expr (.val v fp) (.init b off ty) k a stk m) (some (.vol true (base + off) av))",
                 "      Step (.expr (.val v fp) (.init b off ty) k a stk m) none")],
         test=(VOL_TESTS, "vol_init_event")),
    dict(id="m4v-zero-silent",
         what="Step.initZero: zeroing an element of a volatile array is silent",
         file=C_STEP,
         hunks=[("      subobject L.target (L.comps a.unit) ty path.toList = some (off, sty) → hasVolatile sty = false →",
                 "      subobject L.target (L.comps a.unit) ty path.toList = some (off, sty) →")],
         test=(VOL_TESTS, "vol_zero_not_silent")),
    dict(id="m4v-zero-array",
         what="hasVolatile: an array of volatile elements has no volatile part, so it is zeroed silently",
         file=C_STEP,
         hunks=[("    | .array e _ => hasVolatile e\n", "    | .array _ _ => false\n")],
         test=(VOL_TESTS, "vol_zero_all_split")),
    dict(id="m4v-param-entry",
         what="CallStep.internalVol: a call to a function with volatile parameters enters its body, "
              "without writing them",
         file=C_STEP,
         hunks=[("      CallStep log e c k a stk m none (.stmt (volEntry body) (.endBlock bs .stop) a' (.internal e' c k a :: stk) m')",
                 "      CallStep log e c k a stk m none (.stmt body.body (.endBlock bs .stop) a' (.internal e' c k a :: stk) m')")],
         test=(VOL_TESTS, "call_vol_param_entry")),
    dict(id="m4v-callin-entry",
         what="Step.callInVol: a callback into a function with volatile parameters enters its body, "
              "without writing them",
         file=C_STEP,
         hunks=[("        (.stmt (volEntry body) (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops)) m₃)",
                 "        (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn f args ops)) m₃)")],
         test=(VOL_TESTS, "callIn_vol_param_entry")),
    dict(id="m4v-param-all",
         what="volEntry: every parameter is written, not only the volatile ones",
         file=C_STEP,
         hunks=[("    if p.var.type.quals.volatile then some (.init p.var.name #[.store #[] (paramRead p)]) else none).toArray.push",
                 "    some (.init p.var.name #[.store #[] (paramRead p)])).toArray.push")],
         test=(VOL_TESTS, "vol_param_entry")),
    dict(id="m4v-param-read-vol",
         what="paramRead: a volatile parameter's stored value is read through a volatile lvalue (a read event)",
         file=C_STEP,
         hunks=[("(.mk t.ty { t.quals with volatile := false } t.written)", "(.mk t.ty t.quals t.written)")],
         test=(VOL_TESTS, "vol_param_entry")),
    dict(id="m4v-fe-discard",
         what="the frontend's expression statement: no lvalue conversion, so `v;` would not read v",
         file=CFE_BODY,
         hunks=[("    return .expr (← elabRValue e)\n  | .if _ cnd t e =>",
                 "    return .expr (← elabRaw e)\n  | .if _ cnd t e =>")],
         test=(VOLFE_TESTS, "frontend_discarded_volatile_read")),
]


# Milestone 4, volatile, part (a), Codex round 2 (PR #71).
MUTATIONS += [
    dict(id="m4v-ptr-expose-init",
         what="Step.initVol: the event's value is ToAbi's, which exposes a pointer's pointee",
         file=C_STEP,
         hunks=[("      VolAbi L.target m₂ ty.ty v m₃ av →\n      Step (.expr (.val v fp) (.init b off ty) k a stk m) (some",
                 "      ToAbi L.target m₂ ty.ty v m₃ av →\n      Step (.expr (.val v fp) (.init b off ty) k a stk m) (some")],
         test=(VOL_TESTS, "vol_ptr_init_private")),
    dict(id="m4v-ptr-expose-load",
         what="VolStep.load: the event's value is ToAbi's, which exposes a pointer's pointee",
         file=C_STEP,
         hunks=[("      VolAbi L.target m₂ e.ty.ty v m₃ av →\n", "      ToAbi L.target m₂ e.ty.ty v m₃ av →\n")],
         test=(VOL_TESTS, "vol_ptr_load_private")),
    dict(id="m4v-ptr-expose-store",
         what="VolStep.store: the event's value is ToAbi's, which exposes a pointer's pointee",
         file=C_STEP,
         hunks=[("      VolAbi L.target m₂ l.ty.ty v m₃ av →\n", "      ToAbi L.target m₂ l.ty.ty v m₃ av →\n")],
         test=(VOL_TESTS, "vol_ptr_store_private")),
    dict(id="m4v-placed",
         what="Step.volUB: a volatile access undefined only for some placements is defined",
         file=C_STEP,
         hunks=[("      (¬ ∃ ev r'' m', VolStep L r m₁ ev r'' m') → Step (.expr e c k a stk m) none .wrong",
                 "      (¬ ∃ ev r'' m', VolStep L r m ev r'' m') → Step (.expr e c k a stk m) none .wrong")],
         test=(VOL_TESTS, "vol_bool_placement_ub")),
    dict(id="m4v-init-order",
         what="Step.initStore: a volatile subobject's initialiser may be taken before an earlier one's",
         file=C_STEP,
         hunks=[("      (hasVolatile sty = true → ∀ st ∈ steps.take i, volStep L.target (L.comps a.unit) ty st = false) →\n",
                 "")],
         test=(VOL_TESTS, "vol_init_list_order")),
    dict(id="m4v-zero-order",
         what="Step.initZeroVol: a volatile element may be zeroed before an earlier one",
         file=C_STEP,
         hunks=[("      (∀ st ∈ steps.take i, volStep L.target (L.comps a.unit) ty st = false) →\n", "")],
         test=(VOL_TESTS, "vol_zero_all_in_order")),
    dict(id="m4v-zero-split",
         what="Step.initZeroSplit: `volatile int a[2] = {};` is stuck (its zero step is not split)",
         file=C_STEP,
         hunks=[("      hasVolatile sty = true →\n      Step (.stmt .null (.initRest b ty steps k) a stk m) none\n",
                 "      hasVolatile sty = false →\n      Step (.stmt .null (.initRest b ty steps k) a stk m) none\n")],
         test=(VOL_TESTS, "vol_zero_all_split")),
    dict(id="m4v-record-all",
         what="recordEv: an event is recorded for every pending external call, not only the nearest",
         file=C_STEP,
         hunks=[("  | .pending f args hist rt e c k a :: stk, ev => .pending f args (hist ++ [ev]) rt e c k a :: stk\n",
                 "  | .pending f args hist rt e c k a :: stk, ev => .pending f args (hist ++ [ev]) rt e c k a :: recordEv stk ev\n")],
         test=(VOL_TESTS, "vol_step_event_nearest")),
    dict(id="m4v-param-unrevealed",
         what="Step.initVol: a volatile write needs its block revealed already, so a fresh parameter is never written",
         file=C_STEP,
         hunks=[("      ty.quals.volatile = true → m.Initialise c al (.blk b off) v b off m₁ → m₁.Reveal b m₂ base →\n",
                 "      ty.quals.volatile = true → m.Initialise c al (.blk b off) v b off m₁ → m₁.Reveal b m₂ base → m₂ = m₁ →\n")],
         test=(VOL_TESTS, "vol_param_entry_trace")),
]


# Issue #78: checkGotos skips a body with no label and no goto.
MUTATIONS += [
    dict(id="i78-goto-skip-off",
         what="checkGotos: the jump sites built for every body, with no label or goto too",
         file=SLICE,
         hunks=[("  if !hasJumps body then ok else\n", "  if false then ok else\n")],
         test=(INTAKE_TESTS, "checkGotos_skip")),
    dict(id="i78-hasjumps-switch",
         what="hasJumps: a label or goto inside a switch not found (the switch skipped)",
         file=SLICE,
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b _ | .switch _ b => hasJumps b\n",
                 "  | .while _ b | .doWhile b _ | .for _ _ b _ => hasJumps b\n  | .switch _ _ => false\n")],
         test=(INTAKE_TESTS, "hasJumps_found")),
    dict(id="i78-hasjumps-case",
         what="hasJumps: a label under a case or default label not found",
         file=SLICE,
         hunks=[("  | .case _ _ s | .default s => hasJumps s\n", "  | .case _ _ _ | .default _ => false\n")],
         test=(INTAKE_TESTS, "hasJumps_found")),
]


# Milestone 4, builtins (B-1, ids m4-bi-*): GCC's byte swaps and bit counts
# (C.bitBuiltin, Red.builtin), __builtin_unreachable (no rule, in the
# slice: undefined), the intake (Slice, Typed, Scoped) and the
# lowering's trees (Compile/BitOps).
MUTATIONS += [
    dict(id="m4-bi-clz-zero",
         what="bitBuiltin: clz of zero is defined (the operand's width), not undefined",
         file=C_VAL,
         hunks=[("  | .clz w => if (w = 32 ∨ w = 64) ∧ BitVec.ofInt w a ≠ 0 then some",
                 "  | .clz w => if (w = 32 ∨ w = 64) then some")],
         test=(C_TESTS, "clz_ctz_zero_ub")),
    dict(id="m4-bi-ctz-as-clz",
         what="bitBuiltin: ctz counts the leading zeros",
         file=C_VAL,
         hunks=[("then some (BitVec.ofInt w a).ctz.toNat", "then some (BitVec.ofInt w a).clz.toNat")],
         test=(C_TESTS, "bit_counts")),
    dict(id="m4-bi-byteswap-order",
         what="byteSwap: the bytes keep their order",
         file=C_VAL,
         hunks=[("  | n + 1, x => x % 256 * 256 ^ n + byteSwap n (x / 256)",
                 "  | n + 1, x => x % 256 + 256 * byteSwap n (x / 256)")],
         test=(C_TESTS, "byte_swaps")),
    dict(id="m4-bi-bswap-width",
         what="bitBuiltin: a byte swap of width 8 is defined",
         file=C_VAL,
         hunks=[("  | .bswap w => if w = 16 ∨ w = 32 ∨ w = 64 then",
                 "  | .bswap w => if w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 then")],
         test=(C_TESTS, "bit_widths")),
    dict(id="m4-bi-red-builtin-operand",
         what="Red.builtin: the builtin's value is its operand",
         file=C_EXPR,
         hunks=[("      Red X (.op (.builtin b args nm fe) ty [.val (.int a) fp]) m (.val (.int r) fp.settleCall) m",
                 "      Red X (.op (.builtin b args nm fe) ty [.val (.int a) fp]) m (.val (.int a) fp.settleCall) m")],
         test=(C_TESTS, "popcount_step")),
    dict(id="m4-bi-builtin-settle",
         what="Red.builtin: the operand's accesses stay unsettled when the builtin returns (x = __builtin_popcount(x++) undefined)",
         file=C_EXPR,
         hunks=[("      Red X (.op (.builtin b args nm fe) ty [.val (.int a) fp]) m (.val (.int r) fp.settleCall) m",
                 "      Red X (.op (.builtin b args nm fe) ty [.val (.int a) fp]) m (.val (.int r) fp) m")],
         test=(C_TESTS_R1, "builtin_return_settles")),
    dict(id="m4-bi-kids-unsupported",
         what="builtinKids: every builtin evaluates its operands, also those without a semantics (stuck becomes UB)",
         file=C_EXPR,
         hunks=[("  | b, args => if bitWidthOk b then some args.toList else none",
                 "  | b, args => some args.toList")],
         test=(C_TESTS, "unsupported_builtin_stuck")),
    dict(id="m4-bi-width-128",
         what="bitWidthOk: a 128-bit byte swap is in the width set (stuck becomes UB, as bitBuiltin has no value)",
         file=C_VAL,
         hunks=[("  | .bswap w => w == 16 || w == 32 || w == 64\n",
                 "  | .bswap w => w == 16 || w == 32 || w == 64 || w == 128\n")],
         test=(C_TESTS, "bswap128_stuck")),
    dict(id="m4-bi-width-clz16",
         what="bitWidthOk: a 16-bit bit count is in the width set",
         file=C_VAL,
         hunks=[("  | .clz w | .ctz w | .popcount w => w == 32 || w == 64\n",
                 "  | .clz w | .ctz w | .popcount w => w == 16 || w == 32 || w == 64\n")],
         test=(C_TESTS, "clz16_stuck")),
    dict(id="m4-bi-nis-width",
         what="NodeInSlice: a byte swap or bit count of any width is in the slice",
         file=C_EXPR,
         hunks=[("  | .builtin b .., _ => bitWidthOk b = true", "  | .builtin .., _ => True")],
         test=(C_TESTS, "bswap128_stuck")),
    dict(id="m4-bi-ctz-zero",
         what="bitBuiltin: ctz of zero is defined, not undefined",
         file=C_VAL,
         hunks=[("  | .ctz w => if (w = 32 ∨ w = 64) ∧ BitVec.ofInt w a ≠ 0 then some",
                 "  | .ctz w => if (w = 32 ∨ w = 64) then some")],
         test=(C_TESTS, "ctz32_high_ub")),
    dict(id="m4-bi-unreachable-outside",
         what="NodeInSlice: __builtin_unreachable is outside the slice (so reaching it is not undefined)",
         file=C_EXPR,
         hunks=[("  | .builtin .unreachable .., _ => True\n", "")],
         test=(C_TESTS, "unreachable_inSlice")),
    dict(id="m4-mc-slice-len",
         what="Slice.memcpyLen?: a __builtin_memcpy of 4097 bytes is admitted",
         file=SLICE,
         hunks=[("  if QualType.slice? ty == some (.int .ulong) && decide (0 ≤ v) && decide (v ≤ 4096) then some v else none\n",
                 "  if QualType.slice? ty == some (.int .ulong) && decide (0 ≤ v) && decide (v ≤ 4097) then some v else none\n")],
         test=(INTAKE_TESTS, "memcpy_sizes")),
    dict(id="m4-mc-slice-used",
         what="Slice.checkExpr: a __builtin_memcpy whose value is used is admitted",
         file=SLICE,
         hunks=[("        if discarded then checkNode loc ty node else\n",
                 "        if true then checkNode loc ty node else\n")],
         test=(INTAKE_TESTS, "memcpy_value_discarded")),
    dict(id="m4-bi-slice1-args",
         what="Slice.checkNode: a builtin's operands are not checked",
         file=SLICE,
         hunks=[("  | .builtin b args _ _ => checkBuiltinTy loc b args ty ++ checkArgs args\n",
                 "  | .builtin b args _ _ => checkBuiltinTy loc b args ty\n")],
         test=(INTAKE_TESTS, "bit_builtin_operand_checked")),
    # Issue #28: the Slice restrictions that `Typed` needs and `WellTyped`
    # does not ask.
    dict(id="wt-slice1-discarded-stmt",
         what="Slice.checkStmt: an expression statement may be an unconverted lvalue",
         file=SLICE,
         hunks=[("  | .expr e => checkDiscarded e ++ checkExpr e (discarded := true)\n",
                 "  | .expr e => checkExpr e (discarded := true)\n")],
         test=(INTAKE_TESTS, "discarded_lvalue_rejected")),
    dict(id="wt-slice1-discarded-for",
         what="Slice.checkStmt: a for statement's step may be an unconverted lvalue",
         file=SLICE,
         hunks=[("      | some e => checkDiscarded e ++ checkExpr e (discarded := true)\n      | none => ok) ++ checkStmt loc b",
                 "      | some e => checkExpr e (discarded := true)\n      | none => ok) ++ checkStmt loc b")],
         test=(INTAKE_TESTS, "discarded_lvalue_rejected")),
    dict(id="wt-slice1-discarded-comma",
         what="Slice.checkNode: a comma's left operand may be an unconverted lvalue",
         file=SLICE,
         hunks=[("  | .comma a b => checkDiscarded a ++ checkExpr a (discarded := true) ++ checkExpr b\n",
                 "  | .comma a b => checkExpr a (discarded := true) ++ checkExpr b\n")],
         test=(INTAKE_TESTS, "discarded_lvalue_rejected")),
    dict(id="wt-slice1-compound-conv",
         what="Slice.compoundConvOk: a compound assignment may convert by any tag",
         file=SLICE,
         hunks=[("def compoundConvOk (toCompute fromCompute : ConvKind) : Bool :=\n",
                 "def compoundConvOk (toCompute fromCompute : ConvKind) : Bool := true ||\n")],
         test=(INTAKE_TESTS, "compound_bswap_return_restricted")),
    dict(id="wt-slice1-bswap-ty",
         what="Slice.checkBuiltinTy: a byte swap's result type need not be its operand's",
         file=SLICE,
         hunks=[("    if QualType.slice? e.ty == QualType.slice? ty then ok else\n",
                 "    if true then ok else\n")],
         test=(INTAKE_TESTS, "compound_bswap_return_restricted")),
    dict(id="wt-slice1-return-void",
         what="Slice.checkStmt: return may have a void expression",
         file=SLICE,
         hunks=[("      | .void => reject \"slice.return-void\" e.loc \"a return statement with a void expression is outside the slice\"\n",
                 "      | .void => ok\n")],
         test=(INTAKE_TESTS, "compound_bswap_return_restricted")),
    dict(id="wt-slice1-memcpy-size-ty",
         what="Slice.memcpyLen?: a converted size constant may be of any type",
         file=SLICE,
         hunks=[("    if (k == .assign || k == .cast) && isIntTy ty₀ then memcpySize? ty v else none\n",
                 "    if (k == .assign || k == .cast) then memcpySize? ty v else none\n")],
         test=(INTAKE_TESTS, "memcpy_size_const_type")),
    dict(id="wt-slice1-memcpy-ty",
         what="Slice.checkNode: a __builtin_memcpy may have a qualified type",
         file=SLICE,
         hunks=[("    (if isPlainVoidPtrTy ty then ok else\n      reject \"slice.expr\" loc \"a __builtin_memcpy whose type is not 'void *'\") ++\n",
                 "")],
         test=(INTAKE_TESTS, "memcpy_type_unqualified")),
    dict(id="wt-slice1-memcpy-ty-pointee",
         what="Slice.isPlainVoidPtrTy: a __builtin_memcpy may have type 'const void *'",
         file=SLICE,
         hunks=[("  | .mk (.pointer (.mk .void pq _)) q _ => plainQuals q && plainQuals pq\n",
                 "  | .mk (.pointer (.mk .void _ _)) q _ => plainQuals q\n")],
         test=(INTAKE_TESTS, "memcpy_type_unqualified")),
    dict(id="wt-slice1-memcpy-ty-align",
         what="Slice.isPlainVoidPtrTy: a __builtin_memcpy may have an aligned 'void *' type",
         file=SLICE,
         hunks=[("  | .mk (.pointer (.mk .void pq _)) q _ => plainQuals q && plainQuals pq\n",
                 "  | .mk (.pointer (.mk .void pq _)) q _ => q.isNone && plainQuals pq\n")],
         test=(INTAKE_TESTS, "memcpy_type_unqualified")),
    dict(id="m4-bi-typed1-width",
         what="Typed.bitOperandOk: the operand may be of any width",
         file=TYPED,
         hunks=[("  | some (.int k) => Slice.intKindOk k && k != .bool && !Target.x86_64_linux.isSigned k &&\n      Target.x86_64_linux.intWidth k == w",
                 "  | some (.int k) => Slice.intKindOk k && k != .bool && !Target.x86_64_linux.isSigned k")],
         test=(LOWER_TESTS, "typed_bit_builtins")),
    dict(id="m4-bi-typed1-signed",
         what="Typed.bitOperandOk: the operand may be signed",
         file=TYPED,
         hunks=[("  | some (.int k) => Slice.intKindOk k && k != .bool && !Target.x86_64_linux.isSigned k &&\n",
                 "  | some (.int k) => Slice.intKindOk k && k != .bool &&\n")],
         test=(LOWER_TESTS, "typed_bit_builtins")),
    dict(id="m4-bi-typed1-count-res",
         what="Typed.bitBuiltinOk: a count may be of any result type",
         file=TYPED,
         hunks=[("(w == 32 || w == 64) && bitOperandOk w arg && res == some (.int .int)",
                 "(w == 32 || w == 64) && bitOperandOk w arg")],
         test=(LOWER_TESTS, "typed_bit_builtins")),
    dict(id="m4-bi-typed1-bswap-res",
         what="Typed.bitBuiltinOk: a byte swap may be of any result type",
         file=TYPED,
         hunks=[("bitOperandOk w arg && res == arg", "bitOperandOk w arg")],
         test=(LOWER_TESTS, "typed_bit_builtins")),
    dict(id="m4-bi-scoped1-builtin",
         what="Scoped (scN): a builtin's operands are not scoped",
         file="VerifiedCCSpec/Frontend/Scoped.lean",
         hunks=[("  | .builtin _ args _ _ => scArgs B args\n", "")],
         test=(SCOPE_TESTS, "scN_builtin")),
]

# --- Issue #70: `imageProblems` checks our branches in one pass
# (`callTargetProblemsFast`, proved equal to `callTargetProblems`), not
# with the quadratic specification (docs/design/MUTATIONS.md, *Issue 70*).
MUTATIONS += [
    dict(id="i70-image-slow-calltarget",
         what="imageProblemsFast (the driver's): our branches checked by the quadratic callTargetProblems, not callTargetProblemsFast",
         file=IMGCHECK,
         hunks=[("    callTargetProblemsFast L ++ zeroPieceProblems L ++ dynamicProblemsWith",
                 "    callTargetProblems L ++ zeroPieceProblems L ++ dynamicProblemsWith")],
         test=(IMGTESTS, "call_target_fast")),
]

# --- Issue #95 (Codex on PR #93): the per-address index has one entry per
# run, and no index is built without a direct branch of ours
# (docs/design/MUTATIONS.md, *Issue 95*).
MUTATIONS += [
    dict(id="i95-index-eager",
         what="callTargetProblemsFast: the index is built even when our pieces have no direct branch",
         file=IMGCHECK,
         hunks=[("  if hasBranches L then\n    let ws := addressed L", "  if true then\n    let ws := addressed L")],
         test=(IMGTESTS, "call_target_index")),
    dict(id="i95-has-branches-any",
         what="hasBranches: a label of ours counts as a direct branch",
         file=IMGCHECK,
         hunks=[("    | .instr i => !(branchDestsWith (fun _ => none) 0 0 i).isEmpty\n    | _ => false",
                 "    | .instr i => !(branchDestsWith (fun _ => none) 0 0 i).isEmpty\n    | _ => true")],
         test=(IMGTESTS, "call_target_index")),
]

# --- Issue #94: the image check, the relocation check and the read-back
# in one pass (`Target/ImageFast.lean`; docs/design/MUTATIONS.md,
# *Issue 94*).
MUTATIONS += [
    dict(id="i94-check-slow",
         what="checkFile: the image check by the quadratic LinkCheck.check, not checkFast",
         file=IMGCHECK,
         hunks=[("ps ++ (checkFast m L R).map .image ++", "ps ++ (check L R).map .image ++")],
         test=(IMGTESTS, "check_fast")),
    dict(id="i94-reloc-slow",
         what="checkFile: the relocations checked by relocProblems, a piece's size summed for each relocation",
         file=IMGCHECK,
         hunks=[("++ relocProblemsFast f L ++", "++ relocProblems f L ++")],
         test=(IMGTESTS, "check_fast")),
    dict(id="i94-readback-slow",
         what="checkFile: the read-back by the quadratic readBackProblems, not readBackProblemsFast",
         file=IMGCHECK,
         hunks=[("++ readBackProblemsFast m L R listing ++", "++ readBackProblems L R listing ++")],
         test=(IMGTESTS, "check_fast")),
]

# Milestone 4, __builtin_trap (B-2, ids m4-trap-*): the trap state at every
# level (C, Lc, Cfg, flat, Mx, the open target), its lowering, its
# selection and emission (ud2), and the intake (Slice, Typed).
MUTATIONS += [
    dict(id="m4-trap-c-step",
         what="C Step.trap: __builtin_trap() halts the program rather than trapping",
         file=C_STEP,
         hunks=[("      Step (.expr e c k a stk m) none .trapped\n", "      Step (.expr e c k a stk m) none .halted\n")],
         test=(C_TESTS_R1, "trap_steps")),
    dict(id="m4-trap-c-kids",
         what="builtinKids: __builtin_trap() does not unfold (stuck instead of trapping)",
         file=C_EXPR,
         hunks=[("  | .unreachable, args | .trap, args | .overflow _, args => some args.toList\n",
                 "  | .unreachable, args | .overflow _, args => some args.toList\n")],
         test=(C_TESTS_R1, "trap_unfolds")),
    dict(id="m4-trap-c-lts",
         what="openLTS: the trapped state is not a trap",
         file=C_STEP,
         hunks=[("  trap := fun c => match c.1 with | .trapped => True | _ => False\n", "")],
         test=(C_TESTS_R1, "trapped_traps")),
    dict(id="m4-trap-c-closed",
         what="closedLTS: the trapped state is not a trap",
         file=C_CLOSED,
         hunks=[("  trap := fun | .run .trapped _ => True | _ => False\n", "")],
         test=(C_TESTS_R1, "trapped_traps")),
    dict(id="m4-trap-open-step",
         what="Open.Step.trap: the invalid-opcode exception is the permitted fault",
         file=OPEN,
         hunks=[("      Step I (.run s ctl h) none .trap\n", "      Step I (.run s ctl h) none .fault\n")],
         test=(OPEN_TESTS, "ud2_traps")),
    dict(id="m4-trap-open-hw",
         what="Open.Step.hwFault: the invalid-opcode exception is also a recorded hardware fault",
         file=OPEN,
         hunks=[(" → f ≠ .invalidOpcode →\n", " →\n")],
         test=(OPEN_TESTS, "ud2_not_failHw")),
    dict(id="m4-trap-open-lts",
         what="Open.lts: the trap state is not a trap",
         file=OPEN,
         hunks=[("  trap := fun | .trap => True | _ => False\n", "")],
         test=(OPEN_TESTS, "ud2_traps")),
    dict(id="m4-trap-typed1",
         what="Typed: __builtin_trap() is not typed",
         file=TYPED,
         hunks=[("(b == .unreachable || b == .trap) && isVoidTy ty", "b == .unreachable && isVoidTy ty")],
         test=(LOWER_TESTS, "typed_bit_builtins")),
    dict(id="m4-trap-slice1",
         what="Slice: __builtin_trap is refused",
         file=SLICE,
         hunks=[("  | .builtin .fabs .. | .builtin .sqrt .. => some (\"slice.expr\", \"the floating builtins are outside the slice\")\n",
                 "  | .builtin .fabs .. | .builtin .sqrt .. => some (\"slice.expr\", \"the floating builtins are outside the slice\")\n"
                 "  | .builtin .trap .. => some (\"slice.expr\", \"__builtin_trap is outside the slice\")\n")],
         test=(INTAKE_TESTS, "trap_accepted")),
    # Milestone 4, the overflow-checking builtins (docs/design/MUTATIONS.md).
    dict(id="m4-ovf-sub-op",
         what="ovfOp: sub adds",
         file=C_VAL,
         hunks=[("  | .sub, x, y => x - y\n", "  | .sub, x, y => x + y\n")],
         test=(C_TESTS_OVF, "ovf_values")),
    dict(id="m4-ovf-flag",
         what="Red.overflow: the value is whether the result fit",
         file=C_EXPR,
         hunks=[("(.val (.int (if InRange X.L.target k (ovfOp o x y) then 0 else 1))",
                 "(.val (.int (if InRange X.L.target k (ovfOp o x y) then 1 else 0))")],
         test=(C_TESTS_OVF, "ovf_add_step")),
    dict(id="m4-ovf-range-kind",
         what="Red.overflow: the result is checked against long, not the type of *p",
         file=C_EXPR,
         hunks=[("(.val (.int (if InRange X.L.target k (ovfOp o x y) then 0 else 1))",
                 "(.val (.int (if InRange X.L.target .long (ovfOp o x y) then 0 else 1))")],
         test=(C_TESTS_OVF, "ovf_add_step")),
    dict(id="m4-ovf-settle",
         what="Red.overflow: the operands' accesses stay unsettled",
         file=C_EXPR,
         hunks=[("then 0 else 1)) (f₁ ++ f₂ ++ f₃).settleCall) m'", "then 0 else 1)) (f₁ ++ f₂ ++ f₃)) m'")],
         test=(C_TESTS_OVF, "ovf_add_step")),
    dict(id="m4-ovf-store-in-footprint",
         what="Red.overflow: the store is in the value's footprint, unsettled",
         file=C_EXPR,
         hunks=[("then 0 else 1)) (f₁ ++ f₂ ++ f₃).settleCall) m'",
                 "then 0 else 1)) ((f₁ ++ f₂ ++ f₃).settleCall ++ [⟨true, b, off, c.size, false, false, .plain⟩])) m'")],
         test=(C_TESTS_OVF, "ovf_assign_same_ok")),
    dict(id="m4-ovf-initialise",
         what="Red.overflow: the store may write a read-only object",
         file=C_EXPR,
         hunks=[("      m.Store c al p (.int (convInt X.L.target k (ovfOp o x y))) b off m' →",
                 "      m.Initialise c al p (.int (convInt X.L.target k (ovfOp o x y))) b off m' →")],
         test=(C_TESTS_OVF, "ovf_readonly_ub")),
    dict(id="m4-ovf-noconflict",
         what="Red.overflow: the operands may conflict",
         file=C_EXPR,
         hunks=[("      pq.quals.volatile = false → accessOf X.L.target pq = some (c, al) → NoConflict [f₁, f₂, f₃] →",
                 "      pq.quals.volatile = false → accessOf X.L.target pq = some (c, al) → True →")],
         test=(C_TESTS_OVF, "ovf_operands_conflict_ub")),
    dict(id="m4-ovf-noconflict-dest",
         what="Red.overflow: the destination may conflict with the operands",
         file=C_EXPR,
         hunks=[("accessOf X.L.target pq = some (c, al) → NoConflict [f₁, f₂, f₃] →",
                 "accessOf X.L.target pq = some (c, al) → NoConflict [f₁, f₂] →")],
         test=(C_TESTS_OVF, "ovf_dest_conflict_ub")),
    dict(id="m4-ovf-nis-volatile",
         what="NodeInSlice: an overflow builtin storing to a volatile object is in the slice",
         file=C_EXPR,
         hunks=[("      ∃ k pq, ovfTarget args.toList = some (k, pq) ∧ pq.quals.volatile = false ∧ (accessOf T pq).isSome",
                 "      ∃ k pq, ovfTarget args.toList = some (k, pq) ∧ (accessOf T pq).isSome")],
         test=(C_TESTS_OVF, "ovf_volatile_stuck")),
    dict(id="m4-ovf-kids",
         what="builtinKids: the overflow builtins do not unfold",
         file=C_EXPR,
         hunks=[("  | .unreachable, args | .trap, args | .overflow _, args => some args.toList",
                 "  | .unreachable, args | .trap, args => some args.toList")],
         test=(C_TESTS_OVF, "ovf_unfolds")),
]

# Milestone 4, the overflow-checking builtins, lowered (B-3): the intake
# (Slice, Typed).
MUTATIONS += [
    dict(id="m4-ovf-slice-mul-refused",
         what="Slice: __builtin_mul_overflow is refused",
         file=SLICE,
         hunks=[("  | .builtin .fabs .. | .builtin .sqrt .. => some (\"slice.expr\", \"the floating builtins are outside the slice\")\n",
                 "  | .builtin .fabs .. | .builtin .sqrt .. => some (\"slice.expr\", \"the floating builtins are outside the slice\")\n"
                 "  | .builtin (.overflow .mul) .. => some (\"slice.expr\", \"__builtin_mul_overflow is outside the slice\")\n")],
         test=(INTAKE_TESTS, "overflow_builtins")),
    dict(id="m4-ovf-typed-mul-untyped",
         what="Typed: an overflow-checking multiplication is not typed",
         file=TYPED,
         hunks=[("  | .builtin (.overflow _) ⟨[a, b, p]⟩ _ _ => expr X a",
                 "  | .builtin (.overflow o) ⟨[a, b, p]⟩ _ _ => o != .mul && expr X a")],
         test=(LOWER_TESTS, "typed_overflow_builtins")),
    dict(id="m4-ovf-typed-target",
         what="Typed: the object of an overflow-checking builtin need not be of a slice type",
         file=TYPED,
         hunks=[("isPtr p && ovfTargetOk [a, b, p] && qIsBool ty", "isPtr p && qIsBool ty")],
         test=("VerifiedCC/Proof/Lower/Rvalue.lean", "node_overflow")),
]

# --- Issue #109: the layout without stack growth, one labels' map for the
# image check and the read-back, the symbols in hash maps
# (docs/design/MUTATIONS.md, *Issue 109*).
MUTATIONS += [
    dict(id="i109-calltarget-relayout",
         what="callTargetProblemsFast: the program laid out by Linked.exe's withAddresses",
         file=IMGCHECK,
         hunks=[("    let ws := addressed L\n", "    let ws := L.exe.withAddresses\n")],
         test=(IMGTESTS, "layout_tail")),
    dict(id="i109-readback-own-map",
         what="checkFile: the read-back builds its own labels' map, a second layout",
         file=IMGCHECK,
         hunks=[("++ readBackProblemsFast m L R listing ++", "++ readBackProblemsFast (labelMap L) L R listing ++")],
         test=(IMGTESTS, "check_fast")),
]

# --- Issue #79: a designator in the initialiser of an automatic object
# with a volatile part is refused (Driver/VolInit.lean;
# docs/design/MUTATIONS.md, *Issue 79*).
MUTATIONS += [
    dict(id="i79-store-silent",
         what="Red.assign: a volatile left operand is assigned silently, with no event",
         file=C_EXPR,
         hunks=[("  | assign {l r ty p v f₁ f₂ m c al b off m'} : l.ty.quals.volatile = false →\n",
                 "  | assign {l r ty p v f₁ f₂ m c al b off m'} : True →\n")],
         test=("VerifiedCC/C/SemTestsVolatile.lean", "vol_store_not_silent")),
]

# --- Issue #123 (items 1 and 2): explicit and implicit volatile writes
# mixed (docs/design/MUTATIONS.md, *Issue 123*).
MUTATIONS += [
    dict(id="i123-mixed-store-order",
         what="Step.initStore: a[2]'s store may be taken before a[1]'s volatile zeroing",
         file=C_STEP,
         hunks=[("      (hasVolatile sty = true → ∀ st ∈ steps.take i, volStep L.target (L.comps a.unit) ty st = false) →\n",
                 "")],
         test=(VOL_TESTS, "vol_mixed_zero_first")),
    dict(id="i123-mixed-zero-order",
         what="Step.initZeroVol: a[1] may be zeroed before a[0]'s store",
         file=C_STEP,
         hunks=[("      (∀ st ∈ steps.take i, volStep L.target (L.comps a.unit) ty st = false) →\n", "")],
         test=(VOL_TESTS, "vol_mixed_first")),
]

# --- Milestone 4, volatile, part (b): the target's volatile accesses
# (docs/design/MUTATIONS.md, *Milestone 4, volatile, part (b)*).
OPEN_VOL_TESTS = "VerifiedCC/Target/OpenVolTests.lean"
MUTATIONS += [
    dict(id="m4vb-ordinary-touch",
         what="Open.Ordinary: an ordinary instruction may touch a volatile range (the overlap side condition dropped)",
         file=OPEN,
         hunks=[("def Ordinary (I : Image) (s : MachineState) : Prop := I.vol s.pc = none ∧ NoVolTouch I s\n",
                 "def Ordinary (I : Image) (s : MachineState) : Prop := I.vol s.pc = none ∧ True\n")],
         test=(OPEN_VOL_TESTS, "unlisted_touch_no_step")),
    dict(id="m4vb-ordinary-table",
         what="Open.Ordinary: an instruction of the table may step silently",
         file=OPEN,
         hunks=[("def Ordinary (I : Image) (s : MachineState) : Prop := I.vol s.pc = none ∧ NoVolTouch I s\n",
                 "def Ordinary (I : Image) (s : MachineState) : Prop := True ∧ NoVolTouch I s\n")],
         test=(OPEN_VOL_TESTS, "table_no_silent_step")),
    dict(id="m4vb-fault-touch",
         what="Open.Step fault rules: a faulting instruction may touch a volatile range (FaultOk dropped)",
         file=OPEN,
         hunks=[("  | guard {s ctl h f} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →\n",
                 "  | guard {s ctl h f} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → True →\n"),
                ("  | trap {s ctl h} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →\n",
                 "  | trap {s ctl h} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → True →\n"),
                ("  | hwFault {s ctl h f} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →\n",
                 "  | hwFault {s ctl h f} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → True →\n"),
                ("  | unimpl {s ctl h msg} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → FaultOk I s →\n",
                 "  | unimpl {s ctl h msg} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → True →\n")],
         test=(OPEN_VOL_TESTS, "tagged_fault_after_access_no_step")),
    dict(id="m4vb-faultok-tagged",
         what="Open.FaultOk: an instruction of the table may fault after an access to no range",
         file=OPEN,
         hunks=[("  NoVolTouch I s ∧ (I.vol s.pc = none ∨\n", "  NoVolTouch I s ∧ (True ∨\n")],
         test=(OPEN_VOL_TESTS, "tagged_fault_after_any_access_no_step")),
    dict(id="m4vb-touches-edge",
         what="Open.Touches: an access touches a range it only abuts",
         file=OPEN,
         hunks=[("    r.1 < a.span.upper.val ∧ a.span.lower.val < r.2\n",
                 "    r.1 ≤ a.span.upper.val ∧ a.span.lower.val ≤ r.2\n")],
         test=(OPEN_VOL_TESTS, "touches_bytes")),
    dict(id="m4vb-touches-empty",
         what="Open.Touches: an empty range touches an access around it",
         file=OPEN,
         hunks=[("  ∃ r ∈ I.volRanges, r.1 < r.2 ∧ a.span.lower.val", "  ∃ r ∈ I.volRanges, True ∧ a.span.lower.val")],
         test=(OPEN_VOL_TESTS, "touches_bytes")),
    dict(id="m4vb-loadle-order",
         what="Open.loadLE: the bytes are read big-endian",
         file=OPEN,
         hunks=[("    pure (b.toNat + 256 * r)\n", "    pure (b.toNat * 256 ^ n + r)\n")],
         test=(OPEN_VOL_TESTS, "loadLE_bytes")),
    dict(id="m4vb-vol-entry",
         what="Open.Step.vol: an instruction outside the table may make a volatile access",
         file=OPEN,
         hunks=[("  | vol {s ctl h s' k a n} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → I.vol s.pc = some k →\n",
                 "  | vol {s ctl h s' k a n} : ¬ Intercepted I ctl s.pc → Fetch I.base s.pc → True →\n")],
         test=(OPEN_VOL_TESTS, "vol_needs_entry")),
    dict(id="m4vb-vol-match",
         what="Open.Step.vol: the access need not be the entry's (VolMatch dropped)",
         file=OPEN,
         hunks=[("      VolMatch k a →\n", "      True →\n")],
         test=(OPEN_VOL_TESTS, "vol_kind_mismatch_no_step")),
    dict(id="m4vb-volmatch-kind",
         what="Open.VolMatch: a read matches a write's entry",
         file=OPEN,
         hunks=[("  | .read span => k.write = false ∧ span.upper.val = span.lower.val + k.bytes\n",
                 "  | .read span => True ∧ span.upper.val = span.lower.val + k.bytes\n")],
         test=(OPEN_VOL_TESTS, "vol_kind_mismatch_no_step")),
    dict(id="m4vb-volmatch-width",
         what="Open.VolMatch: a write of any width matches",
         file=OPEN,
         hunks=[("  | .write span => k.write = true ∧ span.upper.val = span.lower.val + k.bytes\n",
                 "  | .write span => k.write = true ∧ True\n")],
         test=(OPEN_VOL_TESTS, "vol_width_mismatch_no_step")),
    dict(id="m4vb-vol-single",
         what="Open.Step.vol: an instruction of the table may make further accesses (a read-modify-write)",
         file=OPEN,
         hunks=[("  | vol {s ctl h s' k a n} :", "  | vol {s ctl h s' k a as n} :"),
                ("(Executable.step I.base.exe s .done) (.next s') [a] →\n",
                 "(Executable.step I.base.exe s .done) (.next s') (a :: as) →\n")],
         test=(OPEN_VOL_TESTS, "vol_two_accesses_no_step")),
    dict(id="m4vb-vol-value",
         what="Open.Step.vol: a write's event carries the bytes before the step",
         file=OPEN,
         hunks=[("loadLE (if k.write then s'.data.dmem else s.data.dmem)", "loadLE s.data.dmem")],
         test=(OPEN_VOL_TESTS, "vol_write_event")),
    dict(id="m4vb-image-vol",
         what="Open.image: the open process's table is empty",
         file=OPEN,
         hunks=[("  vol pc := (L.vols.find? fun e => (L.toImage st).addr e.1 == some pc).map (·.2)\n",
                 "  vol _ := none\n")],
         test=(OPEN_VOL_TESTS, "image_vol")),
    dict(id="m4vb-range-size",
         what="Open.volRangesOf: an object of no size in the interface has an empty range, not its symbol's",
         file=OPEN,
         hunks=[("| .elems _ => symSize L l)", "| .elems _ => 0)")],
         test=(OPEN_VOL_TESTS, "image_volRanges")),
    dict(id="m4vb-volsfit",
         what="Open.volsFit: a volatile object of no C size may have a symbol of size zero",
         file=OPEN,
         hunks=[("decide (0 < k) && decide (0 < symSize L l) && decide (symSize L l % k = 0) &&",
                 "decide (0 < k) && decide (symSize L l % k = 0) &&")],
         test=(OPEN_VOL_TESTS, "vols_fit")),
    dict(id="m4vb-volsof-complete",
         what="Open.volsOf: an array of unknown length is not completed by another declaration",
         file=OPEN,
         hunks=[("(if g.linkage == .external then completeSize S g.symbol else none) with", "none with")],
         test=(OPEN_VOL_TESTS, "iface_vols")),
    dict(id="m4vb-volsfit-elems",
         what="Open.volsFit: the symbol size of a volatile object of no C size need not be a whole number of elements",
         file=OPEN,
         hunks=[("decide (0 < k) && decide (0 < symSize L l) && decide (symSize L l % k = 0) &&",
                 "decide (0 < k) && decide (0 < symSize L l) &&")],
         test=(OPEN_VOL_TESTS, "vols_fit")),
    dict(id="m4vb-volsfit-func",
         what="Open.volsFit: a volatile object of no C size may have a function symbol",
         file=OPEN,
         hunks=[("        L.symbols.any (fun d => d.name == l && !d.func) &&\n        match addrNat L l with\n        | some a => L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) &&\n              decide (a + symSize L l ≤ p.hi)) &&",
                 "        match addrNat L l with\n        | some a => L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) &&\n              decide (a + symSize L l ≤ p.hi)) &&")],
         test=(OPEN_VOL_TESTS, "vols_fit")),
    dict(id="m4vb-volsfit-piece",
         what="Open.volsFit: the extent of a volatile object of no C size need not lie in a foreign data piece",
         file=OPEN,
         hunks=[("        | some a => L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a) &&\n              decide (a + symSize L l ≤ p.hi)) &&",
                 "        | some a =>")],
         test=(OPEN_VOL_TESTS, "vols_fit_placed")),
    dict(id="m4vb-volsfit-disjoint",
         what="Open.volsFit: the extent of a volatile object of no C size may overlap another object",
         file=OPEN,
         hunks=[("      | some a' => decide (a + n ≤ a') || decide (a' + n' ≤ a)\n      | none => true) &&",
                 "      | some _ => true\n      | none => true) &&")],
         test=(OPEN_VOL_TESTS, "vols_fit_placed")),
    dict(id="m4vb-volsfit-sizeless",
         what="Open.volsFit: the extent of a volatile object of no C size may overlap a declared object of no size",
         file=OPEN,
         hunks=[("    sizeless.all fun ((l', k', n') : Label × Nat × Nat) => l == l' ||", "    sizeless.all fun ((l', k', n') : Label × Nat × Nat) => l == l' || true ||")],
         test=(OPEN_VOL_TESTS, "vols_fit_placed")),
    dict(id="m4vb-volsfit-complete",
         what="Open.volsFit: a volatile object with a C size need not be clear of the declared objects of no size",
         file=OPEN,
         hunks=[("    | .size n => match addrNat L l with\n        | some a => apart l a n\n        | none => true\n",
                 "    | .size _ => true\n")],
         test=(OPEN_VOL_TESTS, "vols_fit_complete")),
    dict(id="m4vb-volsfit-sizeless-elems",
         what="Open.volsFit: a declared object of no size may have a symbol size that is not a whole number of its elements",
         file=OPEN,
         hunks=[("decide (0 < n') && decide (n' % k' = 0) && (decide", "decide (0 < n') && (decide")],
         test=(OPEN_VOL_TESTS, "vols_fit_complete")),
    dict(id="m4vb-volsfit-zero",
         what="Open.volsFit: a declared object of no size with a symbol of size zero counts as empty",
         file=OPEN,
         hunks=[("      | some a' => decide (0 < n') && decide (n' % k' = 0) && (decide (a + n ≤ a') || decide (a' + n' ≤ a))",
                 "      | some a' => decide (n' % k' = 0) && (decide (a + n ≤ a') || decide (a' + n' ≤ a))")],
         test=(OPEN_VOL_TESTS, "vols_fit_complete")),
    dict(id="m4vb-volsof-elemsize",
         what="Open.volsOf: an array of unknown length has element size 1",
         file=OPEN,
         hunks=[("            | .array e .incomplete => (C.scalarSize S.target e.ty).getD 1\n", "            | .array _ .incomplete => 1\n")],
         test=(OPEN_VOL_TESTS, "iface_vols")),
    dict(id="m4vb-volsof-volatile",
         what="Open.volsOf: every object is volatile",
         file=OPEN,
         hunks=[("    if C.hasVolatile g.type && (g.status != .declaration || (C.usedSyms P).contains g.symbol) then\n",
                 "    if (g.status != .declaration || (C.usedSyms P).contains g.symbol) then\n")],
         test=(OPEN_VOL_TESTS, "iface_vols")),
    dict(id="m4vb-volsof-unused",
         what="Open.volsOf: an unused volatile declaration has a range",
         file=OPEN,
         hunks=[("    if C.hasVolatile g.type && (g.status != .declaration || (C.usedSyms P).contains g.symbol) then\n",
                 "    if C.hasVolatile g.type then\n")],
         test=(OPEN_VOL_TESTS, "iface_vols")),
    dict(id="m4vb-link-foreign",
         what="Link.link: a foreign component's table entries are kept",
         file=LINK,
         hunks=[("      vols := (cs.filter (!·.foreign)).flatMap Component.ownVols }",
                 "      vols := cs.flatMap Component.ownVols }")],
         test=(OPEN_VOL_TESTS, "link_vols_ours")),
    dict(id="m4vb-ownvols-symbol",
         what="Component.ownVols: an entry at a symbol's label (erased when preempted) is kept",
         file=LINK,
         hunks=[("  c.vols.filter fun e => c.instrLabels.contains e.1 && !c.defs.any (·.name == e.1)\n",
                 "  c.vols.filter fun e => c.instrLabels.contains e.1\n")],
         test=(OPEN_VOL_TESTS, "own_vols")),
    dict(id="m4vb-ownvols-label",
         what="Component.ownVols: an entry at a label of no instruction of the component (data, the end of a piece) is kept",
         file=LINK,
         hunks=[("  c.vols.filter fun e => c.instrLabels.contains e.1 && !c.defs.any (·.name == e.1)\n",
                 "  c.vols.filter fun e => c.labels.contains e.1 && !c.defs.any (·.name == e.1)\n")],
         test=(OPEN_VOL_TESTS, "own_vols")),
    dict(id="m4vb-instrlabels-size",
         what="Component.instrLabels: a label of nonzero size before an instruction counts as the instruction's",
         file=LINK,
         hunks=[("    | .label l, .instr _ => if d.size = 0 then some l else none\n", "    | .label l, .instr _ => some l\n")],
         test=(OPEN_VOL_TESTS, "own_vols")),
    dict(id="m4vb-component-vols",
         what="Object.component: the object's table is dropped",
         file=OBJ,
         hunks=[("  vols := o.vols\n", "")],
         test=(OPEN_VOL_TESTS, "component_vols")),
    dict(id="m4vb-outa-read",
         what="OutA.readOk: a granted read is not recorded",
         file=LIFT,
         hunks=[("      OutA P (.require_read_access span ok) o (.read span :: accs)\n",
                 "      OutA P (.require_read_access span ok) o accs\n")],
         test=(OPEN_VOL_TESTS, "outA_records_read")),
    dict(id="m4vb-bounds-volatile",
         what="Bounds.checkGlobal: an object with a volatile part is not refused",
         file=BOUNDS,
         hunks=[("    (if VerifiedCC.C.hasVolatile g.type then\n", "    (if false then\n")],
         test=("tests/lean/IntakeTests.lean", "bounds_volatile_rejected")),
]


# --- `int main(int argc, char *argv[])` in the C semantics (semantics first) ---
C_ARGS = "VerifiedCCSpec/C/Args.lean"
C_TESTS_MA = "VerifiedCC/C/SemTestsMainArgv.lean"
MUTATIONS += [
    dict(id="ma-mainargs-argc",
         what="mainArgs: argc is one more than the number of arguments",
         file=C_CLOSED,
         hunks=[("[.int args.length, .ptr (.blk argv 0)]", "[.int (args.length + 1), .ptr (.blk argv 0)]")],
         test=(C_TESTS_MA, "boot_argv")),
    dict(id="ma-mainargs-argv",
         what="mainArgs: argv points to argv[1], not argv[0]",
         file=C_CLOSED,
         hunks=[("[.int args.length, .ptr (.blk argv 0)]", "[.int args.length, .ptr (.blk argv 8)]")],
         test=(C_TESTS_MA, "boot_argv")),
    dict(id="ma-maindef-argv",
         what="MainDef: int main(int argc, char *argv[]) is not booted",
         file=C_CLOSED,
         hunks=[("(body.params = #[] ∨ ArgvParams body.params) ∧", "body.params = #[] ∧")],
         test=(C_TESTS_MA, "argv_main_booted")),
    dict(id="ma-boot-params-ub",
         what="CStep.bootParamsUB: startup is undefined even when the parameters of main can be placed",
         file=C_CLOSED,
         hunks=[("      (¬ ∃ a m₂ bs, BindParams L (Act.start u d body) m₁ body.params.toList (mainArgs body args argv) a m₂ bs) →\n", "")],
         test=(C_TESTS_MA, "void_main_boot_defined")),
    dict(id="ma-boot-params-ub-fires",
         what="CStep.bootParamsUB: startup is never undefined, even when the parameters of main cannot be placed",
         file=C_CLOSED,
         hunks=[("      (¬ ∃ a m₂ bs, BindParams L (Act.start u d body) m₁ body.params.toList (mainArgs body args argv) a m₂ bs) →\n", "      False →\n")],
         test=(C_TESTS_MA, "params_unplaceable_ub")),
    dict(id="ma-boot-ub",
         what="CStep.bootUB: undefined static initialisers never make the startup undefined",
         file=C_CLOSED,
         hunks=[("ArgsMem m args m₁ argv → ¬ StartupOK L m₁ →\n", "ArgsMem m args m₁ argv → False →\n")],
         test=(C_TESTS_MA, "static_init_ub_at_boot")),
    dict(id="ma-init-ok",
         what="closedInit: the arguments need not be strings a host can supply",
         file=C_CLOSED,
         hunks=[("InitMem L m ∧ args.OK ∧", "InitMem L m ∧")],
         test=(C_TESTS_MA, "nul_arg_not_initial")),
    dict(id="ma-init-fit",
         what="closedInit: the arguments need not fit in memory",
         file=C_CLOSED,
         hunks=[("args.OK ∧ (∃ m₁ argv, ArgsMem m args m₁ argv) ∧ s", "args.OK ∧ s")],
         test=(C_TESTS_MA, "huge_arg_not_initial")),
    dict(id="ma-args-consistent",
         what="ArgsMem: the arguments' objects need no consistent placement",
         file=C_ARGS,
         hunks=[("      (∃ pl, Mem.Consistent (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).1 pl) →\n", "")],
         test=(C_TESTS_MA, "huge_arg_not_initial")),
    dict(id="ma-args-nul",
         what="ProgArgs.OK: a string may contain a null character",
         file=C_ARGS,
         hunks=[("args.length < 2 ^ 31 ∧ ∀ s ∈ args, ∀ c ∈ s, c ≠ 0", "args.length < 2 ^ 31")],
         test=(C_TESTS_MA, "args_nul_not_ok")),
    dict(id="ma-args-argc",
         what="ProgArgs.OK: argc need not be representable in int",
         file=C_ARGS,
         hunks=[("args.length < 2 ^ 31 ∧ ∀ s ∈ args", "True ∧ ∀ s ∈ args")],
         test=(C_TESTS_MA, "args_argc_range")),
    dict(id="ma-str-null",
         what="ArgStrs: a string's object has no terminating null character",
         file=C_ARGS,
         hunks=[("  | cons {m s ss a m' bs} : ArgStrs (m.allocArg (s.length + 1) 1 (argStrBytes s) a).1 ss m' bs →\n"
                 "      ArgStrs m (s :: ss) m' ((m.allocArg (s.length + 1) 1 (argStrBytes s) a).2 :: bs)",
                 "  | cons {m s ss a m' bs} : ArgStrs (m.allocArg s.length 1 (argStrBytes s) a).1 ss m' bs →\n"
                 "      ArgStrs m (s :: ss) m' ((m.allocArg s.length 1 (argStrBytes s) a).2 :: bs)")],
         test=(C_TESTS_MA, "args2_mem")),
    dict(id="ma-str-bytes",
         what="argStrBytes: the strings hold zeros, not their characters",
         file=C_ARGS,
         hunks=[(":= .int (s.getD i 0)", ":= .int 0")],
         test=(C_TESTS_MA, "argv_reads")),
    dict(id="ma-argv-null",
         what="argvBytes: argv[argc] is not a null pointer",
         file=C_ARGS,
         hunks=[(".getD (i / 8) (.addr 0)) (i % 8)", ".getD (i / 8) (.addr 1)) (i % 8)")],
         test=(C_TESTS_MA, "argv_null_end")),
    dict(id="ma-argv-size",
         what="ArgsMem: the array argv has no element argv[argc]",
         file=C_ARGS,
         hunks=[("      (∃ pl, Mem.Consistent (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).1 pl) →\n"
                 "      ArgsMem m args (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).1\n"
                 "        (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).2",
                 "      (∃ pl, Mem.Consistent (m₁.allocArg (8 * args.length) 8 (argvBytes bs) a).1 pl) →\n"
                 "      ArgsMem m args (m₁.allocArg (8 * args.length) 8 (argvBytes bs) a).1\n"
                 "        (m₁.allocArg (8 * args.length) 8 (argvBytes bs) a).2")],
         test=(C_TESTS_MA, "args2_mem")),
    dict(id="ma-alloc-writable",
         what="Mem.allocArg: the arguments' objects are read-only",
         file=C_ARGS,
         hunks=[("shared := true, kind := .object true, owner := .env", "shared := true, kind := .object false, owner := .env")],
         test=(C_TESTS_MA, "argv_str_writable")),
    dict(id="ma-alloc-shared",
         what="Mem.allocArg: the arguments' objects are not shared with the environment",
         file=C_ARGS,
         hunks=[("shared := true, kind := .object true", "shared := false, kind := .object true")],
         test=(C_TESTS_MA, "argStrs_shared")),
    dict(id="ma-alloc-owner",
         what="Mem.allocArg: the arguments' objects are the units'",
         file=C_ARGS,
         hunks=[("kind := .object true, owner := .env }", "kind := .object true, owner := .unit }")],
         test=(C_TESTS_MA, "argStrs_shared")),
    dict(id="ma-alloc-exposed",
         what="Mem.allocArg: the arguments' objects are not exposed",
         file=C_ARGS,
         hunks=[("addr := some a, exposed := true", "addr := some a, exposed := false")],
         test=(C_TESTS_MA, "argStrs_shared")),
    dict(id="ma-alloc-addr",
         what="Mem.allocArg: the arguments' objects are not at the addresses the environment chose",
         file=C_ARGS,
         hunks=[("alive := true, addr := some a,", "alive := true, addr := none,")],
         test=(C_TESTS_MA, "argStrs_shared")),
    dict(id="ma-params-int",
         what="ArgvParams: argc may have any type",
         file=C_ARGS,
         hunks=[("ps = #[pc, pv] ∧ pc.var.type.ty = .int .int ∧ pv", "ps = #[pc, pv] ∧ pv")],
         test=(C_TESTS_MA, "long_argc_not_booted")),
    dict(id="ma-boot-vol",
         what="CStep.boot: volatile parameters of main are not initialised by volatile writes",
         file=C_CLOSED,
         hunks=[("(.stmt (if hasVolParam body then volEntry body else body.body) (.endBlock bs .stop) a [] m₂)",
                 "(.stmt body.body (.endBlock bs .stop) a [] m₂)")],
         test=(C_TESTS_MA, "vol_argc_booted")),
    dict(id="ma-params-const",
         what="ArgvParams: the characters may be qualified (const char **argv)",
         file=C_ARGS,
         hunks=[("q'.ty = .int .char ∧ q'.quals = {}", "q'.ty = .int .char")],
         test=(C_TESTS_MA, "const_argv_not_booted")),
    dict(id="ma-params-envp",
         what="ArgvParams: further parameters (char **envp) are allowed",
         file=C_ARGS,
         hunks=[("ps = #[pc, pv] ∧", "ps.toList.take 2 = [pc, pv] ∧")],
         test=(C_TESTS_MA, "envp_main_not_booted")),
]

C_TESTS_MC = "VerifiedCC/C/SemTestsMemcpy.lean"
MUTATIONS += [
    dict(id="m4-mc-overlap",
         what="Red.memcpy: overlapping ranges are copied",
         file=C_EXPR,
         hunks=[("      (bd ≠ bs ∨ od + n.toNat ≤ os ∨ os + n.toNat ≤ od) →\n", "")],
         test=(C_TESTS_MC, "memcpy_overlap_ub")),
    dict(id="m4-mc-adjacent",
         what="Red.memcpy: ranges that only touch count as overlapping",
         file=C_EXPR,
         hunks=[("(bd ≠ bs ∨ od + n.toNat ≤ os ∨ os + n.toNat ≤ od)", "(bd ≠ bs ∨ od + n.toNat < os ∨ os + n.toNat < od)")],
         test=(C_TESTS_MC, "memcpy_adjacent_ok")),
    dict(id="m4-mc-writable",
         what="Red.memcpy: the destination may be read-only",
         file=C_EXPR,
         hunks=[("m.blocks bd = some blkd → blkd.isWritable → m.blocks bs", "m.blocks bd = some blkd → m.blocks bs")],
         test=(C_TESTS_MC, "memcpy_readonly_ub")),
    dict(id="m4-mc-bytes",
         what="Red.memcpy: the bytes are copied as their integer values (pointer fragments lose provenance)",
         file=C_EXPR,
         hunks=[("(Mem.setBytes blkd od (Mem.getBytes blks os n.toNat))",
                 "(Mem.setBytes blkd od ((Mem.getBytes blks os n.toNat).map m.intAByte))")],
         test=(C_TESTS_MC, "memcpy_copies")),
    dict(id="m4-mc-value",
         what="Red.memcpy: the value is the source pointer",
         file=C_EXPR,
         hunks=[("        (.val (.ptr d) (fd ++ fs ++ fn).settleCall)\n        (((m.commit",
                 "        (.val (.ptr s) (fd ++ fs ++ fn).settleCall)\n        (((m.commit")],
         test=(C_TESTS_MC, "memcpy_copies")),
    dict(id="m4-mc-noconflict",
         what="Red.memcpy: the operands may conflict",
         file=C_EXPR,
         hunks=[("      NoConflict [fd, fs, fn] → 0 < n.toNat →\n", "      0 < n.toNat →\n")],
         test=(C_TESTS_MC, "memcpy_conflict_ub")),
    dict(id="m4-mc-dst-bound",
         what="Red.memcpy: only the first byte of the destination need be in bounds",
         file=C_EXPR,
         hunks=[("Mem.Resolve m (m.norm d) n.toNat 1 bd od", "Mem.Resolve m (m.norm d) 1 1 bd od")],
         test=(C_TESTS_MC, "memcpy_oob_ub")),
    dict(id="m4-mc-nis",
         what="NodeInSlice: __builtin_memcpy is outside the slice (a copy with no step is stuck, not undefined)",
         file=C_EXPR,
         hunks=[("  | .builtin .memcpy .., _ => True\n", "")],
         test=(C_TESTS_MC, "memcpy_inSlice")),
    dict(id="m4-mc-kids",
         what="builtinKids: __builtin_memcpy does not unfold",
         file=C_EXPR,
         hunks=[("  | .memcpy, args => some args.toList\n", "")],
         test=(C_TESTS_MC, "memcpy_unfolds")),
    dict(id="m4-mc-noconflict-count",
         what="Red.memcpy: the count may conflict with the pointer operands",
         file=C_EXPR,
         hunks=[("      NoConflict [fd, fs, fn] → 0 < n.toNat →\n", "      NoConflict [fd, fs] → 0 < n.toNat →\n")],
         test=(C_TESTS_MC, "memcpy_count_conflict_ub")),
    dict(id="m4-mc-settle",
         what="Red.memcpy: the operands' accesses are not settled on return",
         file=C_EXPR,
         hunks=[("        (.val (.ptr d) (fd ++ fs ++ fn).settleCall)\n        (((m.commit",
                 "        (.val (.ptr d) (fd ++ fs ++ fn))\n        (((m.commit")],
         test=(C_TESTS_MC, "memcpy_count_settled")),
    dict(id="m4-mc-offsets",
         what="Red.memcpy: the source's and the destination's offsets are swapped",
         file=C_EXPR,
         hunks=[("(Mem.setBytes blkd od (Mem.getBytes blks os n.toNat))", "(Mem.setBytes blkd os (Mem.getBytes blks od n.toNat))")],
         test=(C_TESTS_MC, "memcpy_partial")),
    dict(id="m4-mc-src-bound",
         what="Red.memcpy: only the first byte of the source need be in bounds",
         file=C_EXPR,
         hunks=[("Mem.Resolve m (m.norm s) n.toNat 1 bs os", "Mem.Resolve m (m.norm s) 1 1 bs os")],
         test=(C_TESTS_MC, "memcpy_src_oob_ub")),
    dict(id="m4-mc-zero-commit",
         what="Red.memcpyZero: an empty copy picks the destination's block (commits an ambiguous pointer)",
         file=C_EXPR,
         hunks=[("        (.val (.ptr d) (fd ++ fs ++ fn).settleCall) m\n", "        (.val (.ptr d) (fd ++ fs ++ fn).settleCall) (m.commit d true)\n")],
         test=(C_TESTS_MC, "memcpy_zero_keeps_amb")),
    dict(id="m4-mc-zero-guard",
         what="Red.memcpy: also for 0 bytes, so an empty copy may commit an ambiguous pointer",
         file=C_EXPR,
         hunks=[("      NoConflict [fd, fs, fn] → 0 < n.toNat →\n", "      NoConflict [fd, fs, fn] →\n")],
         test=(C_TESTS_MC, "memcpy_zero_keeps_amb")),
    dict(id="m4-mc-zero-null",
         what="Red.memcpyZero: the destination need not be a valid pointer",
         file=C_EXPR,
         hunks=[("      Mem.ZeroArg m (m.norm d) bd → Mem.ZeroArg m (m.norm s) bs →\n",
                 "      (Mem.ZeroArg m (m.norm d) bd ∨ True) → Mem.ZeroArg m (m.norm s) bs →\n")],
         test=(C_TESTS_MC, "memcpy_zero_null_ub")),
    dict(id="m4-mc-zero-writable",
         what="Red.memcpyZero: an empty copy into a read-only object is defined",
         file=C_EXPR,
         hunks=[("      m.blocks bd = some blkd → blkd.isWritable →\n",
                 "      (m.blocks bd = some blkd → blkd.isWritable) ∨ True →\n")],
         test=(C_TESTS_MC, "memcpy_zero_readonly_ub")),
    dict(id="m4-mc-zero-null-src",
         what="Red.memcpyZero: the source need not be a valid pointer",
         file=C_EXPR,
         hunks=[("      Mem.ZeroArg m (m.norm d) bd → Mem.ZeroArg m (m.norm s) bs →\n",
                 "      Mem.ZeroArg m (m.norm d) bd → (Mem.ZeroArg m (m.norm s) bs ∨ True) →\n")],
         test=(C_TESTS_MC, "memcpy_zero_null_src_ub")),
    dict(id="m4-mc-zero-value",
         what="Red.memcpyZero: the value is the source pointer",
         file=C_EXPR,
         hunks=[("        (.val (.ptr d) (fd ++ fs ++ fn).settleCall) m\n", "        (.val (.ptr s) (fd ++ fs ++ fn).settleCall) m\n")],
         test=(C_TESTS_MC, "memcpy_zero_result")),
    dict(id="m4-mc-zero-settle",
         what="Red.memcpyZero: the operands' accesses are not settled on return",
         file=C_EXPR,
         hunks=[("        (.val (.ptr d) (fd ++ fs ++ fn).settleCall) m\n", "        (.val (.ptr d) (fd ++ fs ++ fn)) m\n")],
         test=(C_TESTS_MC, "memcpy_zero_result")),
    dict(id="m4-mc-zero-amb-lo",
         what="Mem.ZeroArg: an ambiguous pointer cannot be taken as just past its lower block",
         file=C_MEM,
         hunks=[("  | ambLo {b₁ b₂ i blk} : m.blocks b₁ = some blk → blk.alive → blk.isObject → ZeroArg m (.amb b₁ b₂ i) b₁\n", "")],
         test=(C_TESTS_MC, "memcpy_zero_amb_lo_ok")),
    dict(id="m4-mc-zero-bound",
         what="Mem.ZeroArg: a pointer beyond just past its object is valid",
         file=C_MEM,
         hunks=[("  | blk {b off blk} : m.blocks b = some blk → blk.alive → blk.isObject → off ≤ blk.size →\n",
                 "  | blk {b off blk} : m.blocks b = some blk → blk.alive → blk.isObject →\n")],
         test=(C_TESTS_MC, "memcpy_zero_beyond_ub")),
    dict(id="m4-mc-adjacent-up",
         what="Red.memcpy: a destination just below the source counts as overlapping",
         file=C_EXPR,
         hunks=[("(bd ≠ bs ∨ od + n.toNat ≤ os ∨ os + n.toNat ≤ od)", "(bd ≠ bs ∨ os + n.toNat ≤ od)")],
         test=(C_TESTS_MC, "memcpy_adjacent_ok")),
    dict(id="m4-mc-adjacent-down",
         what="Red.memcpy: a destination just above the source counts as overlapping",
         file=C_EXPR,
         hunks=[("(bd ≠ bs ∨ od + n.toNat ≤ os ∨ os + n.toNat ≤ od)", "(bd ≠ bs ∨ od + n.toNat ≤ os)")],
         test=(C_TESTS_MC, "memcpy_adjacent_ok")),
    dict(id="m4-mc-commit-d",
         what="Red.memcpy: the destination's use does not pick its block",
         file=C_EXPR,
         hunks=[("(((m.commit d true).commit s true).update bd", "((m.commit s true).update bd")],
         test=(C_TESTS_MC, "memcpy_commits_amb")),
    dict(id="m4-mc-commit-s",
         what="Red.memcpy: the source's use does not pick its block",
         file=C_EXPR,
         hunks=[("(((m.commit d true).commit s true).update bd", "((m.commit d true).update bd")],
         test=(C_TESTS_MC, "memcpy_commits_amb")),
]

# --- Issue #132: Slice.prune keeps the definitions with symbol attributes
# (docs/design/MUTATIONS.md, *Issue 132*).
MUTATIONS += [
    dict(id="i132-prune-used-fun",
         what="Slice.funPrunable: an unreferenced header function with __attribute__((used)), which GCC emits, is removed",
         file=SLICE,
         hunks=[(" && sys f.loc.file && f.attrs == {}\n", " && sys f.loc.file\n")],
         test=(INTAKE_TESTS, "used_attr_helper_kept")),
    dict(id="i132-prune-used-object",
         what="Slice.globalPrunable: an unreferenced header object with __attribute__((used)), which GCC emits, is removed",
         file=SLICE,
         hunks=[(" && sys g.loc.file && g.attrs == {}\n", " && sys g.loc.file\n")],
         test=(INTAKE_TESTS, "used_attr_object_kept")),
]

def module_of(path):
    if path.startswith(TESTS_SRC):
        path = path[len(TESTS_SRC):]
    return path[:-len(".lean")].replace("/", ".")


def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return p.returncode, p.stdout


class CopyError(Exception):
    pass


FICLONE = 0x40049409  # linux/fs.h: _IOW(0x94, 9, int)


def copy_file(src, dst):
    """Copy the file SRC to DST (following symlinks) and its metadata, as a
    reflink where the filesystem has them (XFS, Btrfs: FICLONE shares the
    blocks copy-on-write, so the copy is instant and takes no space until
    written, and DST is still a file of its own), else as a plain copy.
    Anything but a regular file (a named pipe, which open would block on,
    a socket, a device) is refused (shutil.SpecialFileError, an OSError),
    as shutil.copyfile refuses it."""
    if not stat.S_ISREG(os.stat(src).st_mode):
        raise shutil.SpecialFileError(f"{src} is not a regular file")
    try:
        with open(src, "rb") as fi, open(dst, "wb") as fo:
            fcntl.ioctl(fo.fileno(), FICLONE, fi.fileno())
    except OSError:
        shutil.copyfile(src, dst)
    shutil.copystat(src, dst)
    return dst


def copy_private(src, dst):
    """Copy the tree SRC to DST so that nothing in DST is shared with
    another tree: every symlink under SRC (or SRC itself, e.g. a
    symlinked `.lake` or `.lake/build`, which a cache setup may point at a
    shared directory) is copied through, as the real files and directories
    it points to. Otherwise a mutant's `lake build` would write its
    outputs (.olean, .ilean, traces) through the symlink into the shared
    target, corrupting the baseline, the other mutants and the working
    tree's build. A dangling or cyclic symlink is refused (CopyError), and
    DST is checked to contain no symlink at all. Files are reflinked where
    the filesystem allows it (copy_file)."""
    try:
        shutil.copytree(src, dst, symlinks=False, copy_function=copy_file)
    except (shutil.Error, OSError) as e:
        raise CopyError(f"cannot copy {src} as private files (a dangling or cyclic symlink?): "
                        + str(e)[:600])
    for d, dirs, files in os.walk(dst):
        for n in dirs + files:
            if os.path.islink(os.path.join(d, n)):
                raise CopyError(f"{os.path.join(d, n)} is still a symlink after copying {src}")


def make_copy(dest):
    """Copy the working tree's files (tracked, and untracked but not
    ignored) and `.lake` to `dest`, all as private files (copy_private:
    symlinks are copied through, so no build output is shared)."""
    rc, out = run(["git", "ls-files", "-z", "-co", "--exclude-standard"], ROOT)
    if rc != 0:
        sys.exit("mutation-check: git ls-files failed:\n" + out)
    for rel in out.split("\0"):
        if not rel or not os.path.isfile(os.path.join(ROOT, rel)):
            continue
        d = os.path.join(dest, os.path.dirname(rel))
        os.makedirs(d, exist_ok=True)
        copy_file(os.path.join(ROOT, rel), os.path.join(dest, rel))
    lake = os.path.join(ROOT, ".lake")
    if os.path.isdir(lake):
        copy_private(lake, os.path.join(dest, ".lake"))


# Declaration spans. Lean ignores indentation between commands, so a
# declaration ends at the first later line, at top level (outside block
# comments and string literals), that starts a command at any indentation:
#
# * a line in column 0 that is not a continuation of the declaration
#   (CONTINUATION): whatever command it starts (theorem, opaque, #guard,
#   @[...], a doc comment, macro, someFutureCommand, ...), so no list of
#   commands is needed in column 0. The continuations in column 0 are the
#   clauses of a declaration and closing brackets; a `--` comment or a
#   plain `/-` comment continues the declaration too (a `/--` or `/-!`
#   comment does not: it starts the next command);
# * an indented line whose first token, after any `@[...]` attributes and
#   modifiers, is a keyword that only starts a command (COMMAND): no term,
#   tactic or declaration clause begins with one.
#
# * (twenty-fourth review) no list of commands can be complete (e.g.
#   `register_option`, `add_decl_doc`, `run_cmd` were missing), so an
#   indented line inside the span whose first token is shaped like a
#   command keyword (WORD_SHAPED: ASCII lowercase letters and `_`,
#   possibly ending in `!`, `?` or `%`; every command of Lean, its
#   standard library and this project starts with such a word or with an
#   AMBIGUOUS token, and the project declares no command syntax) is
#   refused unless that word is a known term or tactic word (CONT_WORDS,
#   none of which starts a command), or is followed on the line by an
#   operator or closing bracket (FOLLOW_INFIX: `x = ...`, `h ▸ ...`,
#   `lemma_name]`) or by `:=` (a `where` or structure-instance field),
#   which no command keyword is followed by, so the line continues a term. A word not known is never assumed to continue the
#   declaration: the span is refused (SpanError, NOSPAN) and the word must
#   be added to CONT_WORDS (if it is not a command) by hand.
#
# A command starting in the middle of a line (after another token on the
# same line) is not detected; the test files start every command on its
# own line.
#
# A line is judged by its first token after any leading plain block
# comments (first_token), as if that token began the line (review 23).
#
# An indented line whose first token may start either a command or part
# of the declaration (AMBIGUOUS: `open ... in` and `set_option ... in` are
# also tactics and terms, a `/--` doc comment, `@[...]` or a modifier may
# begin a structure field, a `#guard`-like `#` command may also be a
# tactic; `#[` is an array literal and is not ambiguous) is not decided: if
# one occurs inside the span, the span is refused (SpanError), as is a
# name declared more than once or a span running into a block comment
# never closed. The test files are written so that
# neither happens (tests/mutation_check_test.py).
CONTINUATION = re.compile(r"^(?:\||where\b|termination_by\b|decreasing_by\b|"
                          r"deriving\b(?!\s+instance\b)|with\b|by\b|:=|<;>|·|[)\]}⟩]|--|/-(?![-!]))")
MODIFIERS = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
NAMED = r"(?:theorem|lemma|def|abbrev|instance|opaque|axiom|structure|inductive|class)"
ATTRS = r"(?:@\[[^\]]*\]\s*)*"
COMMAND = re.compile(r"^\s+" + ATTRS + r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|"
                     r"local|scoped)\s+)*"
                     r"(?:theorem|lemma|def|abbrev|instance|opaque|axiom|structure|inductive|class|"
                     r"example|namespace|section|end|mutual|universe|variable|omit|include|export|"
                     r"attribute|initialize|builtin_initialize|deriving\s+instance|"
                     r"macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|"
                     r"elab|elab_rules|declare_syntax_cat)(?![\w'!?.])")
AMBIGUOUS = re.compile(r"^\s+(?:(?:open|set_option|private|protected|noncomputable|partial|unsafe|"
                       r"nonrec|local|scoped)(?![\w'!?.])|/--|/-!|@\[|#[a-z_])")


# The first token of an indented line and the first non-blank character
# after it. The token is a maximal run of identifier characters: any other
# character ends it, so a comment delimiter (`/-`, `--`) or an operator
# directly after a word is not part of it (review 25: `run_cmd/- c -/`
# was one unknown-shaped token, hence accepted).
FIRST_WORD = re.compile(r"^\s+([\w'!?%#.]+)\s*(.?)")
WORD_SHAPED = re.compile(r"#?[a-z_]+[!?%]?")
FOLLOW_INFIX = set("=≠∧∨→↔≤≥<>∈∉▸+*∘])}⟩,?")
# Words that start a term, a tactic or a clause, never a command. Keep
# command keywords out (tests/mutation_check_test.py checks some).
CONT_WORDS = frozenset("""
    fun let have show suffices if then else match with do by at from calc return for
    in unless where some none true false and or not nofun nomatch
    simp simp_all simpa dsimp simp_arith cases rcases obtain refine refine' rw rwa
    rewrite erw intro intros rintro exact exacts apply constructor decide native_decide
    omega rfl subst subst_vars revert unfold induction case next all_goals any_goals
    first try repeat iterate focus rotate_left rotate_right exfalso split by_cases
    by_contra contradiction trivial assumption congr ext funext specialize generalize
    change conv injection left right exists use skip done and_intros bv_decide grind
    norm_cast push_cast clear rename_i show_term absurd calc_step nth_rewrite
    truth subobject check c m stk h byte resolve run_tac
    """.split())


class SpanError(Exception):
    pass


def lex_state(line, depth, in_str):
    """The (block-comment depth, inside a string literal) after LINE, given
    those before it. Nested `/- -/` comments, `--` line comments, string
    literals with escapes, and character literals such as '"' (so that
    they open no string) are recognised."""
    i, n = 0, len(line)
    while i < n:
        c = line[i]
        if in_str:
            if c == "\\":
                i += 2
                continue
            if c == '"':
                in_str = False
        elif depth > 0:
            if line.startswith("/-", i):
                depth += 1
                i += 2
                continue
            if line.startswith("-/", i):
                depth -= 1
                i += 2
                continue
        elif line.startswith("--", i):
            break
        elif line.startswith("/-", i):
            depth += 1
            i += 2
            continue
        elif c == '"':
            in_str = True
        elif c == "'" and (i == 0 or not (line[i - 1].isalnum() or line[i - 1] in "_'!?")):
            m = re.match(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'", line[i:])
            if m:
                i += m.end()
                continue
        i += 1
    return depth, in_str


def first_token(line, depth):
    """Skip, from the start of LINE (inside DEPTH open block comments), the
    rest of those comments, whitespace and any further plain `/- -/`
    comments (nested, possibly several; a `/--` or `/-!` doc comment is a
    token). Returns (index of the first token or None, depth at that point
    or at the end of LINE)."""
    i, n = 0, len(line)
    while i < n:
        if depth > 0:
            if line.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif line.startswith("-/", i):
                depth, i = depth - 1, i + 2
            else:
                i += 1
        elif line[i] in " \t":
            i += 1
        elif line.startswith("/-", i) and not line.startswith(("/--", "/-!"), i):
            depth, i = 1, i + 2
        else:
            return i, depth
    return None, depth


def unknown_word(eff):
    """The first token of the indented line EFF if it is shaped like a
    command keyword, is not a known term or tactic word and is not
    followed by an operator or closing bracket; otherwise None."""
    m = FIRST_WORD.match(eff)
    if not m or not WORD_SHAPED.fullmatch(m.group(1)):
        return None
    if m.group(1) in CONT_WORDS or m.group(2) in FOLLOW_INFIX:
        return None
    if eff[m.start(2):].startswith(":="):  # a `where` or structure-instance field
        return None
    return m.group(1)


def decl_span_lines(lines, name):
    """The 1-based line range [start, end) of top-level declaration `name`
    in LINES (see CONTINUATION, COMMAND), or None if there is none. Raises
    SpanError if `name` is declared more than once, an AMBIGUOUS line
    occurs inside its span, or the span runs into a block comment that is
    never closed. A line that begins with plain block comments is judged
    by its first token after them (review 23: `/- c -/ opaque o` starts a
    command), as if that token began the line: in column 0 if the line (or
    the line where the comments began) does, indented otherwise."""
    pat = re.compile(r"^\s*" + ATTRS + MODIFIERS + NAMED + r"\s+"
                     + re.escape(name) + r"(?![\w'!?.])")
    depth, in_str, span, start = 0, False, None, None
    # Column mode ("0" or "indent") of a leading comment still open at the
    # end of the previous line, whose first token is still to come.
    pending = None
    for i, l in enumerate(lines):
        eff = None  # the line as judged, or None (nothing to judge)
        if depth == 0 and not in_str:
            pos, d = first_token(l, 0)
            col0 = l[:1] not in ("", " ", "\t")
            if pos is None:
                pending = ("0" if col0 else "indent") if d > 0 else None
            elif pos == 0 or not l[:pos].strip():
                eff = l
            else:
                eff = l[pos:] if col0 else " " + l[pos:]
        elif pending is not None and not in_str:
            pos, d = first_token(l, depth)
            if pos is not None:
                eff = l[pos:] if pending == "0" else " " + l[pos:]
                pending = None
            elif d == 0:
                pending = None
        if eff is not None and pat.match(eff):
            if span is not None or start is not None:
                raise SpanError(f"{name} is declared more than once (lines "
                                f"{(span or (start + 1,))[0]} and {i + 1})")
            start = i
        elif start is not None and eff is not None:
            if (eff[:1] not in ("", " ", "\t") and not CONTINUATION.match(eff)) or COMMAND.match(eff):
                span, start = (start + 1, i + 1), None
            elif AMBIGUOUS.match(eff):
                raise SpanError(f"line {i + 1} ({eff.strip()[:40]!r}) inside {name} may start a "
                                f"command; cannot determine where {name} ends")
            elif unknown_word(eff):
                raise SpanError(f"line {i + 1} ({eff.strip()[:40]!r}) inside {name} starts with "
                                f"{unknown_word(eff)!r}, which may start a command and is not a "
                                f"known term or tactic word (CONT_WORDS); cannot determine "
                                f"where {name} ends")
        depth, in_str = lex_state(l, depth, in_str)
    if start is not None:
        if depth > 0 or in_str:
            raise SpanError(f"{name} runs into an unterminated block comment or string at the "
                            f"end of the file; cannot determine where {name} ends")
        span = (start + 1, len(lines) + 1)
    return span


def decl_span(path, name):
    """The 1-based line range [start, end) of top-level declaration `name`."""
    return decl_span_lines(open(path, encoding="utf-8").read().split("\n"), name)


def test_span_errors(base, muts):
    """The named tests (in the unmutated copy BASE) that are missing or
    whose span cannot be determined (SpanError)."""
    bad = []
    for tfile, tdecl in sorted({m["test"] for m in muts}):
        try:
            if decl_span(os.path.join(base, tfile), tdecl) is None:
                bad.append(f"no declaration {tdecl} in {tfile}")
        except SpanError as e:
            bad.append(f"{tfile}: {e}")
    return bad


ERR = re.compile(r"^error: (?:\./)?(\S+?\.lean):(\d+):(\d+):")


def classify(scratch, m, rc, out):
    tfile, tdecl = m["test"]
    try:
        span = decl_span(os.path.join(scratch, tfile), tdecl)
    except SpanError as e:
        return "NOSPAN", f"{tfile}: {e}"
    if span is None:
        return "NOTEST", f"no declaration {tdecl} in {tfile}"
    errs = []
    for line in out.split("\n"):
        g = ERR.match(line)
        if g:
            errs.append((g.group(1), int(g.group(2))))
    if any(f == tfile and span[0] <= l < span[1] for f, l in errs):
        return "KILLED", f"{tfile}:{span[0]} {tdecl}"
    if rc != 0:
        return "ELSEWHERE", first_errors(out, 3)
    return "SURVIVED", ""


def apply(path, hunks):
    s = open(path, encoding="utf-8").read()
    for old, new in hunks:
        n = s.count(old)
        if n != 1:
            return f"pattern occurs {n} times: {old[:60]!r}"
        s = s.replace(old, new)
    open(path, "w", encoding="utf-8").write(s)
    return None


def first_errors(out, n=2):
    errs = [g.group(1) + ":" + g.group(2) for g in map(ERR.match, out.split("\n")) if g]
    return ", ".join(errs[:n]) or "(no located error)"


def check(base, work, m, keep, full):
    t0 = time.time()
    scratch = os.path.join(work, m["id"])
    try:
        try:
            copy_private(base, scratch)
        except CopyError as e:
            return m, "COPYFAIL", str(e), time.time() - t0
        err = apply(os.path.join(scratch, m["file"]), m["hunks"])
        if err:
            return m, "NOPATCH", err, time.time() - t0
        rc, out = run(["lake", "build", module_of(m["test"][0])], scratch)
        with open(os.path.join(work, m["id"] + ".log"), "w", encoding="utf-8") as f:
            f.write(out)
        st, info = classify(scratch, m, rc, out)
        if full:
            rc2, out2 = run(["lake", "build"], scratch)
            with open(os.path.join(work, m["id"] + ".full.log"), "w", encoding="utf-8") as f:
                f.write(out2)
            others = []
            for g in map(ERR.match, out2.split("\n")):
                if g and g.group(1) != m["test"][0] and g.group(1) + ":" + g.group(2) not in others:
                    others.append(g.group(1) + ":" + g.group(2))
            files = sorted({o.rsplit(":", 1)[0] for o in others})
            info += "; full build: " + ("passes" if rc2 == 0 else
                                        "also rejected in " + (", ".join(files) or "(no other file)"))
        return m, st, info, time.time() - t0
    finally:
        if not keep:
            shutil.rmtree(scratch, ignore_errors=True)


# PR 69, Codex round 2: the separate break and continue flags of
# Typed.jumps.
MUTATIONS += [
    dict(id="m4-continue-anywhere",
         what="Typed.jumps: continue may be outside every loop (Cont.continueAt finds none)",
         file=TYPED,
         hunks=[("  | .continue => cont\n", "  | .continue => true\n")],
         test=(LOWER_TESTS, "typed_jumps")),
    dict(id="m4-switch-continue",
         what="Typed.jumps: a switch is a target for continue, as a loop is",
         file=TYPED,
         hunks=[("  | .switch _ b => jumps true cont b\n", "  | .switch _ b => jumps true true b\n")],
         test=(LOWER_TESTS, "typed_jumps")),
]


def parse_shard(arg):
    """`I/N` (1 <= I <= N) as (I, N); None if malformed."""
    m = re.fullmatch(r"([0-9]+)/([0-9]+)", arg)
    if not m:
        return None
    i, n = int(m.group(1)), int(m.group(2))
    return (i, n) if 1 <= i <= n else None


def shard_of(muts, shard):
    """The mutations of shard I/N: those whose index in MUTS is I-1 modulo N."""
    if shard is None:
        return list(muts)
    i, n = shard
    return [m for k, m in enumerate(muts) if k % n == i - 1]


def main(argv):
    jobs, keep, full, listing, shard, ids = 4, False, False, False, None, []
    it = iter(argv)
    for a in it:
        if a == "-j":
            jobs = int(next(it))
        elif a == "--full":
            full = True
        elif a == "--keep":
            keep = True
        elif a == "--list":
            listing = True
        elif a == "--shard":
            arg = next(it, "")
            shard = parse_shard(arg)
            if shard is None:
                sys.exit(f"mutation-check: --shard takes I/N with 1 <= I <= N, not '{arg}'")
        else:
            ids.append(a)
    unknown = set(ids) - {m["id"] for m in MUTATIONS}
    if unknown:
        sys.exit("mutation-check: unknown mutation " + ", ".join(sorted(unknown)))
    # The shard is taken of the whole list, so a mutation's shard does not
    # depend on the identifiers selected with it.
    muts = [m for m in shard_of(MUTATIONS, shard) if not ids or m["id"] in ids]
    if listing:
        for m in muts:
            print(f"{m['id']:20} {m['file']:30} {m['test'][1]:28} {m['what']}")
        return 0
    if not muts:
        print("mutation-check: no mutation selected")
        return 0
    t0 = time.time()
    work = tempfile.mkdtemp(prefix="vcc-mutation-")
    status = 0
    try:
        base = os.path.join(work, "base")
        try:
            make_copy(base)
        except CopyError as e:
            print(f"mutation-check: {e}", file=sys.stderr)
            return 2
        bad = test_span_errors(base, muts)
        if bad:
            for b in bad:
                print(f"mutation-check: setup error: {b}", file=sys.stderr)
            return 2
        rc, out = run(["lake", "build"] + [module_of(f) for f in sorted({m["test"][0] for m in muts})], base)
        if rc != 0:
            print(out[-4000:])
            print("BASELINE FAIL: the unmutated copy does not build the test modules")
            return 1
        print(f"BASELINE ok ({time.time() - t0:.0f}s)")
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            results = list(ex.map(lambda m: check(base, work, m, keep, full), muts))
        print()
        print(f"{'mutation':20} {'result':10} {'time':>5}  detail")
        for m, st, info, dt in results:
            print(f"{m['id']:20} {st:10} {dt:4.0f}s  {info}")
            if st != "KILLED":
                status = 1
        n = sum(1 for r in results if r[1] == "KILLED")
        print(f"\n{n}/{len(results)} mutants killed by their named test "
              f"({time.time() - t0:.0f}s total; logs in {work if keep else 'removed scratch dir'})")
    finally:
        if not keep:
            shutil.rmtree(work, ignore_errors=True)
    return status


# Milestone 4, structures and unions: rebased onto PR #56 (do, for).
MUTATIONS += [
    dict(id="m4s-rb-comp-do",
         what="Slice.compStmt: the body of a do loop has no structure and union checks",
         file=SLICE,
         hunks=[("  | .doWhile b c => compStmt cs vars loc b ++ compExpr cs c\n", "  | .doWhile b c => compExpr cs c\n")],
         test=(STRUCTS_TESTS, "comp_stmt_loops")),
    dict(id="m4s-rb-comp-for",
         what="Slice.compStmt: the body of a for loop has no structure and union checks",
         file=SLICE,
         hunks=[("      | none => ok) ++ compStmt cs vars loc b\n  | .switch e b =>",
                 "      | none => ok)\n  | .switch e b =>")],
         test=(STRUCTS_TESTS, "comp_stmt_loops")),
]

# Milestone 4, structures and unions: rebased onto PR #53 (_Bool).
MUTATIONS += [
    dict(id="m4s-rb53-bool-member",
         what="Slice.memberOk: a _Bool member is admitted",
         file=SLICE,
         hunks=[("    !CType.boolHeld m.type.ty && !CType.unmodelled", "    !CType.unmodelled")],
         test=(STRUCTS_TESTS, "comp_bool_member")),
    dict(id="m4s-rb53-bool-member-array",
         what="Slice.CType.boolHeld: an array of _Bool is not seen",
         file=SLICE,
         hunks=[("  | .array (.mk t _ _) _ => CType.boolHeld t\n", "")],
         test=(STRUCTS_TESTS, "comp_bool_member")),
]

# Milestone 4, structures and unions: compStmt after PR #69 (switch).
MUTATIONS += [
    dict(id="m4s-rb69-comp-switch",
         what="Slice.compStmt: the body of a switch has no structure and union checks",
         file=SLICE,
         hunks=[("  | .switch e b => compExpr cs e ++ compStmt cs vars e.loc b\n", "")],
         test=(STRUCTS_TESTS, "comp_stmt_switch")),
    dict(id="m4s-rb69-comp-case",
         what="Slice.compStmt: a case or default label's statement has no structure and union checks",
         file=SLICE,
         hunks=[("  | .case _ _ b | .default b | .label _ b => compStmt cs vars loc b\n",
                 "  | .label _ b => compStmt cs vars loc b\n")],
         test=(STRUCTS_TESTS, "comp_switch_source")),
    dict(id="m4s-rb69-comp-switch-ctl",
         what="Slice.compStmt: a switch's controlling expression has no structure and union checks",
         file=SLICE,
         hunks=[("  | .switch e b => compExpr cs e ++ compStmt cs vars e.loc b\n",
                 "  | .switch e b => compStmt cs vars e.loc b\n")],
         test=(STRUCTS_TESTS, "comp_switch_source")),
    dict(id="m4s-rb69-comp-label",
         what="Slice.compStmt: a labelled statement has no structure and union checks",
         file=SLICE,
         hunks=[("  | .case _ _ b | .default b | .label _ b => compStmt cs vars loc b\n",
                 "  | .case _ _ b | .default b => compStmt cs vars loc b\n")],
         test=(STRUCTS_TESTS, "comp_stmt_switch")),
]

# Milestone 4, structures and unions: issue #59 (Codex round 4 on PR #51).
MUTATIONS += [
    dict(id="m4s-r4-member-nested-array",
         what="Slice.memberAlign: only one level of arrays (an array of arrays has no alignment checked)",
         file=SLICE,
         hunks=[("  | .array (.mk t _ _) _ => memberAlign cs t\n",
                 "  | .array (.mk (.array ..) _ _) _ => none\n  | .array (.mk t _ _) _ => memberAlign cs t\n")],
         test=(STRUCTS_TESTS, "comp_member_nested_array")),
    dict(id="m4s-r4-enum-unused",
         what="Slice.checkLinkReach: an unused declaration's type is checked (the unit is refused, not left to the link check)",
         file=SLICE,
         hunks=[("  let gs := p.globals.toList.filter fun g => g.status != .declaration || used g.symbol\n",
                 "  let gs := p.globals.toList\n")],
         test=(STRUCTS_TESTS, "enum_reach_unit")),
    dict(id="m4s-r4-enum-unused-fun",
         what="Slice.checkLinkReach: an unused function declaration's type is checked (the unit is refused, not left to the link check)",
         file=SLICE,
         hunks=[("  let fs := p.functions.toList.filter fun f => f.body.isSome || f.definition != .none || used f.symbol\n",
                 "  let fs := p.functions.toList\n")],
         test=("tests/lean/DriverTests.lean", "enum_reach_unused_fun")),
    dict(id="m4s-r4-enum-used-fun",
         what="Slice.checkLinkReach: a function the unit declares and calls is left to the link check",
         file=SLICE,
         hunks=[("f.definition != .none || used f.symbol\n", "f.definition != .none\n")],
         test=("tests/lean/DriverTests.lean", "enum_reach_unused_fun")),
]


# --- Issue #116: checkFile runs the link model with a merge sort and the
# boundary's, exports' and dynamic loader's checks with the labels' map.
MUTATIONS += [
    dict(id="i116-model-slow",
         what="checkFile: the link model by model, whose foreign labels are sorted by insertion",
         file=IMGCHECK,
         hunks=[("    match modelFast f R units foreign envRet with", "    match model f R units foreign envRet with")],
         test=(IMGTESTS, "image_fast_sort")),
    dict(id="i116-image-slow",
         what="checkFile: the boundary's, exports' and dynamic loader's checks by imageProblems, Linked.addr per symbol",
         file=IMGCHECK,
         hunks=[("        imageProblemsFast m f R L start ++", "        imageProblems f R L start ++")],
         test=(IMGTESTS, "image_fast_sort")),
    dict(id="i116-sort-insertion",
         what="foreignPiecesFast: the labels of a foreign piece sorted by insertion (Link.sortBy)",
         file=IMGCHECK,
         hunks=[("      let ls := sortByFast (·.2) (labels.filter", "      let ls := sortBy (·.2) (labels.filter")],
         test=(IMGTESTS, "image_fast_sort")),
    dict(id="i116-boundary-addr",
         what="imageProblemsFast: the boundary's check looks each foreign function up by Linked.addr",
         file=IMGCHECK,
         hunks=[("  boundaryProblemsWith (fun l => m[l]?) L R ++", "  boundaryProblemsWith L.addr L R ++")],
         test=(IMGTESTS, "image_fast_sort")),
]

# --- The CFrontend repin (lean-c-frontend's current AST): the new
# premises of the semantics and the intake's new refusals.
MUTATIONS += [
    dict(id="cfr-sizeof-value",
         what="Red.sizeofType: sizeof of a type is 0, not the size the frontend computed",
         file=C_EXPR,
         hunks=[("Red X (.src (.mk (.sizeofType t v) ty cat loc)) m (.val (.int v) []) m",
                 "Red X (.src (.mk (.sizeofType t v) ty cat loc)) m (.val (.int 0) []) m")],
         test=(C_TESTS, "sizeof_alignof_value")),
    dict(id="cfr-alignof-value",
         what="Red.alignofType: _Alignof of a type is 0, not the alignment the frontend computed",
         file=C_EXPR,
         hunks=[("Red X (.src (.mk (.alignofType t v) ty cat loc)) m (.val (.int v) []) m",
                 "Red X (.src (.mk (.alignofType t v) ty cat loc)) m (.val (.int 0) []) m")],
         test=(C_TESTS, "sizeof_alignof_value")),
    dict(id="cfr-ofabi-bits",
         what="OfAbi.int: an ABI value may be one of a bit-field width type",
         file=C_VAL,
         hunks=[("k ≠ .bool → k.isBits = false → scalarSize T (.int k)", "k ≠ .bool → scalarSize T (.int k)")],
         test=(C_TESTS_R2, "ofAbi_bits_none")),
    dict(id="cfr-bitop-bits",
         what="Typed.bitOperandOk: a bit-field width type may be the operand of a byte swap or bit count",
         file=TYPED,
         hunks=[("  | some (.int k) => Slice.intKindOk k && k != .bool && !Target.x86_64_linux.isSigned k &&\n",
                 "  | some (.int k) => k != .bool && !Target.x86_64_linux.isSigned k &&\n")],
         test=(LOWER_TESTS, "typed_bit_operand_bits")),
    dict(id="cfr-labels-vlaexit",
         what="Typed.labelNames: the labels of the jump a vlaExit wraps are found",
         file=TYPED,
         hunks=[("  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm ..\n"
                 "  | .pragma _ => []\n\ndef labelNamesArr",
                 "  | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vmDecl _ | .vmStatic .. | .asm ..\n"
                 "  | .pragma _ => []\n  | .vlaExit _ j => labelNames j\n\ndef labelNamesArr")],
         test=(LOWER_TESTS, "typed_labels_vlaExit")),
    dict(id="cfr-slice-common",
         what="Slice.checkGlobal: a common symbol is accepted",
         file=SLICE,
         hunks=[("  (if g.common then", "  (if false && g.common then")],
         test=(INTAKE_TESTS, "common_rejected")),
    dict(id="cfr-slice-freefloat",
         what="Slice.checkGlobal: an initialiser folding a floating operation whose result C does not fix is accepted",
         file=SLICE,
         hunks=[("      (match i.freeFloat with", "      (match (none : Option SrcPos) with")],
         test=(INTAKE_TESTS, "freeFloat_rejected")),
    dict(id="cfr-slice-fenv",
         what="Slice.ExprNode.forbidden?: a node in the scope of FENV_ACCESS ON is accepted",
         file=SLICE,
         hunks=[("  | n => if ExprNode.fenvAccess n then", "  | n => if false && ExprNode.fenvAccess n then")],
         test=(INTAKE_TESTS, "fenv_rejected")),
    dict(id="cfr-slice-quals-align",
         what="Slice.plainQuals: a type with an alignment (an aligned typedef) is a slice type",
         file=SLICE,
         hunks=[("def plainQuals (q : Quals) : Bool := q.isNone && q.align == 0",
                 "def plainQuals (q : Quals) : Bool := q.isNone")],
         test=(INTAKE_TESTS, "aligned_type_rejected")),
    dict(id="cfr-slice-identity-cast",
         what="Slice.checkConv: a cast of a pointer to its own type is accepted",
         file=SLICE,
         hunks=[("    if intToIntConv src dst then ok\n", "    if intToIntConv src dst || identityConv src dst then ok\n")],
         test=(INTAKE_TESTS, "identity_cast_rejected")),
    dict(id="cfr-slice-unmodelled-member",
         what="Slice.memberOk: a complex or atomic member (or a pointer to one) is accepted",
         file=SLICE,
         hunks=[("    !CType.boolHeld m.type.ty && !CType.unmodelled m.type.ty &&\n", "    !CType.boolHeld m.type.ty &&\n")],
         test=(STRUCTS_TESTS, "comp_unmodelled_member")),
    dict(id="cfr-link-unmodelled-reach",
         what="Slice.linkFree: a complex or atomic member reached through a pointer member is accepted",
         file=SLICE,
         hunks=[("  d.members.all fun m => !QualType.hasEnum m.type && !CType.unmodelled m.type.ty",
                 "  d.members.all fun m => !QualType.hasEnum m.type")],
         test=(STRUCTS_TESTS, "unmodelled_reach")),
]

# Milestone 4, the floats slice: one mutation per rule of the C
# semantics' floating point (docs/C-SEMANTICS.md, *Floating point*).
C_FLOAT = "VerifiedCCSpec/C/Float.lean"
C_TESTS_FLT = "VerifiedCC/C/SemTestsFloat.lean"
MUTATIONS += [
    dict(id="flt-toint-range",
         what="fltToInt: the range of a double to int conversion admits INT_MAX + 1",
         file=C_FLOAT,
         hunks=[("IEEEFloat.Format.binary64 (T.intMin k) (T.intMax k) a",
                 "IEEEFloat.Format.binary64 (T.intMin k) (T.intMax k + 1) a")],
         test=(C_TESTS_FLT, "toInt_boundaries")),
    dict(id="flt-toint-bool",
         what="Conv.fltToInt: a floating value converts to _Bool by truncation",
         file=C_VAL,
         hunks=[("      dst = .int k₂ → k₂ ≠ .bool → T.intWidth k₂ ≤ 64 →",
                 "      dst = .int k₂ → True → T.intWidth k₂ ≤ 64 →")],
         test=(C_TESTS_FLT, "conv_toBool_not_trunc")),
    dict(id="flt-toint-kind",
         what="Conv.fltToInt: the usual arithmetic conversions may convert a floating operand to an integer",
         file=C_VAL,
         hunks=[("(k = .assign ∨ k = .cast) → src = .float fk → fltFmt T fk = some f →\n      dst = .int k₂ → k₂ ≠ .bool",
                 "True → src = .float fk → fltFmt T fk = some f →\n      dst = .int k₂ → k₂ ≠ .bool")],
         test=(C_TESTS_FLT, "usualArith_not_toInt")),
    dict(id="flt-slice-tobool",
         what="ConvInSlice: a truncating floating to _Bool conversion is in the slice",
         file=C_VAL,
         hunks=[("IsFlt T src ∧ IsInt64 T dst ∧ dst ≠ .int .bool) ∨", "IsFlt T src ∧ IsInt64 T dst) ∨")],
         test=(C_TESTS_FLT, "slice_toBool_not_trunc")),
    dict(id="flt-fromint-width",
         what="Conv.intToFlt: a __int128 operand converts through its low 64 bits",
         file=C_VAL,
         hunks=[("      T.intWidth k₁ ≤ 64 → dst = .float fk →", "      True → dst = .float fk →")],
         test=(C_TESTS_FLT, "int128_toFlt_not_low64")),
    dict(id="flt-fromint-signed",
         what="intToFlt: an unsigned operand converts as a signed one",
         file=C_FLOAT,
         hunks=[("  | .f64, v => .f64 (if T.isSigned k then", "  | .f64, v => .f64 (if true then")],
         test=(C_TESTS_FLT, "fromInt")),
    dict(id="flt-cmp-nan",
         what="fltCmp: a < b is !(a >= b), true for a NaN operand",
         file=C_FLOAT,
         hunks=[("    | .lt => X86Float.C.Double.lt a b", "    | .lt => !X86Float.C.Double.ge a b")],
         test=(C_TESTS_FLT, "compare")),
    dict(id="flt-truth-bits",
         what="fltTruth: a double's truth is its bits' (-0.0 is true)",
         file=C_FLOAT,
         hunks=[("  | .f64 a => some (X86Float.C.Double.ne a 0)", "  | .f64 a => some (a != 0)")],
         test=(C_TESTS_FLT, "truth_float")),
    dict(id="flt-neg-sub",
         what="fltNeg: -x is 0 - x",
         file=C_FLOAT,
         hunks=[("  | .f64, .f64 a => some (.f64 (X86Float.C.Double.neg a))",
                 "  | .f64, .f64 a => some (.f64 (X86Float.C.Double.sub 0 a))")],
         test=(C_TESTS_FLT, "neg_not_sub")),
    dict(id="flt-arith-ref",
         what="FltArith: a double operation has only the reference result (no NaN of either sign)",
         file=C_FLOAT,
         hunks=[("fltBinOp o = some op → X86Float.C.Double.BinPermitted op a b r →",
                 "fltBinOp o = some op → r = IEEEFloat.C.BinOp.ref IEEEFloat.Format.binary64 op a b →")],
         test=(C_TESTS_FLT, "zero_div_zero")),
    dict(id="flt-narrow-ub",
         what="FltConv: double to float has no result (out-of-range narrowing undefined, against F.3)",
         file=C_FLOAT,
         hunks=[("  | f64f32 {a r} : X86Float.C.Double.ToFloatPermitted a r →", "  | f64f32 {a r} : False →")],
         test=(C_TESTS_FLT, "convert")),
    dict(id="flt-copy-any",
         what="FltConv: a double to double conversion need not keep the bits",
         file=C_FLOAT,
         hunks=[("IEEEFloat.C.ConvertPermitted IEEEFloat.Format.binary64 IEEEFloat.Format.binary64 a r →",
                 "(IEEEFloat.C.ConvertPermitted IEEEFloat.Format.binary64 IEEEFloat.Format.binary64 a r ∨ True) →")],
         test=(C_TESTS_FLT, "convert")),
    dict(id="flt-decode-sign",
         what="fltOfBytes: a double's sign bit is dropped (NaN bits not kept)",
         file=C_MEM,
         hunks=[("  | .f64, bs => .f64 (BitVec.ofNat 64 (natOfBytes bs))",
                 "  | .f64, bs => .f64 (BitVec.ofNat 64 (natOfBytes bs % 2 ^ 63))")],
         test=(C_TESTS_FLT, "nan_bytes")),
    dict(id="flt-encode-width",
         what="encode: a double is stored as 4 bytes",
         file=C_MEM,
         hunks=[("  | .flt .f64, .f64 b => some ((bytesOfInt 8 b.toNat).map .int)",
                 "  | .flt .f64, .f64 b => some ((bytesOfInt 4 b.toNat).map .int)")],
         test=(C_TESTS_FLT, "nan_bytes")),
    dict(id="flt-init-width",
         what="initItemBytes: a double initialiser has 4 bytes",
         file=C_PROG,
         hunks=[("  | .float64 bits => some ((bytesOfInt 8 bits.toNat).map .int)",
                 "  | .float64 bits => some ((bytesOfInt 4 bits.toNat).map .int)")],
         test=(C_TESTS_FLT, "init_double_bytes")),
    dict(id="flt-const-fmt",
         what="Red.floatConst: a constant's format need not be its type's",
         file=C_EXPR,
         hunks=[("ty.ty = .float fk → fltFmt X.L.target fk = some f →\n      fltConst f n = some v →",
                 "ty.ty = .float fk → True →\n      fltConst f n = some v →")],
         test=(C_TESTS_FLT, "floatConst_double")),
    dict(id="flt-arith-conflict",
         what="Red.farith: unsequenced conflicting operands of floating arithmetic are defined",
         file=C_EXPR,
         hunks=[("arithFltOf X.L.target k = some f → NoConflict [f₁, f₂] →\n      FltArith",
                 "arithFltOf X.L.target k = some f → True →\n      FltArith")],
         test=(C_TESTS_FLT, "farith_conflict_ub")),
    dict(id="flt-cmp-conflict",
         what="Red.cmpFlt: unsequenced conflicting operands of a floating comparison are defined",
         file=C_EXPR,
         hunks=[("cmpFltOf X.L.target k = some f → NoConflict [f₁, f₂] →", "cmpFltOf X.L.target k = some f → True →")],
         test=(C_TESTS_FLT, "cmpFlt_conflict_ub")),
    dict(id="flt-decode-canon",
         what="Decode.flt: a double's NaN is read back canonical (its sign and payload dropped)",
         file=C_MEM,
         hunks=[("      Decode m (.flt f) bs m' (fltOfBytes f ints)",
                 "      Decode m (.flt f) bs m' (fltOfBytes f (ints.take 6 ++ [0, 0x7F]))")],
         test=(C_TESTS_FLT, "decode_nan")),
    dict(id="flt-vol-bits",
         what="VolAbi.f64: a volatile double's event value is not its bit pattern",
         file=C_VAL,
         hunks=[("VolAbi T m (.float k) (.f64 b) m (.mk 64 b)", "VolAbi T m (.float k) (.f64 b) m (.mk 64 0)")],
         test=(C_TESTS_FLT, "vol_double_bits")),
    dict(id="flt-isflt-double",
         what="noAbiTy: a double has no ABI value (a call passing one is outside the domain)",
         file=C_FLOAT,
         hunks=[("  | .float k => (abiFmt T k).isNone", "  | .float k => k != .float")],
         test=(C_TESTS_FLT, "noAbiTy_cases")),
    dict(id="flt-f32-arith-ref",
         what="FltArith.f32: a float operation has only the reference result (no NaN of either sign)",
         file=C_FLOAT,
         hunks=[("fltBinOp o = some op → X86Float.C.Single.BinPermitted op a b r →",
                 "fltBinOp o = some op → r = IEEEFloat.C.BinOp.ref IEEEFloat.Format.binary32 op a b →")],
         test=(C_TESTS_FLT, "zero_div_zero_float")),
    dict(id="flt-cmp-eq",
         what="fltCmp: float == is never true",
         file=C_FLOAT,
         hunks=[("    | .eq => X86Float.C.Single.eq a b", "    | .eq => false")],
         test=(C_TESTS_FLT, "cmpFlt_float_eq")),
    dict(id="flt-fltout-args",
         what="FltCallOut: a call to the environment with a long double argument is undefined, not outside the domain",
         file=C_STEP,
         hunks=[("((∃ x ∈ args.toList, noAbiTy L.target x.ty.ty = true) ∨ noAbiTy L.target fty.ret.ty = true)",
                 "(False ∨ noAbiTy L.target fty.ret.ty = true)")],
         test=(C_TESTS_FLT, "fltCallOut_ext_arg")),
    dict(id="flt-fltout-ret",
         what="FltCallOut: a call to the environment with a long double result is undefined, not outside the domain",
         file=C_STEP,
         hunks=[("((∃ x ∈ args.toList, noAbiTy L.target x.ty.ty = true) ∨ noAbiTy L.target fty.ret.ty = true)",
                 "((∃ x ∈ args.toList, noAbiTy L.target x.ty.ty = true) ∨ False)")],
         test=(C_TESTS_FLT, "fltCallOut_ext_ret")),
    dict(id="flt-fltout-ext",
         what="FltCallOut: the external-block check dropped, so a long double call to a unit's function is outside the domain too",
         file=C_STEP,
         hunks=[("    ∃ sym t knr, blk.kind = .function none sym ∧", "    ∃ sym t knr, True ∧")],
         test=(C_TESTS_FLT, "not_fltCallOut_unit")),
    dict(id="flt-fltout-extok",
         what="FltCallOut: a call to the environment through an incompatible type is outside the domain, not undefined",
         file=C_STEP,
         hunks=[("      ExtCallOK L E m u₀ sym fty (args.toList.map (·.ty.ty)) vs t knr ∧ (E.contract sym).pre log vs m.envView ∧",
                 "      (t : FunType) = t ∧ (knr : Bool) = knr ∧ (E.contract sym).pre log vs m.envView ∧")],
         test=(C_TESTS_FLT, "not_fltCallOut_ext_incompat")),
    dict(id="flt-fltout-pre",
         what="FltCallOut: a call to the environment whose precondition fails is outside the domain, not undefined",
         file=C_STEP,
         hunks=[("      ExtCallOK L E m u₀ sym fty (args.toList.map (·.ty.ty)) vs t knr ∧ (E.contract sym).pre log vs m.envView ∧",
                 "      ExtCallOK L E m u₀ sym fty (args.toList.map (·.ty.ty)) vs t knr ∧ True ∧")],
         test=(C_TESTS_FLT, "not_fltCallOut_ext_pre")),
    dict(id="flt-fltout-pass",
         what="FltCallOut: a floating call with an indeterminate argument is outside the domain, not undefined",
         file=C_STEP,
         hunks=[("    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, Passable m v ∧ v ≠ .void) ∧",
                 "    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, True ∧ v ≠ .void) ∧")],
         test=(C_TESTS_FLT, "not_fltCallOut_indet")),
    dict(id="flt-fltout-void",
         what="FltCallOut: a floating call with a missing return value as an argument is outside the domain, not undefined",
         file=C_STEP,
         hunks=[("    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, Passable m v ∧ v ≠ .void) ∧",
                 "    m.blocks b = some blk ∧ blk.alive = true ∧ (∀ v ∈ vs, Passable m v ∧ True) ∧")],
         test=(C_TESTS_FLT, "not_fltCallOut_void")),
    dict(id="flt-fltout-nc",
         what="FltCallOut: a floating call with conflicting operands is outside the domain, not undefined",
         file=C_STEP,
         hunks=[("valsOf kids = some (.ptr p :: vs, fps) ∧ NoConflict fps ∧ m.norm p = .blk b 0 ∧",
                 "valsOf kids = some (.ptr p :: vs, fps) ∧ True ∧ m.norm p = .blk b 0 ∧")],
         test=(C_TESTS_FLT, "not_fltCallOut_conflict")),
    dict(id="flt-fneg-fmt",
         what="Red.fneg: unary minus always negates in binary64",
         file=C_EXPR,
         hunks=[("arithFltOf X.L.target k = some f → fltNeg f a = some r →", "arithFltOf X.L.target k = some f → fltNeg .f64 a = some r →")],
         test=(C_TESTS_FLT, "fneg_zero")),
    dict(id="flt-decode-off",
         what="Decode.flt: a double load has no decoding (so it is undefined)",
         file=C_MEM,
         hunks=[("  | flt {f bs m' ints} : ExposeFrags m bs m' → intBytes m' bs = some ints →",
                 "  | flt {f bs m' ints} : False → ExposeFrags m bs m' → intBytes m' bs = some ints →")],
         test=(C_TESTS_FLT, "nan_round_trip")),
    dict(id="flt-callin-bad",
         what="EnvViolation.callIn: arguments a function with a floating parameter cannot read are the environment's violation",
         file=C_STEP,
         hunks=[("          ¬ ArgsReadable L.target m₁ (body.params.toList.map (·.incoming.ty)) args)",
                 "          ¬ ∃ m₂ vs, OfAbiList L.target m₁ (body.params.toList.map (·.incoming.ty)) args m₂ vs)")],
         test=(C_TESTS_FLT, "callIn_flt_not_bad")),
    dict(id="flt-readable-flt",
         what="ArgsReadable: a long double argument must be read too",
         file=C_STEP,
         hunks=[("    if noAbiTy T t then ArgsReadable T m ts as else", "    if False then ArgsReadable T m ts as else")],
         test=(C_TESTS_FLT, "callIn_flt_readable")),
    dict(id="flt-readable-len",
         what="ArgsReadable: the number of arguments is not checked",
         file=C_STEP,
         hunks=[("  | _, _, _ => False\n\n/-- The environment broke its contract", "  | _, _, _ => True\n\n/-- The environment broke its contract")],
         test=(C_TESTS_FLT, "callIn_flt_readable")),
    dict(id="flt-callub-out",
         what="Step.callUB: a call outside the domain (FltCallOut) is undefined",
         file=C_STEP,
         hunks=[("      ¬ FltCallOut L E log a.unit m args fty kids →", "      True →")],
         test=(C_TESTS_FLT, "fltCallOut_no_ub")),
    dict(id="flt-ext-ret",
         what="CallStep.external: a call to the environment with a long double result is made (and its return blamed on the environment)",
         file=C_STEP,
         hunks=[("vs t knr → noAbiTy L.target fty.ret.ty = false →", "vs t knr → True →")],
         test=(C_TESTS_FLT, "external_flt_no_call")),
    dict(id="flt-initzero-width",
         what="Step.initZeroVol: the width of the zero write is abiWidth's, none for a double",
         file=C_STEP,
         hunks=[("      (scalarSize L.target sty.ty).map (8 * ·) = some w →", "      abiWidth L.target sty.ty = some w →")],
         test=(C_TESTS_FLT, "initZeroVol_double")),
    dict(id="flt-retoutub",
         what="Step.retOutUB: returning a long double to the environment is undefined, not outside the domain",
         file=C_STEP,
         hunks=[("      (noAbiTy L.target a.fn.type.ret.ty = false ∨ ¬ Passable m v) →", "      (True ∨ ¬ Passable m v) →")],
         test=(C_TESTS_FLT, "retOut_flt_no_ub")),
    dict(id="flt-retoutub-indet",
         what="Step.retOutUB: returning an indeterminate long double to the environment is outside the domain, not undefined",
         file=C_STEP,
         hunks=[("      (noAbiTy L.target a.fn.type.ret.ty = false ∨ ¬ Passable m v) →",
                 "      (noAbiTy L.target a.fn.type.ret.ty = false ∨ False) →")],
         test=(C_TESTS_FLT, "retOutUB_indet")),
    dict(id="flt-mul-add",
         what="fltBinOp: floating * is addition",
         file=C_FLOAT,
         hunks=[("  | .mul => some .mul", "  | .mul => some .add")],
         test=(C_TESTS_FLT, "farith_float_mul")),
    dict(id="flt-slice-rem",
         what="NodeInSlice: a floating % is a node of the slice (so undefined, not a constraint violation)",
         file=C_EXPR,
         hunks=[("((fltBinOp o).isSome ∧ (arithFltOf T k).isSome)", "(arithFltOf T k).isSome")],
         test=(C_TESTS_FLT, "slice_no_fmod")),
    dict(id="flt-fneg-kind",
         what="Red.fneg: unary minus negates in the operand's format, whatever the node's kind",
         file=C_EXPR,
         hunks=[("arithFltOf X.L.target k = some f → fltNeg f a = some r →", "True → fltNeg f a = some r →")],
         test=(C_TESTS_FLT, "fneg_mismatch")),
    dict(id="flt-promote-tag",
         what="Conv.fltToFlt: no default argument promotion of a float (so it is undefined)",
         file=C_VAL,
         hunks=[("(k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) → src = .float fk₁ →",
                 "(k = .usualArith ∨ k = .assign ∨ k = .cast) → src = .float fk₁ →")],
         test=(C_TESTS_FLT, "promote_float")),
    dict(id="flt-vol-f64-off",
         what="VolAbi.f64: a volatile double has no ABI value (so its accesses are undefined)",
         file=C_VAL,
         hunks=[("  | f64 {k b} : fltFmt T k = some .f64 → VolAbi", "  | f64 {k b} : False → fltFmt T k = some .f64 → VolAbi")],
         test=(VOL_TESTS, "vol_read_double")),
    # The floats slice, the C side of the ABI: SSE values at the boundary.
    dict(id="fcabi-toabi-f64-int",
         what="ToAbi.f64: a double crosses the boundary as an INTEGER value",
         file=C_VAL,
         hunks=[("ToAbi T m (.float k) (.f64 b) m (.sse 64 b)", "ToAbi T m (.float k) (.f64 b) m (.mk 64 b)")],
         test=(C_TESTS_FLT, "toAbi_flt")),
    dict(id="fcabi-toabi-f32-bits",
         what="ToAbi.f32: a float's sign bit is dropped",
         file=C_VAL,
         hunks=[("ToAbi T m (.float k) (.f32 b) m (.sse 32 b)", "ToAbi T m (.float k) (.f32 b) m (.sse 32 (b &&& 0x7FFFFFFF))")],
         test=(C_TESTS_FLT, "toAbi_flt")),
    dict(id="fcabi-ofabi-f64-int",
         what="OfAbi.f64: a double is read from an INTEGER value",
         file=C_VAL,
         hunks=[("OfAbi T m (.float k) (.sse 64 b) m (.f64 b)", "OfAbi T m (.float k) (.mk 64 b) m (.f64 b)")],
         test=(C_TESTS_FLT, "ofAbi_flt")),
    dict(id="fcabi-ofabi-f32-fmt",
         what="OfAbi.f32: any floating type reads 32 SSE bits",
         file=C_VAL,
         hunks=[("  | f32 {k} {b : BitVec 32} : abiFmt T k = some .f32 →", "  | f32 {k} {b : BitVec 32} : True →")],
         test=(C_TESTS_FLT, "ofAbi_class_mismatch")),
    dict(id="fcabi-missingflt",
         what="ToAbiRet: a double function that fell off its end returns nothing to the environment",
         file=C_STEP,
         hunks=[("""  /-- As `missing`, for a `float` or `double` function: any bits of the
  SSE class. -/
  | missingFlt {m k f} {a : BitVec (8 * f.bytes)} : abiFmt L.target k = some f →
      ToAbiRet m (.float k) .void m (some (.sse (8 * f.bytes) a))
""", "")],
         test=(C_TESTS_FLT, "toAbiRet_missing_dbl")),
    dict(id="fcabi-readable-flt",
         what="ArgsReadable: no floating argument is readable (every float or double callback is the environment's violation)",
         file=C_STEP,
         hunks=[("    if noAbiTy T t then ArgsReadable T m ts as else ∃ m₁ v, OfAbi T m t a m₁ v ∧ ArgsReadable T m₁ ts as",
                 "    if noAbiTy T t then ArgsReadable T m ts as else if isFltTy t then False else ∃ m₁ v, OfAbi T m t a m₁ v ∧ ArgsReadable T m₁ ts as")],
         test=(C_TESTS_FLT, "callIn_dbl_readable")),
    dict(id="fcabi-missingflt-f64",
         what="ToAbiRet.missingFlt: only a double function that fell off its end returns SSE bits",
         file=C_STEP,
         hunks=[("  | missingFlt {m k f} {a : BitVec (8 * f.bytes)} : abiFmt L.target k = some f →\n",
                 "  | missingFlt {m k f} {a : BitVec (8 * f.bytes)} : abiFmt L.target k = some f → f = .f64 →\n")],
         test=(C_TESTS_FLT, "toAbiRet_missing_dbl")),
    # Codex round 3 on PR #177.
    dict(id="fcabi-toabi-f32-fmt",
         what="ToAbi.f32: a float value is passed as a value of any floating type",
         file=C_VAL,
         hunks=[("  | f32 {k b} : abiFmt T k = some .f32 → ToAbi", "  | f32 {k b} : True → ToAbi")],
         test=(C_TESTS_FLT, "toAbi_flt_width")),
    # Floats: the relational entry conversion of K&R float parameters.
    dict(id="fknr-consflt-unconverted",
         what="BindParams.consFlt: a K&R float parameter stores its promoted double argument unconverted",
         file=C_STEP,
         hunks=[("        v' (m.alloc n p.var.align (localKind p.var.type)).2 0 m₂ →",
                 "        v (m.alloc n p.var.align (localKind p.var.type)).2 0 m₂ →")],
         test=(C_TESTS_FLT, "bindParams_knr_float")),
    dict(id="fknr-consflt-any",
         what="BindParams.consFlt: a K&R float parameter holds any value, not a permitted rounding of its argument",
         file=C_STEP,
         hunks=[("      fltFmt L.target fk₁ = some f₁ → fltFmt L.target fk₂ = some f₂ → FltConv f₁ f₂ v v' →",
                 "      fltFmt L.target fk₁ = some f₁ → fltFmt L.target fk₂ = some f₂ → True →")],
         test=(C_TESTS_FLT, "bindParams_knr_float")),
    dict(id="fknr-consflt-never",
         what="BindParams.consFlt: never applies (only between equal floating types), so a K&R float parameter cannot be bound",
         file=C_STEP,
         hunks=[("      p.incoming.ty = .float fk₁ → p.var.type.ty = .float fk₂ → fk₁ ≠ fk₂ →",
                 "      p.incoming.ty = .float fk₁ → p.var.type.ty = .float fk₂ → fk₁ = fk₂ →")],
         test=("VerifiedCC/C/SemTestsVolatile.lean", "knr_float_bind_of")),
    dict(id="fknr-callinub-always",
         what="Step.callInUB: every callback is undefined, a placeable one included",
         file=C_STEP,
         hunks=[("      (¬ ∃ a' m₃ bs, BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs) →\n",
                 "      True →\n")],
         test=("VerifiedCC/C/SemTestsVolatile.lean", "knr_float_callIn_linked_no_ub")),
]

C_VOLRMW = "VerifiedCCSpec/C/VolRMW.lean"
C_TESTS_RMW = "VerifiedCC/C/SemTestsVolRMW.lean"
MUTATIONS += [
    dict(id="me-emitcons-silent",
         what="Step.emitCons: a pending event is dropped (the drain step is silent)",
         file=C_STEP,
         hunks=[("  | emitCons {ev evs s} : Step (.emit (ev :: evs) s) (some ev) (.emit evs s)",
                 "  | emitCons {ev evs s} : Step (.emit (ev :: evs) s) none (.emit evs s)")],
         test=(C_TESTS_RMW, "emit_cons_only")),
    dict(id="me-emitnil-resume",
         what="Step.emitNil: the drain does not resume the state the step reached",
         file=C_STEP,
         hunks=[("  | emitNil {s} : Step (.emit [] s) none s", "  | emitNil {s} : Step (.emit [] s) none .wrong")],
         test=(C_TESTS_RMW, "emit_nil_only")),
    dict(id="me-volrmw-order",
         what="Step.volRMW: the pending events are in reverse order (the write before the read)",
         file=C_STEP,
         hunks=[("      Step (.expr e c k a stk m) none (.emit evs (.expr e' c k a (evs.foldl recordEv stk) m'))",
                 "      Step (.expr e c k a stk m) none (.emit evs.reverse (.expr e' c k a (evs.foldl recordEv stk) m'))")],
         test=(C_TESTS_RMW, "vol_add_step_trace")),
    dict(id="me-volrmwub-noread",
         what="Step.volRMWUB: undefined before the read's event",
         file=C_STEP,
         hunks=[("      Step (.expr e c k a stk m) none (.emit evs .wrong)", "      Step (.expr e c k a stk m) none .wrong")],
         test=(C_TESTS_RMW, "vol_add_overflow_step")),
    dict(id="me-readevs-empty",
         what="VolRMWReadEvs: an undefined read-modify-write may make no event although its read can be made",
         file=C_VOLRMW,
         hunks=[("  (∃ ev, VolRMWRead T r m ev ∧ evs = [ev]) ∨ ((¬ ∃ ev, VolRMWRead T r m ev) ∧ evs = [])",
                 "  (∃ ev, VolRMWRead T r m ev ∧ evs = [ev]) ∨ evs = []")],
         test=(C_TESTS_RMW, "vol_add_overflow_has_read")),
    dict(id="me-rmw-compound-order",
         what="VolRMW.compound: the write's event before the read's",
         file=C_VOLRMW,
         hunks=[("      VolRMW T (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m\n"
                 "        [.vol false (base + off) av₁, .vol true (base + off) av₂]",
                 "      VolRMW T (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m\n"
                 "        [.vol true (base + off) av₂, .vol false (base + off) av₁]")],
         test=(C_TESTS_RMW, "vol_add_events")),
    dict(id="me-rmw-incdec-post",
         what="VolRMW.incDec: a postfix operator's value is the new value",
         file=C_VOLRMW,
         hunks=[("        (.val (.int (if pre then convInt T kl r else x))", "        (.val (.int (convInt T kl r))")],
         test=(C_TESTS_RMW, "vol_postinc_events")),
    dict(id="me-rmw-ptrincdec-post",
         what="VolRMW.ptrIncDec: a postfix operator's value is the new pointer",
         file=C_VOLRMW,
         hunks=[("        (.val (.ptr (if pre then q' else q)) (fp ++", "        (.val (.ptr q') (fp ++")],
         test=(C_TESTS_RMW, "vol_ptr_postinc_events")),
    dict(id="me-rmw-ptrcompound-value",
         what="VolRMW.ptrCompound: the value is the pointer read, not the one stored",
         file=C_VOLRMW,
         hunks=[("        (.val (.ptr q') (f₁ ++ f₂ ++ [⟨false, b, off, 8, false, false, .plain⟩, ⟨true, b, off, 8, false, false, .plain⟩])) m₅",
                 "        (.val (.ptr q) (f₁ ++ f₂ ++ [⟨false, b, off, 8, false, false, .plain⟩, ⟨true, b, off, 8, false, false, .plain⟩])) m₅")],
         test=(C_TESTS_RMW, "vol_ptr_add_events")),
    dict(id="me-redex-int-rhs",
         what="VolRMWRedex: only an integer right operand (an indeterminate one is stuck, not undefined)",
         file=C_VOLRMW,
         hunks=[("  | .op (.compoundAssign _ k l _ ct _ _ _) _ [.loc _ _, .val _ _]",
                 "  | .op (.compoundAssign _ k l _ ct _ _ _) _ [.loc _ _, .val (.int _) _]")],
         test=(C_TESTS_RMW, "vol_add_indet_ub")),
    dict(id="me-volrmw-readconflict",
         what="Step.volRMW: the write is made although the read conflicts",
         file=C_STEP,
         hunks=[("      VolRMW L.target r m evs r' m' → ¬ ExprConflict eR →\n",
                 "      VolRMW L.target r m evs r' m' → True →\n")],
         test=(C_TESTS_RMW, "vol_rmw_read_conflict_no_write")),
    dict(id="me-readconflict-write",
         what="Step.volRMWReadConflictUB: the write's event is made too",
         file=C_STEP,
         hunks=[("      Step (.expr e c k a stk m) none (.emit (evs.take 1) .wrong)",
                 "      Step (.expr e c k a stk m) none (.emit evs .wrong)")],
         test=(C_TESTS_RMW, "vol_rmw_read_conflict_ub")),
    dict(id="me-plug2-position",
         what="Plug2.kid: the second replacement is not made at the position of the first",
         file=C_VOLRMW,
         hunks=[("      Plug2 (.op n ty kids) r a (.op n ty (kids.set i ka)) b (.op n ty (kids.set i kb))",
                 "      Plug2 (.op n ty kids) r a (.op n ty (kids.set i ka)) b (.op n ty kids)")],
         test=(C_TESTS_RMW, "vol_rmw_conflict_at_position")),
]

# Milestone 4, the complex types in the C semantics: one mutation per rule
# (docs/C-SEMANTICS.md, *Complex types*).
C_CPLX = "VerifiedCCSpec/C/Complex.lean"
C_TESTS_CX = "VerifiedCC/C/SemTestsComplex.lean"
MUTATIONS += [
    dict(id="cx-neg-im",
         what="cplxNeg: the imaginary part of a double _Complex is not negated",
         file=C_CPLX,
         hunks=[("some (.c64 (X86Float.C.Double.neg a) (X86Float.C.Double.neg b))",
                 "some (.c64 (X86Float.C.Double.neg a) b)")],
         test=(C_TESTS_CX, "neg")),
    dict(id="cx-truth-and",
         what="cplxTruth: a double _Complex is true only when both parts are nonzero",
         file=C_CPLX,
         hunks=[("X86Float.C.Double.ne a 0 || X86Float.C.Double.ne b 0", "X86Float.C.Double.ne a 0 && X86Float.C.Double.ne b 0")],
         test=(C_TESTS_CX, "truth_values")),
    dict(id="cx-eq-or",
         what="cplxEq: two complex values are equal when either part is",
         file=C_CPLX,
         hunks=[("| some e₁, some e₂ => some (e₁ && e₂)", "| some e₁, some e₂ => some (e₁ || e₂)")],
         test=(C_TESTS_CX, "eq_values")),
    dict(id="cx-im-part",
         what="cplxIm: __imag__ of a double _Complex is its real part",
         file=C_CPLX,
         hunks=[("  | .c64 _ b => some (.f64 b)\n", "  | .c64 b _ => some (.f64 b)\n")],
         test=(C_TESTS_CX, "parts")),
    dict(id="cx-ofparts-order",
         what="cplxOfParts: __builtin_complex(x, y) of doubles is y + xi",
         file=C_CPLX,
         hunks=[("  | .f64 a, .f64 b => some (.c64 a b)\n", "  | .f64 a, .f64 b => some (.c64 b a)\n")],
         test=(C_TESTS_CX, "ofParts")),
    dict(id="cx-const-im",
         what="cplxConst: a complex constant's imaginary part is its real part",
         file=C_CPLX,
         hunks=[("  | some a, some b => cplxOfParts a b\n", "  | some a, some b => cplxOfParts a a\n")],
         test=(C_TESTS_CX, "constant")),
    dict(id="cx-mul-box",
         what="cmul: the recovery does not box an infinite first factor",
         file=C_CPLX,
         hunks=[("if r1 then (box f a, box f b, zeroNaN f c, zeroNaN f d)", "if r1 then (a, b, zeroNaN f c, zeroNaN f d)")],
         test=(C_TESTS_CX, "muldiv")),
    dict(id="cx-mul-r3",
         what="cmul: no recovery of an overflowed product",
         file=C_CPLX,
         hunks=[("  let r3 := !r1 && !r2 && (ac.isInf || bd.isInf || ad.isInf || bc.isInf)\n", "  let r3 := false\n")],
         test=(C_TESTS_CX, "muldiv")),
    dict(id="cx-mul-sub",
         what="cmul: the real part is ac + bd",
         file=C_CPLX,
         hunks=[("  let x ← op f .sub ac bd\n", "  let x ← op f .add ac bd\n")],
         test=(C_TESTS_CX, "muldiv")),
    dict(id="cx-recover-zero-sign",
         what="cdivRecover: a nonzero over zero is +inf times the dividend, whatever the sign of the zero",
         file=C_CPLX,
         hunks=[("    let i := csign f f.inf c\n", "    let i := f.inf\n")],
         test=(C_TESTS_CX, "differential")),
    dict(id="cx-recover-inf",
         what="cdivRecover: an infinite dividend's real part is inf (ac - bd)",
         file=C_CPLX,
         hunks=[("let re ← op f .mul f.inf (← op f .add (← op f .mul a c) (← op f .mul b d))",
                 "let re ← op f .mul f.inf (← op f .sub (← op f .mul a c) (← op f .mul b d))")],
         test=(C_TESTS_CX, "differential")),
    dict(id="cx-recover-fin",
         what="cdivRecover: a finite dividend over an infinite divisor has real part 1 (ac + bd)",
         file=C_CPLX,
         hunks=[("let re ← op f .mul f.zero (", "let re ← op f .mul f.one (")],
         test=(C_TESTS_CX, "differential")),
    dict(id="cx-div32-den",
         what="cdiv32: the denominator is c^2 - d^2",
         file=C_CPLX,
         hunks=[("let den ← op .f64 .add (← m c' c') (← m d' d')", "let den ← op .f64 .sub (← m c' c') (← m d' d')")],
         test=(C_TESTS_CX, "muldiv")),
    dict(id="cx-div64-halve",
         what="cdiv64: no halving of a divisor at the top of the range",
         file=C_CPLX,
         hunks=[("    if cge f e dBig then cscale dHalf a b c d\n", "    if false then cscale dHalf a b c d\n")],
         test=(C_TESTS_CX, "muldiv")),
    dict(id="cx-div64-up",
         what="cdiv64: no scaling up of small operands",
         file=C_CPLX,
         hunks=[("(clt f e dBigDivS && (tiny a b || tiny b a)) then cscale dScaleUp a b c d", "(clt f e dBigDivS && (tiny a b || tiny b a)) then pure (a, b, c, d)")],
         test=(C_TESTS_CX, "differential")),
    dict(id="cx-div64-alt",
         what="cdiv64: no alternative formula when the ratio is below DBL_MIN (|c| < |d|)",
         file=C_CPLX,
         hunks=[("      if clt f dMin (cabs f r) then\n        pure (← dv (← ma a r b) den",
                 "      if true then\n        pure (← dv (← ma a r b) den")],
         test=(C_TESTS_CX, "differential")),
    dict(id="cx-div64-larger",
         what="cdiv64: the scaling is by max(|c|, |d|), ignoring a NaN c, not by the branch's larger part",
         file=C_CPLX,
         hunks=[("  let e := cabs f (if clt f (cabs f c) (cabs f d) then d else c)\n",
                 "  let e := cabs f (if c.isNaN || clt f (cabs f c) (cabs f d) then d else c)\n")],
         test=(C_TESTS_CX, "gcc_boundaries")),
    dict(id="cx-div64-tiny",
         what="cdiv64: small operands are scaled up without a dividend part below DBL_MIN",
         file=C_CPLX,
         hunks=[("  let tiny (p q : f.Bits) : Bool := clt f (cabs f p) dMin && clt f (cabs f q) dBigDivS\n",
                 "  let tiny (p q : f.Bits) : Bool := clt f (cabs f p) dBigDivS && clt f (cabs f q) dBigDivS\n")],
         test=(C_TESTS_CX, "gcc_boundaries")),
    dict(id="cx-div64-min-eq",
         what="cdiv64: a ratio of magnitude exactly DBL_MIN takes Smith's ordinary formula (|c| < |d|)",
         file=C_CPLX,
         hunks=[("      if clt f dMin (cabs f r) then\n        pure (← dv (← ma a r b) den",
                 "      if cge f (cabs f r) dMin then\n        pure (← dv (← ma a r b) den")],
         test=(C_TESTS_CX, "gcc_boundaries")),
    dict(id="cx-div64-min-eq2",
         what="cdiv64: a ratio of magnitude exactly DBL_MIN takes Smith's ordinary formula (|c| >= |d|)",
         file=C_CPLX,
         hunks=[("      if clt f dMin (cabs f r) then\n        pure (← dv (← ma b r a) den",
                 "      if cge f (cabs f r) dMin then\n        pure (← dv (← ma b r a) den")],
         test=(C_TESTS_CX, "gcc_boundaries")),
    dict(id="cx-cc-sub-re",
         what="cplxArithComp: (a + bi) - (c + di) adds the real parts",
         file=C_CPLX,
         hunks=[("  | .sub, .cx a b, .cx c d => some do return (← op f .sub a c, ← op f .sub b d)",
                 "  | .sub, .cx a b, .cx c d => some do return (← op f .add a c, ← op f .sub b d)")],
         test=(C_TESTS_CX, "sub_copy_table")),
    dict(id="cx-cc-sub-im",
         what="cplxArithComp: (a + bi) - (c + di) adds the imaginary parts",
         file=C_CPLX,
         hunks=[("  | .sub, .cx a b, .cx c d => some do return (← op f .sub a c, ← op f .sub b d)",
                 "  | .sub, .cx a b, .cx c d => some do return (← op f .sub a c, ← op f .add b d)")],
         test=(C_TESTS_CX, "sub_copy_table")),
    dict(id="cx-mixed-sub-im",
         what="cplxArithComp: x - (a + bi) for a real x has imaginary part b",
         file=C_CPLX,
         hunks=[("  | .sub, .re x, .cx a b => some do return (← op f .sub x a, cneg f b)",
                 "  | .sub, .re x, .cx a b => some do return (← op f .sub x a, b)")],
         test=(C_TESTS_CX, "mixed_table")),
    dict(id="cx-mixed-add-im",
         what="cplxArithComp: x + (a + bi) for a real x adds +0 to the imaginary part (x as x + 0i)",
         file=C_CPLX,
         hunks=[("  | .add, .re x, .cx a b => some do return (← op f .add x a, b)",
                 "  | .add, .re x, .cx a b => some do return (← op f .add x a, ← op f .add f.zero b)")],
         test=(C_TESTS_CX, "mixed_table")),
    dict(id="cx-mixed-rdiv",
         what="cplxArithComp: x / (c + di) for a real x is x/c + (x/d)i",
         file=C_CPLX,
         hunks=[("  | .div, .re x, .cx c d => some (cdiv f x f.zero c d)",
                 "  | .div, .re x, .cx c d => some do return (← op f .div x c, ← op f .div x d)")],
         test=(C_TESTS_CX, "mixed_table")),
    dict(id="cx-operand-real",
         what="COperand.of: a real operand takes part as a complex value with a zero imaginary part",
         file=C_CPLX,
         hunks=[("  | none, some x => some (.re x)", "  | none, some x => some (.cx x f.zero)")],
         test=(C_TESTS_CX, "mixed_table")),
    dict(id="cx-results-bin",
         what="FComp.Results: an operation may give any result",
         file=C_CPLX,
         hunks=[("∃ x, IEEEFloat.C.BinOp.Permitted (f := f.format) o a b x ∧ (k x).Results r", "∃ x, True ∧ (k x).Results r")],
         test=(C_TESTS_CX, "results_nan")),
    dict(id="cx-results-widen",
         what="FComp.Results: a widening may give any result",
         file=C_CPLX,
         hunks=[("∃ x, IEEEFloat.C.ConvertPermitted .binary32 .binary64 a x ∧ (k x).Results r", "∃ x, True ∧ (k x).Results r")],
         test=(C_TESTS_CX, "results_widen")),
    dict(id="cx-results-narrow",
         what="FComp.Results: a narrowing may give any result",
         file=C_CPLX,
         hunks=[("∃ x, IEEEFloat.C.ConvertPermitted .binary64 .binary32 a x ∧ (k x).Results r", "∃ x, True ∧ (k x).Results r")],
         test=(C_TESTS_CX, "results_narrow")),
    dict(id="cx-initvol-indet",
         what="Step.initVolCplxUB: initialising a volatile complex object with an indeterminate value is not undefined",
         file=C_STEP,
         hunks=[("      ty.quals.volatile = true → IsCplx L.target ty.ty → v.Indet →\n", "      ty.quals.volatile = true → IsCplx L.target ty.ty → False →\n")],
         test=(C_TESTS_CX, "vol_cplx_init_indet_ub")),
    dict(id="cx-arith-parts",
         what="CplxArith: the result's parts are the computation's in reverse order",
         file=C_CPLX,
         hunks=[("c.Results p ∧ r = f.cplx p.1 p.2", "c.Results p ∧ r = f.cplx p.2 p.1")],
         test=(C_TESTS_CX, "carith_add_only")),
    dict(id="cx-encode-order",
         what="Mem.encode: a double _Complex is stored imaginary part first",
         file=C_MEM,
         hunks=[("  | .cplx .f64, .c64 a b => some ((bytesOfInt 8 a.toNat ++ bytesOfInt 8 b.toNat).map .int)",
                 "  | .cplx .f64, .c64 a b => some ((bytesOfInt 8 b.toNat ++ bytesOfInt 8 a.toNat).map .int)")],
         test=(C_TESTS_CX, "encode_parts")),
    dict(id="cx-decode-order",
         what="cplxOfBytes: a double _Complex is read imaginary part first",
         file=C_MEM,
         hunks=[(".c64 (BitVec.ofNat 64 (natOfBytes (bs.take 8))) (BitVec.ofNat 64 (natOfBytes (bs.drop 8)))",
                 ".c64 (BitVec.ofNat 64 (natOfBytes (bs.drop 8))) (BitVec.ofNat 64 (natOfBytes (bs.take 8)))")],
         test=(C_TESTS_CX, "decode_parts")),
    dict(id="cx-decode-rule",
         what="Decode.cplx: the bytes of a complex value read as an indeterminate value",
         file=C_MEM,
         hunks=[("      Decode m (.cplx f) bs m' (cplxOfBytes f ints)", "      Decode m (.cplx f) bs m' .undef")],
         test=(C_TESTS_CX, "decode_parts")),
    dict(id="cx-chunk-size",
         what="Chunk.size: a complex chunk has the size of one part",
         file=C_MEM,
         hunks=[("  | .cplx f => 2 * f.bytes\n", "  | .cplx f => f.bytes\n")],
         test=(C_TESTS_CX, "layout")),
    dict(id="cx-size",
         what="scalarSize: a complex type has the size of its real type",
         file=C_VAL,
         hunks=[("  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).size", "  | .complex k => (cplxFmt T k).map fun _ => (T.floatLayout k).size")],
         test=(C_TESTS_CX, "layout")),
    dict(id="cx-align",
         what="scalarAlign: a complex type has twice its real type's alignment",
         file=C_VAL,
         hunks=[("  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).align", "  | .complex k => (cplxFmt T k).map fun _ => (T.complexLayout k).size")],
         test=(C_TESTS_CX, "layout")),
    dict(id="cx-chunkof",
         what="chunkOf: a complex type is accessed as one real part",
         file=C_VAL,
         hunks=[("  | .complex k => (cplxFmt T k).map .cplx", "  | .complex k => (cplxFmt T k).map .flt")],
         test=(C_TESTS_CX, "layout")),
    dict(id="cx-compat",
         what="tyCompat: all complex types are compatible",
         file=C_VAL,
         hunks=[("  | .complex a, .complex b => a == b\n  | .pointer a, .pointer b => qtCompat a b",
                 "  | .complex _, .complex _ => true\n  | .pointer a, .pointer b => qtCompat a b")],
         test=(C_TESTS_CX, "compat")),
    dict(id="cx-truth",
         what="truth: a complex value has no truth value",
         file=C_VAL,
         hunks=[("  | v@(.c32 _ _) | v@(.c64 _ _) => cplxTruth v\n", "")],
         test=(C_TESTS_CX, "truth_values")),
    dict(id="cx-int-imag",
         what="Conv.intToCplx: the imaginary part is the real part",
         file=C_VAL,
         hunks=[("intToFlt T k₁ f v = re →\n      cplxOfParts re (f.val f.zero) = some r", "intToFlt T k₁ f v = re →\n      cplxOfParts re re = some r")],
         test=(C_TESTS_CX, "int_to_cplx")),
    dict(id="cx-int-width",
         what="Conv.intToCplx: an __int128 converts through its low 64 bits",
         file=C_VAL,
         hunks=[("      T.intWidth k₁ ≤ 64 → dst = .complex fk → cplxFmt T fk = some f →", "      True → dst = .complex fk → cplxFmt T fk = some f →")],
         test=(C_TESTS_CX, "int128_toCplx_not_low64")),
    dict(id="cx-flt-imag",
         what="Conv.fltToCplx: the imaginary part is the real part",
         file=C_VAL,
         hunks=[("cplxOfParts re (f₂.val f₂.zero) = some r", "cplxOfParts re re = some r")],
         test=(C_TESTS_CX, "flt_to_cplx")),
    dict(id="cx-cplx-parts",
         what="Conv.cplxToCplx: the imaginary part is the converted real part",
         file=C_VAL,
         hunks=[("      cplxOfParts re' im' = some r → Conv T m k src dst v m r", "      cplxOfParts re' re' = some r → Conv T m k src dst v m r")],
         test=(C_TESTS_CX, "cplx_to_cplx")),
    dict(id="cx-toflt-kind",
         what="Conv.cplxToFlt: the usual arithmetic conversions may convert a complex operand to a real type",
         file=C_VAL,
         hunks=[("  | cplxToFlt {k src dst fk₁ fk₂ f₁ f₂ v re r} : (k = .assign ∨ k = .cast) →",
                 "  | cplxToFlt {k src dst fk₁ fk₂ f₁ f₂ v re r} : True →")],
         test=(C_TESTS_CX, "usualArith_keeps_domain")),
    dict(id="cx-toflt-part",
         what="Conv.cplxToFlt: the imaginary part is kept",
         file=C_VAL,
         hunks=[("      cplxRe v = some re → FltConv f₁ f₂ re r → Conv T m k src dst v m r", "      cplxIm v = some re → FltConv f₁ f₂ re r → Conv T m k src dst v m r")],
         test=(C_TESTS_CX, "cplx_to_real")),
    dict(id="cx-toint-bool",
         what="Conv.cplxToInt: a complex value converts to _Bool by truncating its real part",
         file=C_VAL,
         hunks=[("k₂ ≠ .bool → T.intWidth k₂ ≤ 64 → cplxRe v = some re →", "True → T.intWidth k₂ ≤ 64 → cplxRe v = some re →")],
         test=(C_TESTS_CX, "cplx_to_bool")),
    dict(id="cx-slice-promote",
         what="CplxConvInSlice: a complex value is promoted as a variadic argument",
         file=C_VAL,
         hunks=[("  ((k = .usualArith ∨ k = .assign ∨ k = .cast) ∧ (IsInt64 T src ∨ IsWideInt T src ∨ IsFlt T src ∨ IsCplx T src) ∧",
                 "  ((k = .usualArith ∨ k = .assign ∨ k = .cast ∨ k = .defaultArgPromotion) ∧ (IsInt64 T src ∨ IsWideInt T src ∨ IsFlt T src ∨ IsCplx T src) ∧")],
         test=(C_TESTS_CX, "slice_convs")),
    dict(id="cx-slice-wide-src",
         what="CplxConvInSlice: an integer of more than 64 bits has no conversion to a complex type",
         file=C_VAL,
         hunks=[("(IsInt64 T src ∨ IsWideInt T src ∨ IsFlt T src ∨ IsCplx T src)", "(IsInt64 T src ∨ IsFlt T src ∨ IsCplx T src)")],
         test=(C_TESTS_CX, "wide_cplx_inSlice")),
    dict(id="cx-slice-wide-dst",
         what="CplxConvInSlice: a complex value has no conversion to an integer of more than 64 bits",
         file=C_VAL,
         hunks=[("(IsFlt T dst ∨ (IsInt64 T dst ∧ dst ≠ .int .bool) ∨ IsWideInt T dst)",
                 "(IsFlt T dst ∨ (IsInt64 T dst ∧ dst ≠ .int .bool))")],
         test=(C_TESTS_CX, "wide_cplx_inSlice")),
    dict(id="cx-wide-imag",
         what="Conv.wideToCplx: the imaginary part is the real part, not +0",
         file=C_VAL,
         hunks=[("64 < T.intWidth k₁ → dst = .complex fk → cplxFmt T fk = some f → wideIntToFlt f v = re →\n      cplxOfParts re (f.val f.zero)",
                 "64 < T.intWidth k₁ → dst = .complex fk → cplxFmt T fk = some f → wideIntToFlt f v = re →\n      cplxOfParts re re")],
         test=(C_TESTS_CX, "wide_to_cplx")),
    dict(id="cx-towide-part",
         what="Conv.cplxToWide: the imaginary part is converted, not the real part",
         file=C_VAL,
         hunks=[("64 < T.intWidth k₂ → cplxRe v = some re →", "64 < T.intWidth k₂ → cplxIm v = some re →")],
         test=(C_TESTS_CX, "cplx_to_wide")),
    dict(id="cx-slice-bool",
         what="CplxConvInSlice: a truncating complex to _Bool conversion is in the slice",
         file=C_VAL,
         hunks=[("IsCplx T src ∧ (IsFlt T dst ∨ (IsInt64 T dst ∧ dst ≠ .int .bool) ∨ IsWideInt T dst)",
                 "IsCplx T src ∧ (IsFlt T dst ∨ IsInt64 T dst ∨ IsWideInt T dst)")],
         test=(C_TESTS_CX, "slice_convs")),
    dict(id="cx-scalar",
         what="IsScalar: a complex type is not a scalar type (no toBool conversion in the slice)",
         file=C_VAL,
         hunks=[("  | .complex k => (cplxFmt T k).isSome\n  | _ => False\n\n/-- The element type of an array", "  | _ => False\n\n/-- The element type of an array")],
         test=(C_TESTS_CX, "slice_convs")),
    dict(id="cx-const-fmt",
         what="Red.complexConst: the constant's patterns may be of either format",
         file=C_EXPR,
         hunks=[("      cplxConst f re im = some v → Red X", "      (cplxConst .f64 re im = some v ∨ cplxConst .f32 re im = some v) → Red X")],
         test=(C_TESTS_CX, "complexConst_double")),
    dict(id="cx-part-offset",
         what="Red.complexPartLoc: the imaginary part is at offset 0",
         file=C_EXPR,
         hunks=[("      m.PtrAdd (m.norm p) (if imag then f.bytes else 0) p' →", "      m.PtrAdd (m.norm p) (if imag then 0 else f.bytes) p' →")],
         test=(C_TESTS_CX, "complexPart_lvalue")),
    dict(id="cx-part-whole",
         what="Red.complexPartLoc: the operand need not designate a whole complex object",
         file=C_EXPR,
         hunks=[("      scalarSize X.L.target e.ty.ty = some sz → m.PtrAdd (m.norm p) sz q →", "      scalarSize X.L.target e.ty.ty = some sz → m.PtrAdd (m.norm p) 0 q →")],
         test=(C_TESTS_CX, "complexPart_small_ub")),
    dict(id="cx-partval",
         what="Red.complexPartVal: __imag__ of an rvalue is its real part",
         file=C_EXPR,
         hunks=[("(if imag then cplxIm v else cplxRe v) = some r", "(if imag then cplxRe v else cplxIm v) = some r")],
         test=(C_TESTS_CX, "complexPart_rvalue")),
    dict(id="cx-builtin-conflict",
         what="Red.builtinComplex: the operands may conflict",
         file=C_EXPR,
         hunks=[("NoConflict [f₁, f₂] → cplxOfParts x y = some r →", "True → cplxOfParts x y = some r →")],
         test=(C_TESTS_CX, "builtinComplex_conflict_ub")),
    dict(id="cx-carith-kind",
         what="Red.carith: the format is any complex one, not the node's kind's",
         file=C_EXPR,
         hunks=[("cplxArithOf X.L.target k = some f → NoConflict [f₁, f₂] →\n      CplxArith f o x y r →",
                 "(cplxArithOf X.L.target k).isSome → NoConflict [f₁, f₂] →\n      CplxArith f o x y r →")],
         test=(C_TESTS_CX, "carith_mismatch")),
    dict(id="cx-carith-conflict",
         what="Red.carith: the operands may conflict",
         file=C_EXPR,
         hunks=[("cplxArithOf X.L.target k = some f → NoConflict [f₁, f₂] →\n      CplxArith f o x y r →",
                 "cplxArithOf X.L.target k = some f → True →\n      CplxArith f o x y r →")],
         test=(C_TESTS_CX, "carith_conflict_ub")),
    dict(id="cx-cneg-kind",
         what="Red.cneg: unary minus negates a value of the other format",
         file=C_EXPR,
         hunks=[("f.partsOf v ≠ none → cplxNeg v = some r →", "True → cplxNeg v = some r →")],
         test=(C_TESTS_CX, "cneg_mismatch")),
    dict(id="cx-cmp-sense",
         what="Red.cmpCplx: != is ==",
         file=C_EXPR,
         hunks=[("(.val (.int (if t = (o == .eq) then 1 else 0)) (f₁ ++ f₂)) m", "(.val (.int (if t then 1 else 0)) (f₁ ++ f₂)) m")],
         test=(C_TESTS_CX, "cmpCplx_nan")),
    dict(id="cx-nis-part",
         what="NodeInSlice: __real__ and __imag__ are outside the slice",
         file=C_EXPR,
         hunks=[("  | .complexPart _ e, _ => IsCplx T e.ty.ty\n", "")],
         test=(C_TESTS_CX, "slice_nodes")),
    dict(id="cx-nis-builtin",
         what="NodeInSlice: __builtin_complex is outside the slice",
         file=C_EXPR,
         hunks=[("  | .builtin .complex .., _ => True\n", "")],
         test=(C_TESTS_CX, "slice_nodes")),
    dict(id="cx-nis-cmp",
         what="NodeInSlice: the ordered comparisons of complex values are in the slice",
         file=C_EXPR,
         hunks=[("((o = .eq ∨ o = .ne) ∧ (cmpCplxOf T k).isSome)", "(cmpCplxOf T k).isSome")],
         test=(C_TESTS_CX, "slice_nodes")),
    dict(id="cx-nis-arith",
         what="NodeInSlice: a complex % is in the slice",
         file=C_EXPR,
         hunks=[("((fltBinOp o).isSome ∧ (cplxArithOf T k).isSome)", "(cplxArithOf T k).isSome")],
         test=(C_TESTS_CX, "slice_nodes")),
    dict(id="cx-nis-neg",
         what="NodeInSlice: a complex ~ is in the slice",
         file=C_EXPR,
         hunks=[("(o = .neg ∧ (cplxArithOf T k).isSome)", "(cplxArithOf T k).isSome")],
         test=(C_TESTS_CX, "slice_nodes")),
    dict(id="cx-kids-part",
         what="kidsOf: the operand of __real__ and __imag__ is not evaluated",
         file=C_EXPR,
         hunks=[("  | .complexPart _ e => some [e]\n", "")],
         test=(C_TESTS_CX, "kids")),
    dict(id="cx-kids-builtin",
         what="builtinKids: the operands of __builtin_complex are not evaluated",
         file=C_EXPR,
         hunks=[("  | .complex, args => some args.toList\n", "")],
         test=(C_TESTS_CX, "kids")),
    dict(id="cx-vol-redex",
         what="VolRedex: a volatile complex read is a volatile access (so undefined, having no event)",
         file=C_STEP,
         hunks=[("      e.ty.quals.volatile = true ∧ (accessOf T e.ty).isSome ∧ ¬ IsCplx T e.ty.ty", "      e.ty.quals.volatile = true ∧ (accessOf T e.ty).isSome")],
         test=(C_TESTS_CX, "vol_cplx_outside")),
    dict(id="cx-initvolub",
         what="Step.initVolUB: the initialisation of a volatile complex object is undefined",
         file=C_STEP,
         hunks=[("ty.quals.volatile = true →\n      ¬ IsCplx L.target ty.ty →\n", "ty.quals.volatile = true →\n")],
         test=(C_TESTS_CX, "initVol_cplx_not_ub")),
    dict(id="cx-initzerovol",
         what="Step.initZeroVol: the implicit zero of a volatile complex object is a volatile write",
         file=C_STEP,
         hunks=[("      ¬ IsCplx L.target sty.ty →\n", "")],
         test=(C_TESTS_CX, "initZeroVol_cplx_none")),
    dict(id="cx-volub-load",
         what="RedUB.volCplxLoad: an invalid volatile complex read is not undefined (stuck)",
         file=C_EXPR,
         hunks=[("      (¬ ∃ b off m' v, m₁.Load c al p b off m' v ∧ ¬ v.Indet) →\n", "      False →\n")],
         test=(C_TESTS_CX, "vol_cplx_null_ub")),
    dict(id="cx-volub-store",
         what="RedUB.volCplxStore: an invalid volatile complex store is not undefined (stuck)",
         file=C_EXPR,
         hunks=[("      (¬ ∃ b off m', ¬ v.Indet ∧ NoConflict [f₁, f₂] ∧ m₁.Store c al p v b off m' ∧\n        ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, touchKind c l⟩) →\n", "      False →\n")],
         test=(C_TESTS_CX, "vol_cplx_null_ub")),
    dict(id="cx-part-commit",
         what="Red.complexPartLoc: __real__ of an ambiguous pointer commits nothing",
         file=C_EXPR,
         hunks=[("Red X (.op (.complexPart imag e) ty [.loc p fp]) m (.loc p' fp) (m.commitAdd p sz)",
                 "Red X (.op (.complexPart imag e) ty [.loc p fp]) m (.loc p' fp) (m.commitAdd p (if imag then f.bytes else 0))")],
         test=(C_TESTS_CX, "complexPart_amb_commits")),
    dict(id="cx-same-overlap",
         what="Touch.Same: an access of a whole complex object is not to the same location as one of its parts",
         file=C_EXPR,
         hunks=[("    (x.kind = .whole ∧ y.kind = .part ∧ x.size = 2 * y.size ∧ (y.off = x.off ∨ y.off = x.off + y.size)) ∨\n"
                 "    (x.kind = .part ∧ y.kind = .whole ∧ y.size = 2 * x.size ∧ (x.off = y.off ∨ x.off = y.off + x.size)))\n",
                 "    False ∨\n    False)\n")],
         test=(C_TESTS_CX, "part_conflicts")),
    dict(id="cx-same-any",
         what="Touch.Same: an access of a whole complex object and any overlapping one are to the same location, so a complex union member conflicts with another member",
         file=C_EXPR,
         hunks=[("    (x.kind = .whole ∧ y.kind = .part ∧ x.size = 2 * y.size ∧", "    (x.kind = .whole ∧ x.size = 2 * y.size ∧")],
         test=(C_TESTS_CX, "union_members_defined")),
    dict(id="cx-same-part-place",
         what="Touch.Same: an access of a whole complex object and any overlapping part access are to the same location, so a part of a narrower complex union member conflicts with a wider one",
         file=C_EXPR,
         hunks=[("    (x.kind = .whole ∧ y.kind = .part ∧ x.size = 2 * y.size ∧ (y.off = x.off ∨ y.off = x.off + y.size)) ∨\n",
                 "    (x.kind = .whole ∧ y.kind = .part ∧ x.off < y.off + y.size ∧ y.off < x.off + x.size) ∨\n")],
         test=(C_TESTS_CX, "union_cplx_members_defined")),
    dict(id="cx-same-bytes-kind",
         what="Touch.Same: a whole complex access and a part access of the same bytes are to the same location, so a float _Complex union member conflicts with a part of a double _Complex one",
         file=C_EXPR,
         hunks=[("x.size = y.size ∧ (x.kind = .whole ↔ y.kind = .whole)) ∨\n", "x.size = y.size) ∨\n")],
         test=(C_TESTS_CX, "union_cplx_members_defined")),
    dict(id="cx-same-bytes-plain",
         what="Touch.Same: a whole complex access and a plain access of the same bytes are to the same location, so a float _Complex union member conflicts with an unsigned long one",
         file=C_EXPR,
         hunks=[("x.size = y.size ∧ (x.kind = .whole ↔ y.kind = .whole)) ∨\n",
                 "x.size = y.size ∧ ¬ (x.kind = .whole ∧ y.kind = .part) ∧ ¬ (x.kind = .part ∧ y.kind = .whole)) ∨\n")],
         test=(C_TESTS_CX, "union_cplx_members_defined")),
    dict(id="cx-cplxfmt-ldbl",
         what="cplxFmt: long double _Complex has values where long double has the format of a double",
         file=C_CPLX,
         hunks=[("def cplxFmt (T : Target) : FloatKind → Option FFmt\n  | .longDouble => none\n  | fk => fltFmt T fk",
                 "def cplxFmt (T : Target) : FloatKind → Option FFmt\n  | fk => fltFmt T fk")],
         test=(C_TESTS_CX, "layout_ldbl64")),
    dict(id="cx-store-touch",
         what="Red.assign: a store records a plain access, not of a whole complex object or a part",
         file=C_EXPR,
         hunks=[("(.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, touchKind c l⟩])) m'", "(.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, .plain⟩])) m'")],
         test=(C_TESTS_CX, "cplx_store_touches")),
    dict(id="cx-fcompound-touch",
         what="Red.fcompound: the read and write of a complex part are plain accesses",
         file=C_EXPR,
         hunks=[("[.loc p f₁, .val y f₂]) m\n        (.val z' (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, touchKind c l⟩, ⟨true, b, off, c.size, false, false, touchKind c l⟩])) m₄",
                 "[.loc p f₁, .val y f₂]) m\n        (.val z' (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, .plain⟩, ⟨true, b, off, c.size, false, false, .plain⟩])) m₄")],
         test=(C_TESTS_CX, "cplx_part_update_touches")),
    dict(id="cx-fincdec-touch",
         what="Red.fincDec: the read and write of a complex part are plain accesses",
         file=C_EXPR,
         hunks=[("(.val (if pre then r else x) (fp ++ [⟨false, b, off, c.size, false, false, touchKind c l⟩, ⟨true, b, off, c.size, false, false, touchKind c l⟩])) m₂",
                 "(.val (if pre then r else x) (fp ++ [⟨false, b, off, c.size, false, false, .plain⟩, ⟨true, b, off, c.size, false, false, .plain⟩])) m₂")],
         test=(C_TESTS_CX, "cplx_part_update_touches")),
    dict(id="cx-touch-flag",
         what="Chunk.isCplx: a load of a complex chunk records an access of no whole complex object",
         file=C_MEM,
         hunks=[("  | .cplx _ => true\n  | _ => false\n\ndef Chunk.size", "  | .cplx _ => false\n  | _ => false\n\ndef Chunk.size")],
         test=(C_TESTS_CX, "cplx_load_touch")),
    dict(id="cx-touch-part",
         what="touchKind: an access through __real__ or __imag__ is not of a part",
         file=C_EXPR,
         hunks=[("    | .complexPart .. => .part\n", "    | .complexPart .. => .plain\n")],
         test=(C_TESTS_CX, "cplx_part_touch")),
    dict(id="cx-volub-indet",
         what="RedUB.volCplxLoad: a volatile complex read of an indeterminate value is not undefined (stuck)",
         file=C_EXPR,
         hunks=[("      (¬ ∃ b off m' v, m₁.Load c al p b off m' v ∧ ¬ v.Indet) →\n", "      (¬ ∃ b off m' v, m₁.Load c al p b off m' v) →\n")],
         test=(C_TESTS_CX, "vol_cplx_indet_ub")),
    dict(id="cx-volub-indet-store",
         what="RedUB.volCplxStore: a volatile complex store of an indeterminate value is not undefined (stuck)",
         file=C_EXPR,
         hunks=[("      (¬ ∃ b off m', ¬ v.Indet ∧ NoConflict [f₁, f₂]", "      (¬ ∃ b off m', NoConflict [f₁, f₂]")],
         test=(C_TESTS_CX, "vol_cplx_indet_ub")),
    dict(id="cx-scale-nan",
         what="cscale: the scaling of double _Complex division multiplies a NaN part too (its sign left to the NaN choice rule)",
         file=C_CPLX,
         hunks=[("    if v.isNaN then pure (IEEEFloat.Bits.quiet (f := FFmt.f64.format) v) else op .f64 .mul v k\n", "    op .f64 .mul v k\n")],
         test=(C_TESTS_CX, "nan_sign_scaled")),
    dict(id="cx-part-align",
         what="Red.complexPartLoc: the operand need not be aligned for the complex type",
         file=C_EXPR,
         hunks=[("      scalarAlign X.L.target e.ty.ty = some al → m.Aligned (m.norm p) al →\n", "      scalarAlign X.L.target e.ty.ty = some al → True →\n")],
         test=(C_TESTS_CX, "complexPart_misaligned_ub")),
    dict(id="cx-volub-valid",
         what="RedUB.volCplxLoad: every volatile complex read is undefined, a valid one too",
         file=C_EXPR,
         hunks=[("      (¬ ∃ b off m' v, m₁.Load c al p b off m' v ∧ ¬ v.Indet) →\n", "      True →\n")],
         test=(C_TESTS_CX, "vol_cplx_valid_stuck")),
    dict(id="cx-fltty",
         what="noAbiTy: a complex type is not outside the domain at the environment boundary",
         file=C_FLOAT,
         hunks=[("  | .float k => (abiFmt T k).isNone\n  | .complex _ => true\n", "  | .float k => (abiFmt T k).isNone\n")],
         test=(C_TESTS_CX, "noAbiTy_complex")),
]

# Milestone 4, floating compound assignment and ++/--: one mutation per
# premise of Red.fcompound and Red.fincDec, of fltOne and of the slice's
# floating nodes (docs/C-SEMANTICS.md, *Floating compound assignment and
# `++`/`--`*).
C_FLTC = "VerifiedCCSpec/C/FltCompound.lean"
C_TESTS_FLTC = "VerifiedCC/C/SemTestsFltCompound.lean"
MUTATIONS += [
    dict(id="fc-read",
         what="Red.fcompound: the read of l is not in the conflict check (d += (d = 3.0, 4.0) is defined)",
         file=C_EXPR,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, touchKind c l⟩ f₂ → m.Load c al p b off m₁ x →\n      Conv",
                 "NoConflict [f₁, f₂] → m.Load c al p b off m₁ x →\n      Conv")],
         test=(C_TESTS_FLTC, "fcompound_read_conflict_ub")),
    dict(id="fc-clash",
         what="Red.fcompound: the store is not checked against unsettled writes of the operands",
         file=C_EXPR,
         hunks=[("m₃.Store c al p z' b off m₄ →\n      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, touchKind c l⟩ →\n"
                 "      Red X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂])",
                 "m₃.Store c al p z' b off m₄ →\n      True →\n"
                 "      Red X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂])")],
         test=(C_TESTS_FLTC, "fcompound_clash_ub")),
    dict(id="fc-back",
         what="Red.fcompound: the result is stored without the conversion back to l's type",
         file=C_EXPR,
         hunks=[("      Conv X.L.target m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ z' → m₃.Store", "      m₂ = m₃ ∧ z = z' → m₃.Store")],
         test=(C_TESTS_FLTC, "fcompound_int_trunc")),
    dict(id="fc-tocomp",
         what="Red.fcompound: l's value is not converted to the computation type",
         file=C_EXPR,
         hunks=[("      Conv X.L.target m₁ tc l.ty.ty ct.ty x m₂ a → arithFltOf X.L.target k = some f → FltArith f o a y z →\n"
                 "      Conv X.L.target m₂ (fltBack",
                 "      m₁ = m₂ ∧ x = a → arithFltOf X.L.target k = some f → FltArith f o a y z →\n"
                 "      Conv X.L.target m₂ (fltBack")],
         test=(C_TESTS_FLTC, "fcompound_int_trunc")),
    dict(id="fc-value",
         what="Red.fcompound: the value is the result before the conversion back, not the stored value",
         file=C_EXPR,
         hunks=[("      Red X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂]) m\n        (.val z' ",
                 "      Red X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂]) m\n        (.val z ")],
         test=(C_TESTS_FLTC, "fcompound_int_trunc")),
    dict(id="fc-kind",
         what="Red.fcompound: the format is not the node's kind (any format the operands have)",
         file=C_EXPR,
         hunks=[("arithFltOf X.L.target k = some f → FltArith f o a y z →\n      Conv X.L.target m₂ (fltBack",
                 "True → FltArith f o a y z →\n      Conv X.L.target m₂ (fltBack")],
         test=(C_TESTS_FLTC, "fcompound_kind_mismatch")),
    dict(id="fc-volatile",
         what="Red.fcompound: a volatile left operand is updated as an ordinary object",
         file=C_EXPR,
         hunks=[("  | fcompound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a f z m₃ z' m₄} :\n"
                 "      l.ty.quals.volatile = false →",
                 "  | fcompound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a f z m₃ z' m₄} :\n"
                 "      True →")],
         test=(C_TESTS_FLTC, "fcompound_volatile_stuck")),
    dict(id="fi-one64",
         what="fltOne: the double 1.0 is 2.0",
         file=C_FLTC,
         hunks=[("  | .f64 => .f64 0x3FF0000000000000", "  | .f64 => .f64 0x4000000000000000")],
         test=(C_TESTS_FLTC, "fincDec_post")),
    dict(id="fi-one32",
         what="fltOne: the float 1.0f is 2.0f",
         file=C_FLTC,
         hunks=[("  | .f32 => .f32 0x3F800000", "  | .f32 => .f32 0x40000000")],
         test=(C_TESTS_FLTC, "fincDec_float")),
    dict(id="fi-post",
         what="Red.fincDec: a postfix ++ has the new value",
         file=C_EXPR,
         hunks=[("        (.val (if pre then r else x) (fp ++", "        (.val r (fp ++")],
         test=(C_TESTS_FLTC, "fincDec_post")),
    dict(id="fi-dir",
         what="Red.fincDec: -- adds 1.0",
         file=C_EXPR,
         hunks=[("FltArith f (if inc then .add else .sub) x (fltOne f) r", "FltArith f .add x (fltOne f) r")],
         test=(C_TESTS_FLTC, "fincDec_pre_dec")),
    dict(id="fi-clash",
         what="Red.fincDec: the update is not checked against unsettled writes of the operand",
         file=C_EXPR,
         hunks=[("m₁.Store c al p r b off m₂ → ¬ WriteClash fp ⟨true, b, off, c.size, false, false, touchKind c l⟩ →",
                 "m₁.Store c al p r b off m₂ → True →")],
         test=(C_TESTS_FLTC, "fincDec_clash_ub")),
    dict(id="fi-volatile",
         what="Red.fincDec: a volatile operand is updated as an ordinary object",
         file=C_EXPR,
         hunks=[("  | fincDec {pre inc l k ct fe ty p fp m c al b off m₁ x f r m₂} : l.ty.quals.volatile = false →",
                 "  | fincDec {pre inc l k ct fe ty p fp m c al b off m₁ x f r m₂} : True →")],
         test=(C_TESTS_FLTC, "fcompound_volatile_stuck")),
    dict(id="fc-slice",
         what="NodeInSlice: a floating compound assignment is not a node of the slice (so i += 3e9 is stuck)",
         file=C_EXPR,
         hunks=[("∨ FltCompoundInSlice T o k l.ty.ty ct.ty tc fc)", "∨ False)")],
         test=(C_TESTS_FLTC, "fcompound_inSlice")),
    dict(id="fi-slice",
         what="NodeInSlice: a floating ++/-- is not a node of the slice",
         file=C_EXPR,
         hunks=[("∨ FltIncDecInSlice T k l.ty.ty ct.ty)", "∨ False)")],
         test=(C_TESTS_FLTC, "fincDec_inSlice")),
    dict(id="fc-slice-back",
         what="FltCompoundInSlice: the conversion back need not be of the slice",
         file=C_FLTC,
         hunks=[("ConvInSlice T tc lt ct ∧ ConvInSlice T (fltBack fc lt) ct lt", "ConvInSlice T tc lt ct ∧ True")],
         test=(C_TESTS_FLTC, "fcompound_back_out")),
    dict(id="fc-slice-to",
         what="FltCompoundInSlice: the conversion to the computation type need not be of the slice",
         file=C_FLTC,
         hunks=[("ConvInSlice T tc lt ct ∧ ConvInSlice T (fltBack fc lt) ct lt", "True ∧ ConvInSlice T (fltBack fc lt) ct lt")],
         test=(C_TESTS_FLTC, "fcompound_tc_out")),
    dict(id="fc-slice-op",
         what="FltCompoundInSlice: a floating %= is a node of the slice",
         file=C_FLTC,
         hunks=[("  (fltBinOp o).isSome ∧ (∃ fk f,", "  True ∧ (∃ fk f,")],
         test=(C_TESTS_FLTC, "fcompound_rem_out")),
    dict(id="fc-back-ub",
         what="RedUB.fcompoundBack: a result without a conversion back is not undefined when another one converts",
         file=C_EXPR,
         hunks=[("      (¬ ∃ m₃ z', Conv X.L.target m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ z') →\n", "      False →\n")],
         test=(C_TESTS_FLTC, "fcompound_snan_ub")),
    dict(id="fc-back-slice",
         what="RedUB.fcompoundBack: also for a node outside the slice (a conversion back with no result is undefined)",
         file=C_EXPR,
         hunks=[("      FltCompoundInSlice X.L.target o k l.ty.ty ct.ty tc fc →\n      l.ty.quals.volatile = false →", "      True →\n      l.ty.quals.volatile = false →")],
         test=(C_TESTS_FLTC, "fcompound_back_out_no_ub")),
    dict(id="fc-bool-back",
         what="fltBack: a floating result converts back to _Bool by the frontend's tag (no conversion: stuck)",
         file=C_FLTC,
         hunks=[("  | .int .bool => .toBool", "  | .int .bool => fc")],
         test=(C_TESTS_FLTC, "fcompound_bool_step")),
    dict(id="fc-op",
         what="Red.fcompound: every operator adds",
         file=C_EXPR,
         hunks=[("arithFltOf X.L.target k = some f → FltArith f o a y z →\n      Conv X.L.target m₂ (fltBack",
                 "arithFltOf X.L.target k = some f → FltArith f .add a y z →\n      Conv X.L.target m₂ (fltBack")],
         test=(C_TESTS_FLTC, "fcompound_div")),
]

# The strings slice: one mutation per rule of the C semantics' string
# literals (docs/C-SEMANTICS.md, *String literals*).
C_STRINGS = "VerifiedCCSpec/C/Strings.lean"
C_TESTS_STR = "VerifiedCC/C/SemTestsStrings.lean"
MUTATIONS += [
    dict(id="str-lit-offset",
         what="Red.stringLit: a literal designates the second element of its array",
         file=C_EXPR,
         hunks=[("Red X (.src (.mk (.stringLit s) ty cat loc)) m (.loc (.blk b 0) []) m",
                 "Red X (.src (.mk (.stringLit s) ty cat loc)) m (.loc (.blk b 1) []) m")],
         test=(C_TESTS_STR, "str_lit_designates")),
    dict(id="str-resolve-fallback",
         what="Linked.resolve: a static initialiser's address of a literal resolves to no block",
         file=C_PROG,
         hunks=[("    | none => L.strBlock u name\n", "    | none => none\n")],
         test=(C_TESTS_STR, "str_ptr_init")),
    dict(id="str-block-symbol",
         what="Linked.strBlock: every literal of a unit is its first literal's block (equal literals shared)",
         file=C_PROG,
         hunks=[("(L.strs.findIdx? fun x => x.1 == u && x.2.symbol == name)", "(L.strs.findIdx? fun x => x.1 == u)")],
         test=(C_TESTS_STR, "distinct_blocks")),
    dict(id="str-block-writable",
         what="StrBlock.kind: a literal's block is writable (so modifying it is defined)",
         file=C_STRINGS,
         hunks=[("  kind : blk.kind = .object false", "  kind : blk.kind = .object true")],
         test=(C_TESTS_STR, "str_startup_block")),
    dict(id="str-block-nonull",
         what="StrBlock.size: a literal's block has no room for its terminating null",
         file=C_STRINGS,
         hunks=[("  size : blk.size = d.units.size * unitSize T d.elem",
                 "  size : blk.size = (d.units.size - 1) * unitSize T d.elem")],
         test=(C_TESTS_STR, "str_startup_block")),
    dict(id="str-block-reversed",
         what="StrBlock.contents: a literal's code units are stored in reverse order",
         file=C_STRINGS,
         hunks=[("(unitBytes (unitSize T d.elem) d.units.toList).getD i .undef",
                 "(unitBytes (unitSize T d.elem) d.units.toList.reverse).getD i .undef")],
         test=(C_TESTS_STR, "str_startup_block")),
    dict(id="str-block-align",
         what="StrBlock.align: a wide literal's block is byte-aligned",
         file=C_STRINGS,
         hunks=[("  align : blk.align = (T.intLayout d.elem).align", "  align : blk.align = 1")],
         test=(C_TESTS_STR, "wide_block")),
    dict(id="str-envstatic-bound",
         what="InitMem.envStatic: the environment's own static storage starts right after the symbols, "
              "over the literals' blocks",
         file=C_PROG,
         hunks=[("  envStatic : ∀ b, L.syms.length + L.strs.length ≤ b → b < m.next →",
                 "  envStatic : ∀ b, L.syms.length ≤ b → b < m.next →")],
         test=(C_TESTS_STR, "str_startup_witness")),
    dict(id="str-init-count",
         what="strInitBytes: the last unit copied is a zero (the null when there is room, so only an "
              "array that drops the null loses a character)",
         file=C_STRINGS,
         hunks=[("fun j => if j < count then units.getD j 0 else 0", "fun j => if j + 1 < count then units.getD j 0 else 0")],
         test=(C_TESTS_STR, "init_string_drop_null")),
    dict(id="str-init-room",
         what="Step.initString: a literal longer than the array by more than its null initialises it, truncated",
         file=C_STEP,
         hunks=[("count = min n units.size → units.size ≤ n + 1 →", "count = min n units.size → True →")],
         test=(C_TESTS_STR, "init_string_too_long_stuck")),
    dict(id="str-init-volatile",
         what="Step.initString: an array with a volatile part is initialised from a literal in one silent step",
         file=C_STEP,
         hunks=[("q.ty = .int ek → hasVolatile sty = false → volAbove",
                 "q.ty = .int ek → True → volAbove")],
         test=(C_TESTS_STR, "init_string_volatile_stuck")),
    dict(id="str-slice-refusal",
         what="Slice.check: a unit with string literals is refused under another rule's id (removing the "
              "refusal outright breaks the proof InSlice.strings first)",
         file=SLICE,
         hunks=[('    #[{ id := "slice.string", message := "string literals are outside the slice" }]',
                 '    #[{ id := "slice.expr", message := "string literals are outside the slice" }]')],
         test=(INTAKE_TESTS, "string_unit_rejected")),
    # Codex round 1 on the strings PR.
    dict(id="str-block-unit",
         what="Linked.strBlock: a literal symbol names the first unit's literal of that symbol, whatever the unit",
         file=C_PROG,
         hunks=[("(L.strs.findIdx? fun x => x.1 == u && x.2.symbol == name)", "(L.strs.findIdx? fun x => x.2.symbol == name)")],
         test=(C_TESTS_STR, "str_per_unit")),
    dict(id="str-init-vol-above",
         what="Step.initString: a member of a volatile structure is initialised from a literal in one silent step",
         file=C_STEP,
         hunks=[("hasVolatile sty = false → volAbove (L.comps a.unit) ty path.toList = false →",
                 "hasVolatile sty = false → True →")],
         test=(C_TESTS_STR, "init_string_volatile_member_stuck")),
    dict(id="str-prune-keep",
         what="Slice.prune: the literals of the header definitions it removes are kept (so the unit is refused)",
         file=SLICE,
         hunks=[("    strings := p.strings.filter fun d => strs.contains d.symbol }", "    strings := p.strings }")],
         test=(INTAKE_TESTS, "unused_helper_string_pruned")),
    dict(id="str-prune-drop",
         what="Slice.prune: every literal is removed, those of the definitions it keeps too",
         file=SLICE,
         hunks=[("    strings := p.strings.filter fun d => strs.contains d.symbol }", "    strings := #[] }")],
         test=(INTAKE_TESTS, "used_helper_string_kept")),
    # Codex round 2.
    dict(id="str-volstep-string",
         what="volStep: a string step is never volatile (so a later volatile store passes it)",
         file=C_STEP,
         hunks=[("    | some (_, sty) => hasVolatile sty || volAbove cs ty path.toList", "    | some (_, sty) => false")],
         test=(C_TESTS_STR, "vol_string_step_pending")),
    # Codex round 7.
    dict(id="str-init-drop-siblings",
         what="Step.initString: the other pending steps of the declaration are dropped",
         file=C_STEP,
         hunks=[("        (.stmt .null (.initRest b ty (steps.eraseIdx i) k) a stk\n"
                 "          (m.update b (Mem.setBytes blk off (strInitBytes",
                 "        (.stmt .null (.initRest b ty ((steps.eraseIdx i).take 0) k) a stk\n"
                 "          (m.update b (Mem.setBytes blk off (strInitBytes")],
         test=(C_TESTS_STR, "init_string_keeps_siblings")),
]

# Compound assignment after a call: `Touch.byCall`, `Footprint.settleCall`,
# `CompoundNoConflict` (docs/design/MUTATIONS.md, *Compound assignment after a call*).
C_TESTS_CC = "VerifiedCC/C/SemTestsCompoundCall.lean"
MUTATIONS += [
    dict(id="cc-compound-call-read",
         what="Red.compound: the read of the left operand conflicts with a write a call settled "
              "(x += f(x = 4) is undefined)",
         file=C_EXPR,
         hunks=[("      CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, touchKind c l⟩ f₂ → m.Load c al p b off m₁ x → Conv X.L.target m₁ tc l.ty.ty ct.ty x m₂ (.int a)",
                 "      NoConflict [f₁ ++ [⟨false, b, off, c.size, false, false, touchKind c l⟩], f₂] → m.Load c al p b off m₁ x → Conv X.L.target m₁ tc l.ty.ty ct.ty x m₂ (.int a)")],
         test=(C_TESTS_CC, "assign_call_compound_ok")),
    dict(id="cc-ptrcompound-call-read",
         what="Red.ptrCompound: the read of the left operand conflicts with a write a call settled",
         file=C_EXPR,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, .plain⟩ f₂ →",
                 "NoConflict [f₁ ++ [⟨false, b, off, 8, false, false, .plain⟩], f₂] →")],
         test=(C_TESTS_CC, "ptr_call_compound_ok")),
    dict(id="cc-volrmw-compound-call-read",
         what="VolRMW.compound: the read of the volatile left operand conflicts with a write a call settled",
         file=C_VOLRMW,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, touchKind c l⟩ f₂ →",
                 "NoConflict [f₁ ++ [⟨false, b, off, c.size, false, false, touchKind c l⟩], f₂] →")],
         test=(C_TESTS_RMW, "vol_add_after_call_ok")),
    dict(id="cc-volrmw-ptrcompound-call-read",
         what="VolRMW.ptrCompound: the read of the volatile left operand conflicts with a write a call settled",
         file=C_VOLRMW,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, .plain⟩ f₂ →",
                 "NoConflict [f₁ ++ [⟨false, b, off, 8, false, false, .plain⟩], f₂] →")],
         test=(C_TESTS_RMW, "vol_ptr_add_after_call_ok")),
    dict(id="cc-fcompound-call-read",
         what="Red.fcompound: the read of the left operand conflicts with a write a call settled "
              "(d += f(d = 4.0) is undefined)",
         file=C_EXPR,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, touchKind c l⟩ f₂ → m.Load c al p b off m₁ x →\n      Conv",
                 "NoConflict [f₁ ++ [⟨false, b, off, c.size, false, false, touchKind c l⟩], f₂] → m.Load c al p b off m₁ x →\n      Conv")],
         test=(C_TESTS_FLTC, "fcompound_after_call_ok")),
    dict(id="cc-volrmw-compound-read",
         what="VolRMW.compound: the read of the volatile left operand is not in the conflict check "
              "(v += (v = 7, 3) is defined)",
         file=C_VOLRMW,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, touchKind c l⟩ f₂ →", "NoConflict [f₁, f₂] →")],
         test=(C_TESTS_RMW, "vol_add_comma_ub")),
    dict(id="cc-volrmw-ptrcompound-read",
         what="VolRMW.ptrCompound: the read of the volatile left operand is not in the conflict check",
         file=C_VOLRMW,
         hunks=[("CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, .plain⟩ f₂ →", "NoConflict [f₁, f₂] →")],
         test=(C_TESTS_RMW, "vol_ptr_add_comma_ub")),
    dict(id="cc-nc-filter",
         what="CompoundNoConflict: the read is checked against the accesses a call settled too",
         file=C_EXPR,
         hunks=[("  NoConflict [f₁, f₂] ∧ ¬ Conflict [t] (f₂.filter (·.byCall = false))",
                 "  NoConflict [f₁, f₂] ∧ ¬ Conflict [t] f₂")],
         test=(C_TESTS_CC, "incr_call_compound_ok")),
    dict(id="cc-nc-any-call",
         what="CompoundNoConflict: a call in the right operand exempts all of its accesses",
         file=C_EXPR,
         hunks=[("¬ Conflict [t] (f₂.filter (·.byCall = false))",
                 "¬ Conflict [t] (if f₂.any (·.byCall) then [] else f₂)")],
         test=(C_TESTS_CC, "write_after_call_ub")),
    dict(id="cc-nc-by-object",
         what="CompoundNoConflict: a write a call settled exempts every access to its object",
         file=C_EXPR,
         hunks=[("¬ Conflict [t] (f₂.filter (·.byCall = false))",
                 "¬ Conflict [t] (f₂.filter fun x => !(f₂.any fun y => y.byCall && y.blk == x.blk))")],
         test=(C_TESTS_CC, "same_object_write_after_call_ub")),
    dict(id="cc-call-entry-hole",
         what="CallStep.internal: the caller's hole does not keep the call's operands' accesses",
         file=C_STEP,
         hunks=[("  | internal {e c k a stk m fn args fty ty kids e' p vs fps b blk u sym d body a' m' bs} :\n"
                 "      Plug e (.op (.call fn args fty) ty kids) (.hole fps.flatten) e' →",
                 "  | internal {e c k a stk m fn args fty ty kids e' p vs fps b blk u sym d body a' m' bs} :\n"
                 "      Plug e (.op (.call fn args fty) ty kids) (.hole []) e' →")],
         test=(C_TESTS_R2, "call_entry_saves_arg_fp")),
    dict(id="cc-nc-operands",
         what="CompoundNoConflict: the operands' own accesses are not checked (a[i] += f(i++) is defined)",
         file=C_EXPR,
         hunks=[("  NoConflict [f₁, f₂] ∧ ¬ Conflict [t] (f₂.filter (·.byCall = false))",
                 "  True ∧ ¬ Conflict [t] (f₂.filter (·.byCall = false))")],
         test=(C_TESTS_CC, "lhs_read_call_write_ub")),
    dict(id="cc-settle-clears-bycall",
         what="Footprint.settle: a sequence point after a call drops the call's marker "
              "(x += (f(x = 3), 4) is undefined)",
         file=C_EXPR,
         hunks=[("fp.map fun t => { t with settled := true }", "fp.map fun t => { t with settled := true, byCall := false }")],
         test=(C_TESTS_CC, "comma_after_call_compound_ok")),
    dict(id="cc-settlecall-unmarked",
         what="Footprint.settleCall: the accesses are settled but not marked as the call's",
         file=C_EXPR,
         hunks=[("  fp.map fun t => { t with settled := true, byCall := true }",
                 "  fp.map fun t => { t with settled := true }")],
         test=(C_TESTS_CC, "incr_call_compound_ok")),
    dict(id="cc-retinternal-bycall",
         what="Step.retInternal: the return settles the operands as a sequence point, not as the call's "
              "(i += id(i++) is undefined)",
         file=C_STEP,
         hunks=[("Passable m v → PlugRet e (.hole fp) (.val v fp.settleCall) e'",
                 "Passable m v → PlugRet e (.hole fp) (.val v fp.settle) e'")],
         test=(C_TESTS_CC, "incr_call_compound_ok")),
    dict(id="cc-extret-bycall",
         what="Step.extRet: an external call's return settles the operands as a sequence point, not as the call's",
         file=C_STEP,
         hunks=[("OfAbiRet L m₁ rt.ty r m₂ v → PlugRet e (.hole fp) (.val v fp.settleCall) e' →",
                 "OfAbiRet L m₁ rt.ty r m₂ v → PlugRet e (.hole fp) (.val v fp.settle) e' →")],
         test=(C_TESTS_CC, "ext_call_settles_by_call")),
    # A call's return settles the sequenced operators' first operands on the
    # path to it (`PlugRet`).
    dict(id="cc-plugret-seqd",
         what="PlugRet: a call's return does not settle the first operand of a sequenced operator on the "
              "path to it (x += (x = 3, f()) is undefined)",
         file=C_EXPR,
         hunks=[("PlugRet (.seqd n ty fp e) r r' (.seqd n ty fp.settleCall e')",
                 "PlugRet (.seqd n ty fp e) r r' (.seqd n ty fp e')")],
         test=(C_TESTS_CC, "comma_before_call_compound_ok")),
    dict(id="cc-retinternal-plugret",
         what="Step.retInternal: the value fills the hole by Plug, settling no sequenced operator's first operand",
         file=C_STEP,
         hunks=[("Passable m v → PlugRet e (.hole fp) (.val v fp.settleCall) e'",
                 "Passable m v → Plug e (.hole fp) (.val v fp.settleCall) e'")],
         test=(C_TESTS_CC, "and_before_call_compound_ok")),
    dict(id="cc-extret-plugret",
         what="Step.extRet: the value fills the hole by Plug, settling no sequenced operator's first operand",
         file=C_STEP,
         hunks=[("OfAbiRet L m₁ rt.ty r m₂ v → PlugRet e (.hole fp) (.val v fp.settleCall) e' →",
                 "OfAbiRet L m₁ rt.ty r m₂ v → Plug e (.hole fp) (.val v fp.settleCall) e' →")],
         test=(C_TESTS_CC, "ext_comma_before_call_ok")),
    dict(id="cc-builtin-bycall",
         what="Red.builtin: the builtin's return settles its operand as a sequence point, not as a call's",
         file=C_EXPR,
         hunks=[("(.val (.int r) fp.settleCall) m", "(.val (.int r) fp.settle) m")],
         test=(C_TESTS_CC, "builtin_call_compound_ok")),
    dict(id="cc-ovf-bycall",
         what="Red.overflow: the builtin's return settles its operands as a sequence point, not as a call's",
         file=C_EXPR,
         hunks=[("then 0 else 1)) (f₁ ++ f₂ ++ f₃).settleCall) m'", "then 0 else 1)) (f₁ ++ f₂ ++ f₃).settle) m'")],
         test=(C_TESTS_OVF, "ovf_add_step")),
    dict(id="cc-mc-bycall",
         what="Red.memcpy: the builtin's return settles its operands as a sequence point, not as a call's",
         file=C_EXPR,
         hunks=[("        (.val (.ptr d) (fd ++ fs ++ fn).settleCall)\n        (((m.commit",
                 "        (.val (.ptr d) (fd ++ fs ++ fn).settle)\n        (((m.commit")],
         test=(C_TESTS_MC, "memcpy_count_settled")),
    dict(id="cc-mczero-bycall",
         what="Red.memcpyZero: the builtin's return settles its operands as a sequence point, not as a call's",
         file=C_EXPR,
         hunks=[("        (.val (.ptr d) (fd ++ fs ++ fn).settleCall) m\n", "        (.val (.ptr d) (fd ++ fs ++ fn).settle) m\n")],
         test=(C_TESTS_MC, "memcpy_zero_result")),
]

# Arrays of arrays in the C semantics (semantics first).
C_TESTS_MD = "VerifiedCC/C/SemTestsMultidim.lean"
MUTATIONS += [
    dict(id="md-objsize-depth",
         what="objSize: an array of arrays has no size (one dimension only)",
         file=C_VAL,
         hunks=[("  | .array (.mk t _ _) (.fixed n) => (objSize T cs t).map (n * ·)\n",
                 "  | .array (.mk (.array ..) _ _) (.fixed _) => none\n"
                 "  | .array (.mk t _ _) (.fixed n) => (objSize T cs t).map (n * ·)\n")],
         test=(C_TESTS_MD, "block_enters")),
    dict(id="md-objalign-depth",
         what="objAlign: an array of arrays has no alignment (one dimension only)",
         file=C_VAL,
         hunks=[("  | .array (.mk t _ _) (.fixed _) => objAlign T cs t\n",
                 "  | .array (.mk (.array ..) _ _) (.fixed _) => none\n"
                 "  | .array (.mk t _ _) (.fixed _) => objAlign T cs t\n")],
         test=(C_TESTS_MD, "layout")),
    dict(id="md-extent-row",
         what="arrayExtent: an array of rows of unknown length asks a scalar element's size (one byte for a row)",
         file=C_EXPR,
         hunks=[("  | .array (.mk t _ _) _ => ((objSize T cs t).getD 1, (objAlign T cs t).getD 1)",
                 "  | .array (.mk t _ _) _ => ((scalarSize T t).getD 1, (objAlign T cs t).getD 1)")],
         test=(C_TESTS_MD, "extent")),
    dict(id="md-subobject-elem",
         what="subobject: elements are a scalar's size apart (no path into an array of arrays)",
         file=C_STEP,
         hunks=[("        match objSize T cs q.ty, subobject T cs q rest with",
                 "        match (match q.ty with | .array .. => none | t => objSize T cs t), subobject T cs q rest with")],
         test=(C_TESTS_MD, "paths")),
    dict(id="md-constobj-depth",
         what="constObj: only one level of arrays (const int a[2][3] is writable)",
         file=C_PROG,
         hunks=[("  | .mk (.array q' _) q _ => q.const || constObj q'", "  | .mk (.array q' _) q _ => q.const || q'.quals.const")],
         test=(C_TESTS_MD, "const_any_depth")),
    dict(id="md-slice-rows",
         what="Slice.rowsOnPath: an initialiser through a member array of arrays is in the intake",
         file=SLICE,
         hunks=[("  | .mk (.array (.mk (.array ..) _ _) _) _ _, _ => true\n", "")],
         test=(STRUCTS_TESTS, "comp_init_rows")),
    dict(id="md-ptralign-depth",
         what="ptrAlign: a pointer to an array of arrays asks no alignment (one dimension only)",
         file=C_VAL,
         hunks=[("  | .array (.mk t _ _) _ => arrayBase t\n",
                 "  | .array (.mk (.array ..) _ _) _ => .void\n"
                 "  | .array (.mk t _ _) _ => arrayBase t\n")],
         test=(C_TESTS_MD, "cast_mat_ptr_align")),
    dict(id="md-slice-rows-elem",
         what="Slice.rowsOnPath: a path through an element of an array of structures is not followed",
         file=SLICE,
         hunks=[("  | .mk (.array q _) _ _, .element _ :: rest => rowsOnPath cs q rest\n", "")],
         test=(STRUCTS_TESTS, "comp_init_rows")),
    dict(id="md-holdscomp-depth",
         what="holdsComp: only one level of arrays (an array of arrays of structures is not zeroed first)",
         file=C_STEP,
         hunks=[("  | .array (.mk t _ _) _ => holdsComp t\n", "  | .array (.mk (.composite _) _ _) _ => true\n")],
         test=(C_TESTS_MD, "holdsComp_any_depth")),
]

# The small constructs of the C semantics: one mutation per new rule
# (docs/C-SEMANTICS.md, *Small constructs*).
C_SG = "VerifiedCCSpec/C/SmallGaps.lean"
C_TESTS_SG = "VerifiedCC/C/SemTestsSmallGaps.lean"
MUTATIONS += [
    dict(id="sg-enum-index",
         what="Linked.enumRel: enumerated types of two units are compared by table index",
         file=C_PROG,
         hunks=[("  if u₁ = u₂ then a == b else", "  if True then a == b else")],
         test=(C_TESTS_SG, "enumRel_units")),
    dict(id="sg-enum-names",
         what="enumMatch: the constants' names are not compared, only their values",
         file=C_SG,
         hunks=[("e.enumerators.all (e'.enumerators.contains ·)",
                 "e.enumerators.all (fun x => e'.enumerators.any (·.2 == x.2))")],
         test=(C_TESTS_SG, "enum_match")),
    dict(id="sg-enum-values",
         what="enumMatch: the constants' values are not compared, only their names",
         file=C_SG,
         hunks=[("e.enumerators.all (e'.enumerators.contains ·)",
                 "e.enumerators.all (fun x => e'.enumerators.any (·.1 == x.1))")],
         test=(C_TESTS_SG, "enum_match")),
    dict(id="sg-cast-ptr",
         what="Conv.castPtr: a cast of a pointer to its own type has no result",
         file=C_VAL,
         hunks=[("  | castPtr {src dst q p} : src = .pointer q → (CType.same src dst = true ∨ tyCompat src dst = true) →",
                 "  | castPtr {src dst q p} : src = .pointer q → False →")],
         test=(C_TESTS_SG, "cast_ptr_identity")),
    dict(id="sg-cast-comp-void",
         what="Conv.castComp: a void operand casts to a structure",
         file=C_VAL,
         hunks=[("src = .composite c → dst = .composite c → v ≠ .void →",
                 "src = .composite c → dst = .composite c → True →")],
         test=(C_TESTS_SG, "cast_comp_void_none")),
    dict(id="sg-slice-cast",
         what="ConvInSlice: an identity cast is outside the slice",
         file=C_VAL,
         hunks=[("      (k = .cast ∧ CastSame src dst)", "      False")],
         test=(C_TESTS_SG, "cast_identity_inSlice")),
    dict(id="sg-wide-tof-round",
         what="wideIntToFlt: a 128-bit integer to float rounds toward zero (UINT128_MAX not +inf)",
         file=C_SG,
         hunks=[("  | .f32, v => .f32 (X86Float.Spec.ofInt X86Float.F32.fmt .nearestEven v).1",
                 "  | .f32, v => .f32 (X86Float.Spec.ofInt X86Float.F32.fmt .towardZero v).1")],
         test=(C_TESTS_SG, "wide_toFlt")),
    dict(id="sg-flt-towide-range",
         what="Conv.fltToWide: the range of the conversion is long's",
         file=C_VAL,
         hunks=[("      dst = .int k₂ → 64 < T.intWidth k₂ → fltToInt T k₂ f v = some r →",
                 "      dst = .int k₂ → 64 < T.intWidth k₂ → fltToInt T .long f v = some r →")],
         test=(C_TESTS_SG, "flt_toWide")),
    dict(id="sg-nullptr-load-dead",
         what="Red.loadNullptr: a nullptr_t object may be read without a load (dead objects read)",
         file=C_EXPR,
         hunks=[("      m.Load (.int X.L.target.pointer.size false) X.L.target.pointer.align p b off m' (.int 0) →",
                 "      (m.Load (.int X.L.target.pointer.size false) X.L.target.pointer.align p b off m' (.int 0) ∨ m' = m) →")],
         test=(C_TESTS_SG, "nullptr_load_dead_ub")),
    dict(id="sg-nullptr-redex",
         what="NullptrRedex: a nullptr_t read with no step is not undefined",
         file=C_EXPR,
         hunks=[("  | .op (.conv .lvalue e _ _) _ [.loc _ _] => e.ty.quals.volatile = false ∧ e.ty.ty = .nullptr",
                 "  | .op (.conv .lvalue e _ _) _ [.loc _ _] => False")],
         test=(C_TESTS_SG, "nullptr_load_dead_ub")),
    dict(id="sg-nullptr-assign",
         what="Red.assignNullptr: only the constant nullptr is stored, not a converted null pointer constant",
         file=C_EXPR,
         hunks=[("      NullVal v → NoConflict [f₁, f₂] → m.Store .ptr", "      v = .int 0 → NoConflict [f₁, f₂] → m.Store .ptr")],
         test=(C_TESTS_SG, "nullptr_assign")),
    dict(id="sg-nullptr-cmp",
         what="Red.cmpNullptr: nullptr == nullptr is 0",
         file=C_EXPR,
         hunks=[("        (.val (.int (if o == .eq then 1 else 0)) (f₁ ++ f₂)) m",
                 "        (.val (.int (if o == .ne then 1 else 0)) (f₁ ++ f₂)) m")],
         test=(C_TESTS_SG, "nullptr_cmp")),
    dict(id="sg-nullptr-init",
         what="Step.initNullptr: the stored representation is the integer 0 (no pointer encoding)",
         file=C_STEP,
         hunks=[("      m.Initialise .ptr L.target.pointer.align (.blk b off) (.ptr (.addr 0)) b off m' →",
                 "      m.Initialise .ptr L.target.pointer.align (.blk b off) (.int 0) b off m' →")],
         test=(C_TESTS_SG, "nullptr_init")),
    dict(id="sg-intptradd-noconv",
         what="Red.intPtrAdd: the pointer is stored without its conversion back to the integer's type",
         file=C_EXPR,
         hunks=[("      m₂.Store c al p z b off m₃ → ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, .plain⟩ →\n      (∀ q₀ f,",
                 "      m₂.Store c al p (.ptr q') b off m₃ → ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, .plain⟩ →\n      (∀ q₀ f,")],
         test=(C_TESTS_SG, "intPtrAdd_step")),
    dict(id="sg-slice-intptradd",
         what="NodeInSlice: GNU i += p into a _Bool is outside the slice",
         file=C_EXPR,
         hunks=[("        (fc = .pointerToInt ∨ fc = .toBool)", "        (fc = .pointerToInt)")],
         test=(C_TESTS_SG, "intPtrAdd_dead_ub")),
    dict(id="sg-pragma",
         what="Step.pragmaS: a pragma is a break",
         file=C_STEP,
         hunks=[("pragmaNoop d = true → Step (.stmt (.pragma d) k a stk m) none (.stmt .null k a stk m)",
                 "pragmaNoop d = true → Step (.stmt (.pragma d) k a stk m) none (.stmt .break k a stk m)")],
         test=(C_TESTS_SG, "pragma_noop")),
    dict(id="sg-init-indet",
         what="Step.initIndet: a declaration reached again zeroes its object",
         file=C_STEP,
         hunks=[("(m.update b (Mem.setBytes blk 0 (List.replicate n .undef))))",
                 "(m.update b (Mem.setBytes blk 0 (List.replicate n (.int 0)))))")],
         test=(C_TESTS_SG, "init_indet")),
    dict(id="sg-range-order",
         what="Step.initStore: a store reading a range temporary may run before the one setting it",
         file=C_STEP,
         hunks=[("      (∀ st ∈ steps.take i, stepsShareTemp a.rangeTemp (.store path e) st = false) →",
                 "      (∀ st ∈ steps.take i, stepsShareTemp (fun _ => false) (.store path e) st = false) →")],
         test=(C_TESTS_SG, "range_temp_order")),
    dict(id="sg-range-name",
         what="isRangeTempVar: the frontend's temporaries are not recognised",
         file=C_SG,
         hunks=[('  v.source.isEmpty && v.name.startsWith "__range."', '  v.source.isEmpty && v.name.startsWith "__rng."')],
         test=(C_TESTS_SG, "rVar_temp")),
    dict(id="sg-noreturn",
         what="Linked.NoreturnFn: the function's own declarations do not count",
         file=C_STEP,
         hunks=[("  f.noreturn = true ∨ (f.linkage = .external ∧", "  False ∨ (f.linkage = .external ∧")],
         test=(C_TESTS_SG, "noreturn_ret_ub")),
    dict(id="sg-noreturn-cross",
         what="Linked.NoreturnFn: another unit's _Noreturn declaration does not count",
         file=C_STEP,
         hunks=[("∃ d ∈ L.funDecls ⟨none, f.symbol⟩, d.2.noreturn = true)",
                 "∃ d ∈ L.funDecls ⟨none, f.symbol⟩, d.2.noreturn = true ∧ False)")],
         test=(C_TESTS_SG, "noreturn_cross_unit")),
    dict(id="sg-noreturn-ext",
         what="Step.extRetNoreturnUB: a return from an external _Noreturn function is not undefined",
         file=C_STEP,
         hunks=[("      (∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true) →",
                 "      (∃ d ∈ L.funDecls ⟨none, f⟩, d.2.noreturn = true ∧ False) →")],
         test=(C_TESTS_SG, "noreturn_ext_ret_ub")),
    dict(id="sg-slice-tobool-nullptr",
         what="ConvInSlice: nullptr_t to _Bool is outside the slice",
         file=C_VAL,
         hunks=[("  | .toBool => IsScalar T src ∨ src = .nullptr",
                 "  | .toBool => IsScalar T src")],
         test=(C_TESTS_SG, "nullptr_conv")),
    dict(id="sg-slice-null-nullptr",
         what="ConvInSlice: a null pointer constant to nullptr_t is outside the slice",
         file=C_VAL,
         hunks=[("  | .nullToPointer => (∃ q, dst = .pointer q) ∨ dst = .nullptr",
                 "  | .nullToPointer => (∃ q, dst = .pointer q)")],
         test=(C_TESTS_SG, "nullptr_conv")),
    dict(id="sg-nullptr-placed",
         what="RedUB.nullptrAccess: only the current placement (angelic placement)",
         file=C_EXPR,
         hunks=[("NullptrRedex r → Mem.RevealMore m m₁ →", "NullptrRedex r → m₁ = m →")],
         test=(C_TESTS_SG, "nullptr_load_placement_ub")),
    dict(id="sg-noreturn-ext-abi",
         what="Step.extRetNoreturnUB: a malformed return (no ABI result) is undefined, not the environment's violation",
         file=C_STEP,
         hunks=[("(.extRet r ops) → m.EnvOps E.imageArea ops m₁ → OfAbiRet L m₁ rt.ty r m₂ v →",
                 "(.extRet r ops) → m.EnvOps E.imageArea ops m₁ → (OfAbiRet L m₁ rt.ty r m₂ v ∨ True) →")],
         test=(C_TESTS_SG, "noreturn_ext_bad_ret")),
    dict(id="sg-nullptr-zero-vol",
         what="Step.initZeroVol: a volatile nullptr_t subobject's zero is a volatile write",
         file=C_STEP,
         hunks=[(".Reveal b m₁ base → sty.ty ≠ .nullptr →", ".Reveal b m₁ base → (sty.ty = .nullptr → True) →")],
         test=(C_TESTS_SG, "nullptr_zero_vol_none")),
    dict(id="sg-nullptr-rep",
         what="Red.loadNullptr: any value read represents nullptr",
         file=C_EXPR,
         hunks=[("      m.Load (.int X.L.target.pointer.size false) X.L.target.pointer.align p b off m' (.int 0) →",
                 "      (∃ v, m.Load (.int X.L.target.pointer.size false) X.L.target.pointer.align p b off m' v) →")],
         test=(C_TESTS_SG, "nullptr_load_bad_rep_ub")),
    dict(id="sg-nullptr-init-ub",
         what="Step.initNullptrUB: a nullptr_t initialiser without a value is not undefined",
         file=C_STEP,
         hunks=[("ty.ty = .nullptr → ty.quals.volatile = false → ¬ NullVal v →\n      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong",
                 "ty.ty = .nullptr → ty.quals.volatile = false → False →\n      Step (.expr (.val v fp) (.init b off ty) k a stk m) none .wrong")],
         test=(C_TESTS_SG, "nullptr_init_void_ub")),
    dict(id="sg-pragma-fenv",
         what="pragmaNoop: #pragma STDC FENV_ACCESS ON is a no-op",
         file=C_SG,
         hunks=[('!(["FENV_ACCESS", "FENV_ROUND", "FENV_DEC_ROUND"].contains n)',
                 '!(["FENV_ROUND", "FENV_DEC_ROUND"].contains n)')],
         test=(C_TESTS_SG, "pragma_fenv_stuck")),
    dict(id="sg-pragma-word",
         what="pragmaWords: only a space separates words (a tab inside STDC FENV_ACCESS makes it a no-op)",
         file=C_SG,
         hunks=[("    if c == '(' || c.isWhitespace then", "    if c == '(' || c == ' ' then")],
         test=(C_TESTS_SG, "pragma_fenv_stuck")),
    dict(id="sg-slice-intptradd-fun",
         what="NodeInSlice: i += p with p a function pointer is in the slice (GNU's function-pointer arithmetic undefined)",
         file=C_EXPR,
         hunks=[("∃ q, r.ty.ty = .pointer q ∧ ∀ f, q.ty ≠ .function f", "∃ q, r.ty.ty = .pointer q")],
         test=(C_TESTS_SG, "intPtrAdd_funPtr_out")),
    dict(id="sg-intptradd-funptr",
         what="Red.intPtrAdd: a function-pointer operand with an object's provenance steps",
         file=C_EXPR,
         hunks=[("      (∀ q₀ f, r.ty.ty = .pointer q₀ → q₀.ty ≠ .function f) →", "      True →")],
         test=(C_TESTS_SG, "intPtrAdd_funPtr_no_step")),
    dict(id="sg-cast-ptr-same",
         what="Conv.castPtr: only types tyCompat relates (a pointer to an atomic type is stuck)",
         file=C_VAL,
         hunks=[("  | castPtr {src dst q p} : src = .pointer q → (CType.same src dst = true ∨ tyCompat src dst = true) →",
                 "  | castPtr {src dst q p} : src = .pointer q → (False ∨ tyCompat src dst = true) →")],
         test=(C_TESTS_SG, "cast_ptr_identity_atomic")),
    dict(id="sg-intptradd-read",
         what="Red.intPtrAdd: the read of l is not in the conflict check (i += (i = 0, p) is defined)",
         file=C_EXPR,
         hunks=[("accessOf X.L.target l.ty = some (c, al) → CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, .plain⟩ f₂ →\n"
                 "      m.Load c al p b off m₁ (.int x)",
                 "accessOf X.L.target l.ty = some (c, al) → NoConflict [f₁, f₂] →\n"
                 "      m.Load c al p b off m₁ (.int x)")],
         test=(C_TESTS_SG, "intPtrAdd_read_conflict_ub")),
    dict(id="sg-intptradd-call",
         what="Red.intPtrAdd: the read of l conflicts with a write a call settled (i += g(i = 1) is undefined)",
         file=C_EXPR,
         hunks=[("accessOf X.L.target l.ty = some (c, al) → CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, .plain⟩ f₂ →\n"
                 "      m.Load c al p b off m₁ (.int x)",
                 "accessOf X.L.target l.ty = some (c, al) → NoConflict [f₁ ++ [⟨false, b, off, c.size, false, false, .plain⟩], f₂] →\n"
                 "      m.Load c al p b off m₁ (.int x)")],
         test=(C_TESTS_SG, "intPtrAdd_after_call")),
]

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
