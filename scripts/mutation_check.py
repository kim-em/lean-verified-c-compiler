"""Mutation checks of the semantics' regression tests (PLAN.md,
*Validation*: mutation testing of the semantics and the target lifting).

Each mutation is a small textual change to a definition of the source
semantics (`VerifiedCCSpec/Spike/Mem.lean`, `Lang.lean`) or of the target
lifting (`VerifiedCCSpec/Target/X64/Machine.lean`, `Lift.lean`), paired with the regression test
that must reject it. For each mutation the script copies the repository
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

Usage: python3 -I scripts/mutation_check.py [-j N] [--full] [--keep] [--list] [ID...]
(see scripts/mutation-check.sh). The mutations are documented in
docs/design/MUTATIONS.md.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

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
                ("exact he a)", "exact he _)")],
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
                ("exact ⟨o, .readOk h ho⟩", "exact ⟨o, .readOk trivial ho⟩")],
         test=(TGTTESTS, "read_refused")),
    dict(id="lift-write-unchecked",
         what="Out.writeOk: the write permission premise becomes `True`, so a refused write may "
              "still continue (arity kept; Out.exists passes `trivial`) (reviews 10, 12)",
         file=LIFT,
         hunks=[("| writeOk {span ok o} : P.write span → Out P (ok ()) o →",
                 "| writeOk {span ok o} : True → Out P (ok ()) o →"),
                ("exact ⟨o, .writeOk h ho⟩", "exact ⟨o, .writeOk trivial ho⟩")],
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
                ("exact ⟨o, .execOk h ho⟩", "exact ⟨o, .execOk trivial ho⟩")],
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
                ("exact he a)", "exact he _)")],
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
         hunks=[("  | .ptr p => m.ptrTruth (m.norm p)\n  | _ => none", "  | .ptr p => m.ptrTruth (m.norm p)\n  | _ => some false")],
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
         hunks=[("      (E.contract f).allowed log args hist (.extRet r ops) → m.EnvOps E.imageArea ops m₁ →",
                 "      True → m.EnvOps E.imageArea ops m₁ →")],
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
         hunks=[("Passable m v → Plug e (.hole fp) (.val v fp.settle) e'", "Passable m v → Plug e (.hole fp) (.val v fp) e'")],
         test=(C_TESTS_R1, "call_return_settles")),
    dict(id="c-r1-incdec-clash",
         what="Red.incDec: the update is not checked against side effects in the operand (a[a[0]++]++ is defined)",
         file=C_EXPR,
         hunks=[("b off m₂ → ¬ WriteClash fp ⟨true, b, off, c.size, false⟩ →", "b off m₂ → True →")],
         test=(C_TESTS_R1, "incdec_clash_ub")),
    dict(id="c-r1-ptrincdec-clash",
         what="Red.ptrIncDec: the update is not checked against side effects in the operand",
         file=C_EXPR,
         hunks=[("      ¬ WriteClash fp ⟨true, b, off, 8, false⟩ →\n", "      True →\n")],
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
         hunks=[("      NoConflict [f₁ ++ [⟨false, b, off, c.size, false⟩], f₂] → m.Load c al p b off m₁ x →",
                 "      NoConflict [f₁, f₂] → m.Load c al p b off m₁ x →")],
         test=(C_TESTS_R2, "compound_read_conflict_ub")),
    dict(id="c-r2-ptrcompound-read",
         what="Red.ptrCompound: the read of the left operand is not in the conflict check",
         file=C_EXPR,
         hunks=[("NoConflict [f₁ ++ [⟨false, b, off, 8, false⟩], f₂] →", "NoConflict [f₁, f₂] →")],
         test=(C_TESTS_R2, "ptr_compound_read_conflict_ub")),
    dict(id="c-r2-callin-ub-event",
         what="Step.callInUB: a callback whose parameters cannot be placed is undefined before its event",
         file=C_STEP,
         hunks=[("      Step (.wait stk m) (some (.callIn f args ops)) .wrong", "      Step (.wait stk m) none .wrong")],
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
         hunks=[("      m.Resolve (m.norm p) n al b off →\n      Red X (.op (.conv .arrayDecay e)",
                 "      (m.Resolve (m.norm p) n al b off ∨ True) →\n      Red X (.op (.conv .arrayDecay e)")],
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
         hunks=[("        L.CompatBy d'.1 d.1 (paramsCompatIn · d'.2.type.params (d.2.2.params.toList.map (·.incoming)))",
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

# --- Milestone 3, lane B ---
CFG_SEM = "VerifiedCC/IR/Cfg/Sem.lean"
CFG_TESTS = "VerifiedCC/IR/Cfg/SemTests.lean"
MUTATIONS += [
    dict(id="cfg-branch-swap",
         what="Step.branch: a nonzero condition takes the second edge",
         file=CFG_SEM,
         hunks=[("Take R gs a (if b then t else f) blk a'", "Take R gs a (if b then f else t) blk a'")],
         test=(CFG_TESTS, "branch_takes_true")),
    dict(id="cfg-branch-indet",
         what="Step.branchUB: only a false condition is undefined, so a branch on an indeterminate value is not",
         file=CFG_SEM,
         hunks=[("R.eval (a.ctx gs) a.temps c = some v → C.truth m v = none) →",
                 "R.eval (a.ctx gs) a.temps c = some v → C.truth m v = some false) →")],
         test=(CFG_TESTS, "branch_undef_ub")),
    dict(id="cfg-edge-noargs",
         what="Act.enter: an edge's arguments are not passed to the target block's parameters",
         file=CFG_SEM,
         hunks=[("{ a with temps := a.temps.setAll (blk.params.zip vs) }", "{ a with temps := a.temps }")],
         test=(CFG_TESTS, "edge_simultaneous")),
    dict(id="cfg-alloc-order",
         what="Step.alloc: a new scope's instances go after the older live instances, so a return frees "
              "the outer scopes first, unlike the C semantics",
         file=CFG_SEM,
         hunks=[("live := bs ++ a.live }", "live := a.live ++ bs }")],
         test=(CFG_TESTS, "alloc_scope_first")),
    dict(id="cfg-alloc-noplace",
         what="AllocSlots: no placement condition, so an object of 2^64 bytes gets an instance",
         file=CFG_SEM,
         hunks=[("(∃ pl, Mem.Consistent (m.alloc d.size d.align (.object d.writable)).1 pl) →\n      AllocSlots f",
                 "True →\n      AllocSlots f")],
         test=(CFG_TESTS, "alloc_unplaceable_ub")),
    dict(id="cfg-free-noop",
         what="Step.free: the instances stay alive in memory",
         file=CFG_SEM,
         hunks=[("stk (m.freeAll (a.instances ss)))", "stk m)")],
         test=(CFG_TESTS, "free_kills")),
    dict(id="cfg-ret-nofree",
         what="Step.retInternal: returning into a caller does not end the callee's slot instances",
         file=CFG_SEM,
         hunks=[("(.run body term (a'.setDst dst v) stk (m.freeAll a.live))", "(.run body term (a'.setDst dst v) stk m)")],
         test=(CFG_TESTS, "ret_frees_live")),
    dict(id="cfg-retval-undef",
         what="retVal: ret none returns an indeterminate value from a function with a result, so falling "
              "off the end of a non-void function is undefined in its caller (C11 6.9.1p12 makes only a use "
              "of the value undefined)",
         file=CFG_SEM,
         hunks=[("  | none => some .void", "  | none => some (if a.fn.sig.ret = none then .void else .undef)")],
         test=(CFG_TESTS, "ret_none_nonvoid_defined")),
    dict(id="cfg-retout-free-first",
         what="Step.retOut: the activation's objects die before the value is converted, so returning the "
              "address of a local to the environment is undefined",
         file=CFG_SEM,
         hunks=[("ToAbiRet m a.fn.sig.ret v m₁ x → (m₁.freeAll a.live).ExposeClosure [v] m₃",
                 "ToAbiRet (m.freeAll a.live) a.fn.sig.ret v m₁ x → m₁.ExposeClosure [v] m₃")],
         test=(CFG_TESTS, "retOut_local_exposed")),
    dict(id="cfg-call-noframe",
         what="CallStep.internal: the caller is not suspended (no frame), so the callee's return does not "
              "come back to it",
         file=CFG_SEM,
         hunks=[("(Act.start u fn σ bs) (.internal dst body term a :: stk) m')", "(Act.start u fn σ bs) stk m')")],
         test=(CFG_TESTS, "call_internal_silent")),
    dict(id="cfg-extcall-silent",
         what="CallStep.external: a call to the environment makes no event",
         file=CFG_SEM,
         hunks=[("CallStep log a dst f sig args body term stk m (some (.extCall sym abis))",
                 "CallStep log a dst f sig args body term stk m none")],
         test=(CFG_TESTS, "call_external_event")),
    dict(id="cfg-extret-nodst",
         what="Step.extRet: an external call's result is not stored in its destination",
         file=CFG_SEM,
         hunks=[("(.run body term (a.setDst dst v) stk m₂)", "(.run body term a stk m₂)")],
         test=(CFG_TESTS, "extRet_sets_dst")),
    dict(id="cfg-sym-static",
         what="symOfRef: an internal-linkage symbol is shared across the units",
         file=CFG_SEM,
         hunks=[("if r.internal then ⟨some u, r.name⟩ else ⟨none, r.name⟩", "⟨none, r.name⟩")],
         test=(CFG_TESTS, "syms_shared_and_static")),
]

LIN = "VerifiedCC/Compile/Linearise.lean"
LIN_TESTS = "VerifiedCC/Compile/LineariseTests.lean"
MUTATIONS += [
    dict(id="lin-seq-order",
         what="linearise: seq a b runs b before a",
         file=LIN,
         hunks=[("    let r := go b env k s\n    go a env r.1 r.2", "    let r := go a env k s\n    go b env r.1 r.2")],
         test=(LIN_TESTS, "lin_straight_line")),
    dict(id="lin-loop-noback",
         what="linearise: a loop's body falls through to the code after the loop (no back edge)",
         file=LIN,
         hunks=[("let tb := go body (.target l.1 :: env) ([], goto h.1) h.2", "let tb := go body (.target l.1 :: env) ([], goto l.1) h.2")],
         test=(LIN_TESTS, "lin_loop")),
    dict(id="lin-ite-swap",
         what="linearise: ite c a b runs b when c is nonzero",
         file=LIN,
         hunks=[("(([], .branch c ⟨la.1, []⟩ ⟨lb.1, []⟩), lb.2)", "(([], .branch c ⟨lb.1, []⟩ ⟨la.1, []⟩), lb.2)")],
         test=(LIN_TESTS, "lin_loop")),
    dict(id="lin-scope-nofree",
         what="linearise: falling through the end of a scope does not free its slots",
         file=LIN,
         hunks=[("(.free ss :: k.1, k.2)", "(k.1, k.2)")],
         test=(LIN_TESTS, "lin_loop")),
    dict(id="lin-exit-depth",
         what="exitTail: exit n leaves only the innermost construct, whatever n",
         file=LIN,
         hunks=[("  | .target _ :: env, n + 1, acc => exitTail env n acc", "  | .target l :: _, n + 1, acc => (freeOf acc, goto l)")],
         test=(LIN_TESTS, "lin_continue_break")),
    dict(id="lin-exit-order",
         what="exitTail: an exit frees the outer scopes before the inner ones",
         file=LIN,
         hunks=[("exitTail env n (acc ++ ss)", "exitTail env n (ss ++ acc)")],
         test=(LIN_TESTS, "lin_exit_frees")),
]

# --- Milestone 3, lane A ---
LC_EXPR = "VerifiedCC/IR/Expr/Sem.lean"
LC_INSTR = "VerifiedCC/IR/Instr/Sem.lean"
LC_SYN = "VerifiedCC/IR/Lc.lean"
LC_SEM = "VerifiedCC/IR/Lc/Sem.lean"
LC_TESTS = "VerifiedCC/IR/Lc/SemTests.lean"
MUTATIONS += [
    dict(id="lc-bin-unsigned",
         what="Expr.eval: binary operators ignore the type's signedness (signed overflow is defined)",
         file=LC_EXPR,
         hunks=[("      | some x, some y => (intArith op.op s w.n x y).map .int\n      | _, _ => none\n  | _, .shift",
                 "      | some x, some y => (intArith op.op false w.n x y).map .int\n      | _, _ => none\n  | _, .shift")],
         test=(LC_TESTS, "lc_add_overflow_ub")),
    dict(id="lc-const-unsigned",
         what="constVal: a constant is read unsigned whatever its type",
         file=LC_EXPR,
         hunks=[("if s then v.toInt else v.toNat", "if s then v.toNat else v.toNat")],
         test=(LC_TESTS, "lc_const_signedness")),
    dict(id="lc-conv-nowrap",
         what="convTo: a conversion to a signed type keeps an out-of-range value",
         file=LC_EXPR,
         hunks=[("if s then wrapS w.n v else wrapU w.n v", "if s then v else wrapU w.n v")],
         test=(LC_TESTS, "lc_conv_wraps")),
    dict(id="lc-indet-zero",
         what="asInt: an indeterminate operand reads as 0, so arithmetic on it is defined",
         file=LC_EXPR,
         hunks=[("  | some (.int v) => some v\n  | _ => none", "  | some (.int v) => some v\n  | _ => some 0")],
         test=(LC_TESTS, "lc_indet_operand_ub")),
    dict(id="lc-shift-countsign",
         what="Expr.eval: a shift is performed with the count's signedness, not the left operand's",
         file=LC_EXPR,
         hunks=[("  | _, .shift (w := w) (s := s) op a n =>", "  | _, .shift (w := w) (s' := s) op a n =>")],
         test=(LC_TESTS, "lc_shift_count_type")),
    dict(id="lc-ptradd-unscaled",
         what="InstrStep.ptrAdd: the offset is not scaled by the element size",
         file=LC_INSTR,
         hunks=[("      m.PtrAdd (m.norm q) (n * scale) q' →", "      m.PtrAdd (m.norm q) n q' →")],
         test=(LC_TESTS, "lc_ptrAdd_scaled")),
    dict(id="lc-store-chunk",
         what="InstrStep.store: every store writes a pointer-sized chunk",
         file=LC_INSTR,
         hunks=[("      e.eval X ρ = some v → m.Store (Cfg.chunkOf t) al q v b off m' →", "      e.eval X ρ = some v → m.Store .ptr al q v b off m' →")],
         test=(LC_TESTS, "lc_store_load")),
    dict(id="lc-exit-nofree",
         what="Cont.exitOut: an exit does not free the slot instances of the scopes it leaves",
         file=LC_SEM,
         hunks=[("  | n, .scope bs k => (k.exitOut n).map fun (bs', k') => (bs ++ bs', k')",
                 "  | n, .scope bs k => (k.exitOut n).map fun (bs', k') => (bs', k')")],
         test=(LC_TESTS, "lc_exit_frees")),
    dict(id="lc-exit-depth",
         what="Cont.exitOut: an exit leaves only loops, passing through blocks",
         file=LC_SEM,
         hunks=[("  | 0, .block k | 0, .loop _ k => some ([], k)\n",
                 "  | 0, .loop _ k => some ([], k)\n  | 0, .block k => k.exitOut 0\n")],
         test=(LC_TESTS, "lc_exit_frees")),
    dict(id="lc-scopes-order",
         what="Cont.scopes: a return frees the outer scopes first",
         file=LC_SEM,
         hunks=[("  | .scope bs k => bs ++ k.scopes", "  | .scope bs k => k.scopes ++ bs")],
         test=(LC_TESTS, "lc_scopes_order")),
    dict(id="lc-falloff-undef",
         what="Step.skipStop: falling off the end of a non-void function returns an indeterminate value, "
              "so the call is undefined in its caller (C11 6.9.1p12 makes only a use of the value undefined)",
         file=LC_SEM,
         hunks=[("(.ret .void .stop a stk m)", "(.ret (if a.fn.sig.ret.isNone then .void else .undef) .stop a stk m)")],
         test=(LC_TESTS, "lc_fall_off_void")),
    dict(id="lc-symref-global",
         what="symOfRef: every reference is global, so two units' static objects are one",
         file=LC_SEM,
         hunks=[("def symOfRef (u : Nat) (g : SymRef) : Sym := if g.internal then ⟨some u, g.name⟩ else ⟨none, g.name⟩",
                 "def symOfRef (u : Nat) (g : SymRef) : Sym := if g.internal then ⟨none, g.name⟩ else ⟨none, g.name⟩")],
         test=(LC_TESTS, "lc_resolve")),
    dict(id="lc-ok-exit",
         what="Stmt.check: an exit may leave one construct more than encloses it",
         file=LC_SYN,
         hunks=[("  | .exit n => decide (n < depth)", "  | .exit n => decide (n ≤ depth)")],
         test=(LC_TESTS, "lc_ok_exit_depth")),
    dict(id="lc-ok-bound-once",
         what="Func.check: a slot may be bound by both the parameters and a scope",
         file=LC_SYN,
         hunks=[("  bound.Nodup && bound.all (· ∈ ids)", "  bound.all (· ∈ ids)")],
         test=(LC_TESTS, "lc_ok_slot_once")),
    dict(id="lc-ok-callsig",
         what="Instr.sigOk: a call's arguments need not have the parameter types",
         file=LC_SYN,
         hunks=[("  | .call dst _ sig args => args.map (·.1) == sig.params &&", "  | .call dst _ sig args => args.length == sig.params.length &&")],
         test=(LC_TESTS, "lc_ok_accepts")),
]

# --- Milestone 3, lane B (round 2: symbol order, Cfg.lts, Linearise.correct) ---
CFG_LTS = "VerifiedCC/IR/Cfg/Lts.lean"
CFG_LTS_TESTS = "VerifiedCC/IR/Cfg/LtsTests.lean"
MUTATIONS += [
    dict(id="lin-syms-dropped",
         what="linearise: the unit's symbol list is not copied, so the linearised units have no symbols",
         file=LIN,
         hunks=[("{ target := u.target, syms := u.syms, globals := u.globals,", "{ target := u.target, globals := u.globals,")],
         test=(LIN_TESTS, "lin_syms_order")),
    dict(id="cfg-syms-old-order",
         what="Cfg.syms: globals, then declared, then defined functions, not the C semantics' source order",
         file=CFG_SEM,
         hunks=[("C.dedup (gs.zipIdx.flatMap fun (g, u) => g.syms.map (symOfRef u))",
                 "C.dedup (gs.zipIdx.flatMap fun (g, u) => g.globals.map (symOfRef u ·.name) ++ "
                 "g.decls.map (symOfRef u ·.name) ++ g.funcs.map (symOfRef u ·.name))")],
         test=(LIN_TESTS, "lin_syms_order")),
    dict(id="cfg-free-noerase",
         what="eraseEach: a freed instance stays in the live list, so the return frees it again",
         file=CFG_SEM,
         hunks=[("  | b :: bs => eraseEach (l.erase b) bs", "  | b :: bs => eraseEach l bs")],
         test=(CFG_TESTS, "free_kills")),
    dict(id="lin-exit-nofree",
         what="freeOf: an exit frees none of the scopes it leaves",
         file=LIN,
         hunks=[("  | ss => [.free ss]", "  | _ => []")],
         test=(LIN_TESTS, "lin_exit_frees")),
    dict(id="cfg-lts-rules",
         what="Cfg.lts: no instruction has a step (not lane A's rules)",
         file=CFG_LTS,
         hunks=[(":= ltsWith instrSem gs E", ":= ltsWith { instrSem with exec := fun _ _ _ _ _ _ => False } gs E")],
         test=(CFG_LTS_TESTS, "lts_set_step")),
]

# --- Milestone 3, lane C ---
FLAT_EXPR = "VerifiedCC/IR/Expr/Flat.lean"
FLAT_CFG = "VerifiedCC/IR/Cfg/Flat.lean"
FLAT_TESTS = "VerifiedCC/Bridge/FlatTests.lean"
FLAT_MEM = "VerifiedCC/Bridge/FlatMem.lean"
LAYOUT = "VerifiedCC/Bridge/Layout.lean"
MUTATIONS += [
    dict(id="flat-signed-overflow",
         what="Expr.feval: signed integer + is computed unsigned, so INT_MAX + 1 wraps",
         file=FLAT_EXPR,
         hunks=[("let r ← C.intArith op.op s w.n (ival s x) (ival s y)",
                 "let r ← C.intArith op.op false w.n (ival s x) (ival s y)")],
         test=(FLAT_TESTS, "feval_add_overflow")),
    dict(id="flat-conv-zext",
         what="Expr.feval: a signed source is zero-extended by a conversion",
         file=FLAT_EXPR,
         hunks=[("pure (BitVec.ofInt w'.n (ival s x))", "pure (BitVec.ofInt w'.n (ival false x))")],
         test=(FLAT_TESTS, "feval_conv_sign")),
    dict(id="flat-store-reserved",
         what="storeBytes: a program store may overwrite reserved frame bytes (the return address)",
         file=FLAT_CFG,
         hunks=[("if touches R a bs.length || touches W a bs.length then none",
                 "if false || touches W a bs.length then none")],
         test=(FLAT_TESTS, "store_retaddr_wrong")),
    dict(id="flat-reserved-none",
         what="FAct.reserved: no frame byte is reserved, so the environment may read a return address",
         file=FLAT_CFG,
         hunks=[("decide (a.sp ≤ x ∧ x < a.base) && !a.inSlot x", "decide (a.sp ≤ x ∧ x < a.base) && false")],
         test=(FLAT_TESTS, "env_read_reserved_bad")),
    dict(id="flat-owned-stack",
         what="Owned: the stack is not the units', so the environment may allocate over it",
         file=FLAT_CFG,
         hunks=[("(FL.stackLo - 16 ≤ x ∧ x < FL.top) ∨", "False ∨")],
         test=(FLAT_TESTS, "env_alloc_stack_bad")),
    dict(id="flat-callin-room",
         what="Step.callInFault: a call-in faults only below the stack, not when the frame does not fit",
         file=FLAT_CFG,
         hunks=[("sp' < FL.stackLo + fl.size →", "sp' < FL.stackLo →")],
         test=(FLAT_TESTS, "callIn_low_faults")),
    dict(id="flat-callee-base",
         what="CallStep.internal: the callee's frame starts at the caller's frame base, over the caller's frame",
         file=FLAT_CFG,
         hunks=[("(.run ⟨u, fn, fl, frameBase a.sp, a.sp, FTemps.zero, a.heap⟩",
                 "(.run ⟨u, fn, fl, a.base, a.sp, FTemps.zero, a.heap⟩")],
         test=(FLAT_TESTS, "internal_call_base")),
    dict(id="flat-ptrdiff-order",
         what="FAct.instr ptrDiff: the distance from the first operand to the second",
         file=FLAT_CFG,
         hunks=[("BitVec.ofInt 64 (((v.toNat : Int) - w.toNat) / scale)", "BitVec.ofInt 64 (((w.toNat : Int) - v.toNat) / scale)")],
         test=(FLAT_TESTS, "ptrDiff_dist")),
    dict(id="flat-store-readonly",
         what="storeBytes: a program store may write a read-only object the units define",
         file=FLAT_CFG,
         hunks=[("if touches R a bs.length || touches W a bs.length then none", "if touches R a bs.length || false then none")],
         test=(FLAT_TESTS, "store_readonly_wrong")),
    dict(id="flat-env-write-readonly",
         what="EnvBadOps.writeBad: the environment may write the units' read-only objects",
         file=FLAT_MEM,
         hunks=[("  | writeBad {m a v ops} : R a ∨ W a ∨ m a = none →", "  | writeBad {m a v ops} : R a ∨ False ∨ m a = none →")],
         test=(FLAT_TESTS, "env_write_readonly_bad")),
    dict(id="flat-env-read-unmapped",
         what="EnvBadOps.readBad: an environment read of unmapped memory is not a violation",
         file=FLAT_MEM,
         hunks=[("  | readBad {m a v ops} : R a ∨ m a = none →", "  | readBad {m a v ops} : R a →")],
         test=(FLAT_TESTS, "env_read_unmapped_bad")),
]

# --- Milestone 3, lane A3: Lc and Cfg follow the C semantics' second review ---
MUTATIONS += [
    dict(id="lc-idle-free",
         what="Step.envIdle: the environment may compute silently only where the call's contract allows "
              "divergence (PR 21's second review: it computes silently whatever the contract says)",
         file=LC_SEM,
         hunks=[("  | envIdle {f args hist rt dst k a stk m} :\n",
                 "  | envIdle {f args hist rt dst k a stk m} : (E.contract f).diverge log args hist →\n")],
         test=(LC_TESTS, "lc_idle_needs_contract")),
    dict(id="cfg-idle-free",
         what="Step.envIdle: the environment may compute silently only where the call's contract allows "
              "divergence (PR 21's second review: it computes silently whatever the contract says)",
         file=CFG_SEM,
         hunks=[("  | envIdle {f args hist rt dst body term a stk m} :\n",
                 "  | envIdle {f args hist rt dst body term a stk m} : (E.contract f).diverge log args hist →\n")],
         test=(CFG_TESTS, "idle_needs_contract")),
]

# --- Milestone 3, lane A3: pointer-to-integer conversion, every placement (RedUB.ptrToIntRange) ---
MUTATIONS += [
    dict(id="lc-ptrtoint-some-placement",
         what="InstrStep.ptrToInt: defined when the placement chosen fits, though another placement does not",
         file=LC_INSTR,
         hunks=[("      (∀ m'' a', m.PtrToInt (m.norm pv) m'' a' → Sty.IntFits w s a'.toNat) →",
                 "      Sty.IntFits w s a.toNat →")],
         test=(LC_TESTS, "lc_ptrToInt_high_placement_ub")),
    dict(id="lc-ptrtoint-never",
         what="InstrStep.ptrToInt: never defined",
         file=LC_INSTR,
         hunks=[("      (∀ m'' a', m.PtrToInt (m.norm pv) m'' a' → Sty.IntFits w s a'.toNat) →",
                 "      False →")],
         test=(LC_TESTS, "lc_ptrToInt_placed")),
]

# --- Milestone 3, lane C2: exit and abort carry the environment's operations ---
MUTATIONS += [
    dict(id="flat-exit-ops-unchecked",
         what="Flat.EnvWrong: an exit or abort with impermissible operations is not a violation",
         file="VerifiedCC/IR/Cfg/Flat.lean",
         hunks=[("  | .exit _ ops | .abort ops => EnvRespBad gs FL stk sp m h ops\n", "")],
         test=("VerifiedCC/Bridge/FlatTests.lean", "exit_read_reserved_bad")),
]

# --- Milestone 3, lane C2: a call into an unknown name checks the operations first ---
MUTATIONS += [
    dict(id="flat-callin-unknown-ops-unchecked",
         what="Flat.EnvWrong: a call in at an unknown address is a violation whatever the operations",
         file="VerifiedCC/IR/Cfg/Flat.lean",
         hunks=[("(∃ m', EnvResp gs FL stk sp m h ops m' ∧ findByAddr gs FL fa = none) ∨", "findByAddr gs FL fa = none ∨")],
         test=("VerifiedCC/Bridge/FlatTests.lean", "callIn_unknown_impossible")),
]


# --- Milestone 3, lane D ---
MX_SEM = "VerifiedCC/Backend/X64/Mx/Sem.lean"
MX_TESTS = "VerifiedCC/Backend/X64/Mx/SemTests.lean"
SEL = "VerifiedCC/Backend/X64/Select.lean"
SEL_TESTS = "VerifiedCC/Backend/X64/Mx/SelectTests.lean"
MUTATIONS += [
    dict(id="mx-write32-keeps",
         what="Regs.setW: a 32-bit write keeps the upper half instead of zero-extending",
         file=MX_SEM,
         hunks=[("Regs := ρ.set r (v.setWidth 64)",
                 "Regs := ρ.set r (if w = .b32 then (ρ r &&& 0xFFFFFFFF00000000) ||| v.setWidth 64 else v.setWidth 64)")],
         test=(MX_TESTS, "add32_zero_extends")),
    dict(id="mx-write8-keeps",
         what="Regs.setW: an 8- or 16-bit write keeps the other bits (x86's own partial writes)",
         file=MX_SEM,
         hunks=[("Regs := ρ.set r (v.setWidth 64)",
                 "Regs := ρ.set r (if w.n < 32 then (ρ r &&& ~~~ (BitVec.allOnes w.n).setWidth 64) ||| v.setWidth 64 else v.setWidth 64)")],
         test=(MX_TESTS, "mov8_zero_extends")),
    dict(id="mx-write8-sext",
         what="Regs.setW: a write sign-extends",
         file=MX_SEM,
         hunks=[("Regs := ρ.set r (v.setWidth 64)", "Regs := ρ.set r (v.signExtend 64)")],
         test=(MX_TESTS, "mov8_zero_extends")),
    dict(id="mx-div-zero",
         what="exec .div: division by zero is defined",
         file=MX_SEM,
         hunks=[("      if d = 0 then .wrong", "      if False then .wrong")],
         test=(MX_TESTS, "div_zero_wrong")),
    dict(id="mx-sdiv-overflow",
         what="exec .div: the overflowing signed quotient is defined",
         file=MX_SEM,
         hunks=[("else if signed ∧ n = BitVec.intMin w.n", "else if False ∧ n = BitVec.intMin w.n")],
         test=(MX_TESTS, "sdiv_overflow_wrong")),
    dict(id="mx-shift-mask",
         what="shiftMask: counts are masked modulo the width (not modulo 32 below 64 bits)",
         file=MX_SEM,
         hunks=[("(c.setWidth 8).toNat % (if w = .b64 then 64 else 32)", "(c.setWidth 8).toNat % w.n")],
         test=(MX_TESTS, "shl8_wide")),
    dict(id="mx-cond-l-unsigned",
         what="Cond.eval: `l` compares unsigned",
         file=MX_SEM,
         hunks=[("  | .l, x, y => x.slt y", "  | .l, x, y => x.ult y")],
         test=(MX_TESTS, "setcc_signed")),
    dict(id="mx-reserved-slots",
         what="Act.reserved: the slots are reserved too",
         file=MX_SEM,
         hunks=[("decide (x < a.base) && !a.inSlot x", "decide (x < a.base) && true")],
         test=(MX_TESTS, "store_slot_ok")),
    dict(id="mx-reserved-none",
         what="Act.reserved: nothing is reserved (the return address is the program's)",
         file=MX_SEM,
         hunks=[("  decide (a.sp ≤ x) && decide (x < a.base) && !a.inSlot x",
                 "  false && decide (a.sp ≤ x) && decide (x < a.base) && !a.inSlot x")],
         test=(MX_TESTS, "store_retaddr_wrong")),
    dict(id="mx-readonly-none",
         what="readOnly: no byte is read-only",
         file=MX_SEM,
         hunks=[("    g.readOnly && g.init.isSome && match", "    false && g.init.isSome && match")],
         test=(MX_TESTS, "env_write_readonly_envBad")),
    dict(id="mx-ofbytes-be",
         what="ofBytes: big-endian",
         file=MX_SEM,
         hunks=[("def ofBytes (bs : List (BitVec 8)) : BitVec 64 := Flat.ofBytes 64 bs",
                 "def ofBytes (bs : List (BitVec 8)) : BitVec 64 := Flat.ofBytes 64 bs.reverse")],
         test=(MX_TESTS, "load_le")),
    dict(id="mx-slot-above",
         what="baseVal: a slot is at B + off instead of B - off",
         file=MX_SEM,
         hunks=[("fun off => BitVec.ofNat 64 (a.base - off)", "fun off => BitVec.ofNat 64 (a.base + off)")],
         test=(MX_TESTS, "lea_slot")),
    dict(id="mx-argsfit-width",
         what="argsFit: argument widths are not checked",
         file=MX_SEM,
         hunks=[("  | (w, _) :: ps, .mk n _ :: vs => n == w.n && argsFit ps vs", "  | (w, _) :: ps, .mk n _ :: vs => argsFit ps vs")],
         test=(MX_TESTS, "callIn_wrong_width_envBad")),
    dict(id="mx-env-write-reserved-bad",
         what="EnvRespBad: the reserved bytes are not protected from the environment (no violation)",
         file=MX_SEM,
         hunks=[("    EnvBadOps (fun x => stkReserved stk x = true) (fun _ => False)",
                 "    EnvBadOps (fun _ => False) (fun _ => False)")],
         test=(MX_TESTS, "env_write_retaddr_envBad")),
    dict(id="mx-env-write-reserved-ok",
         what="EnvResp: the environment may write a reserved byte",
         file=MX_SEM,
         hunks=[("    EnvOps (fun x => stkReserved stk x = true) (fun _ => False)",
                 "    EnvOps (fun _ => False) (fun _ => False)")],
         test=(MX_TESTS, "env_write_retaddr_not_ok")),
    dict(id="mx-callfault-guard",
         what="Step.callFault: the guard below stackLo is not counted",
         file=MX_SEM,
         hunks=[("argsFit fn.params (abiArgs a.regs args) = true → frameBase a.sp < FL.stackLo + fr.size →\n"
                 "      Step (.run a (.call f args ret :: is) t stk m) none .fault",
                 "argsFit fn.params (abiArgs a.regs args) = true → frameBase a.sp < fr.size →\n"
                 "      Step (.run a (.call f args ret :: is) t stk m) none .fault")],
         test=(MX_TESTS, "callInt_fault")),
    dict(id="mx-retout-value",
         what="Step.retOut: the returned value is not the register's",
         file=MX_SEM,
         hunks=[("(some (.retOut (v.map fun (w, r) => .mk w.n (low w (a.regs r)))))",
                 "(some (.retOut (v.map fun (w, r) => .mk w.n (low w (a.regs r + 1)))))")],
         test=(MX_TESTS, "inc_trace")),
    dict(id="sel-cmp-lt-unsigned",
         what="cmpCond: a signed < is selected as an unsigned comparison",
         file=SEL,
         hunks=[("  | .lt => if s then .l else .b", "  | .lt => .b")],
         test=(SEL_TESTS, "cmp_signed_l")),
    dict(id="sel-shr-logical",
         what="selExpr: a signed >> is selected as a logical shift",
         file=SEL,
         hunks=[("        | .shr => if s then .sar else .shr", "        | .shr => .shr")],
         test=(SEL_TESTS, "shr_signed_sar")),
    dict(id="sel-conv-zero",
         what="selExpr: a widening conversion of a signed value zero-extends",
         file=SEL,
         hunks=[("(ia ++ [.movx (if s then .sign else .zero) w d oa]", "(ia ++ [.movx .zero w d oa]")],
         test=(SEL_TESTS, "conv_widen_sign")),
    dict(id="sel-div-rem-swapped",
         what="selExpr: division keeps the remainder",
         file=SEL,
         hunks=[("          let q := if op = .div then some d else none\n          let r := if op = .div then none else some d",
                 "          let q := if op = .div then none else some d\n          let r := if op = .div then some d else none")],
         test=(SEL_TESTS, "div_tile")),
    dict(id="sel-ptradd-unscaled",
         what="selInstr .ptrAdd: the offset is not scaled",
         file=SEL,
         hunks=[(".alu .imul .b64 t rn (.imm (BitVec.ofNat 64 scale))", ".alu .imul .b64 t rn (.imm 1)")],
         test=(SEL_TESTS, "ptrAdd_scales")),
    dict(id="sel-ptrcmp-signed",
         what="selInstr .ptrCmp: pointers compare signed",
         file=SEL,
         hunks=[("(cmpCond false op) (tempReg x) rp oq", "(cmpCond true op) (tempReg x) rp oq")],
         test=(SEL_TESTS, "ptrCmp_unsigned")),
    dict(id="sel-entry-store-width",
         what="entryBlock: an argument is stored as one byte",
         file=SEL,
         hunks=[(".store (Mx.width p.1.2) { base := .slot p.1.1 }", ".store .b8 { base := .slot p.1.1 }")],
         test=(SEL_TESTS, "inc_select")),
    dict(id="sel-tempreg-untyped",
         what="tempReg: temporaries of different types share a register",
         file=SEL,
         hunks=[("⟨3 * (9 * x.idx + styCode t)⟩", "⟨3 * (9 * x.idx)⟩")],
         test=(SEL_TESTS, "regs_disjoint")),
    dict(id="sel-entry-label-clash",
         what="entryLabel: the new entry block reuses the highest label",
         file=SEL,
         hunks=[("(f.blocks.map (·.1)).foldl max 0 + 1", "(f.blocks.map (·.1)).foldl max 0")],
         test=(SEL_TESTS, "all_select_ok")),
    dict(id="sel-arg-unsigned",
         what="selArgs: every call argument is marked unsigned, so emission zero-extends a signed char",
         file=SEL,
         hunks=[("(ie ++ is, ⟨Mx.width t, stySigned t, r⟩ :: rs, k₂)", "(ie ++ is, ⟨Mx.width t, false, r⟩ :: rs, k₂)")],
         test=(SEL_TESTS, "call_args_signedness")),
    dict(id="mx-env-alloc-owned",
         what="EnvResp: an environment allocation over the units' memory is refused (Mx is permissive there)",
         file=MX_SEM,
         hunks=[("    EnvOps (fun x => stkReserved stk x = true) (fun _ => False)",
                 "    EnvOps (fun x => stkReserved stk x = true) (fun _ => True)")],
         test=(MX_TESTS, "env_alloc_mapped_ok")),
    dict(id="sel-ptrdiff-no-mask",
         what="selInstr .ptrDiff: the distance is divided without the sign mask (wrong for p < q)",
         file=SEL,
         hunks=[(".alu .xor .b64 y d (.reg mk)", ".alu .xor .b64 y d (.imm 0)")],
         test=(SEL_TESTS, "ptrDiff_tile_floor")),
    dict(id="mx-noaddr-stuck",
         what="Res.ofOption: an undeclared slot or a symbol without an address is stuck, not undefined",
         file=MX_SEM,
         hunks=[("  | some x => .ok x\n  | none => .wrong", "  | some x => .ok x\n  | none => .stuck")],
         test=(SEL_TESTS, "undeclared_slot_wrong")),
    dict(id="flat-private-heap",
         what="FlatLayout.Private: the environment's live allocations are private to it (it may change them unlisted)",
         file=LAYOUT,
         hunks=[("¬ (∃ s n b, (s, n) ∈ syms ∧ FL.symAddr s = some b ∧ b ≤ a ∧ a < b + n) ∧ ¬ Flat.InRanges h a",
                 "¬ (∃ s n b, (s, n) ∈ syms ∧ FL.symAddr s = some b ∧ b ≤ a ∧ a < b + n)")],
         test=(FLAT_TESTS, "env_scribble_alloc_kept")),
    dict(id="flat-heap-norecord",
         what="heapAfter: an allocation is not recorded",
         file=FLAT_MEM,
         hunks=[("  | h, .alloc a n :: ops => heapAfter ((a, a + n) :: h) ops",
                 "  | h, .alloc _ _ :: ops => heapAfter h ops")],
         test=(FLAT_TESTS, "heap_records")),
    dict(id="flat-scribble-none",
         what="Scribble: the environment may not change its private bytes",
         file=FLAT_MEM,
         hunks=[("(¬ (lo ≤ a ∧ a < sp) → ¬ Pv a → m' a = m a)", "(¬ (lo ≤ a ∧ a < sp) → m' a = m a)")],
         test=(FLAT_TESTS, "env_scribble_private_ok")),
    dict(id="mx-retout-noheap",
         what="Step.retOut: the environment resumes with no live allocation (the activation's are forgotten)",
         file=MX_SEM,
         hunks=[("        (.wait stk m' a.outSP a.heap)", "        (.wait stk m' a.outSP [])")],
         test=(MX_TESTS, "retOut_value_heap")),
    dict(id="mx-envresp-noheap",
         what="Mx.EnvResp: the live allocations are private to the environment before its operations",
         file=MX_SEM,
         hunks=[("  ∃ m₁ m₂, Scribble (FL.Private (symsOf P) h) FL.stackLo sp m m₁ ∧",
                 "  ∃ m₁ m₂, Scribble (FL.Private (symsOf P) []) FL.stackLo sp m m₁ ∧")],
         test=(MX_TESTS, "env_scribble_alloc_kept")),
]

# --- Milestone 3, lane D2: Mx exit and abort carry the environment's operations ---
MUTATIONS += [
    dict(id="mx-exit-ops-unchecked",
         what="Mx.EnvWrong: an exit or abort with impermissible operations is not a violation",
         file=MX_SEM,
         hunks=[("  | .exit _ ops | .abort ops => EnvRespBad P FL stk sp m h ops\n", "")],
         test=(MX_TESTS, "exit_write_retaddr_envBad")),
]

# --- Milestone 3, lane D2: the environment's output and input in flat and Mx ---
MUTATIONS += [
    dict(id="flat-envops-no-output",
         what="Flat.EnvOps: the environment's output is never permitted",
         file=FLAT_MEM,
         hunks=[("  | output {m m' fd v ops} : EnvOps R O W m ops m' → EnvOps R O W m (.output fd v :: ops) m'\n", "")],
         test=(FLAT_TESTS, "exit_output_halts")),
    dict(id="flat-envbadops-no-output",
         what="Flat.EnvBadOps: a violation after output is not a violation",
         file=FLAT_MEM,
         hunks=[("  | output {m fd v ops} : EnvBadOps R O W m ops → EnvBadOps R O W m (.output fd v :: ops)\n", "")],
         test=(FLAT_TESTS, "output_read_reserved_bad")),
]

# --- Milestone 3, lane D2: a `ret none` of a non-void function returns any bits (flat, Mx) ---
MUTATIONS += [
    dict(id="flat-ret-missing-wrong",
         what="Flat.FStep.retWrong: a `ret none` of a non-void function is undefined",
         file="VerifiedCC/IR/Cfg/Flat.lean",
         hunks=[("      (¬ ∃ t x, v = none ∧ a.fn.sig.ret = some t ∧ ∀ c dst rest term stk', stk = .internal c dst rest term :: stk' →\n"
                 "          (setDst c.temps dst (some ⟨t, x⟩)).isSome) →\n", "")],
         test=(FLAT_TESTS, "ret_missing_not_wrong")),
    dict(id="flat-ret-missing-zero",
         what="Flat.FStep.retOutMissing: a `ret none` of a non-void function returns 0",
         file="VerifiedCC/IR/Cfg/Flat.lean",
         hunks=[("(some (.retOut (some (FVal.abi ⟨t, x⟩))))", "(some (.retOut (some (FVal.abi ⟨t, x &&& 0⟩))))")],
         test=(FLAT_TESTS, "ret_missing_any")),
    dict(id="mx-ret-missing-none",
         what="Mx.Step.retOut: a `ret none` of a non-void function returns no value",
         file=MX_SEM,
         hunks=[("      (v = none → a.fn.sig.ret = none) → FrameMem a.sp a.base m m' →",
                 "      True → FrameMem a.sp a.base m m' →")],
         test=(MX_TESTS, "retOut_missing_some")),
    dict(id="mx-ret-missing-zero",
         what="Mx.Step.retOutMissing: a `ret none` of a non-void function returns 0",
         file=MX_SEM,
         hunks=[("(some (.retOut (some (.mk (width t).n y))))", "(some (.retOut (some (.mk (width t).n (y &&& 0)))))")],
         test=(MX_TESTS, "retOut_heap")),
]

# --- Milestone 3, lane C3: Mx's call into an unknown name checks the operations first (as Flat) ---
MUTATIONS += [
    dict(id="mx-callin-unknown-ops-unchecked",
         what="Mx.EnvWrong: a call in at an unknown address is a violation whatever the operations",
         file=MX_SEM,
         hunks=[("(∃ m', EnvResp P FL stk sp m h ops m' ∧ findByAddr P FL fa = none) ∨", "findByAddr P FL fa = none ∨")],
         test=(MX_TESTS, "callIn_unknown_impossible")),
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
         hunks=[("  | .array (.mk t _ _) _ => ((elemSize T cs t).getD 1, (elemAlign T cs t).getD 1)",
                 "  | .array (.mk t _ _) _ => (0, (elemAlign T cs t).getD 1)")],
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
         hunks=[("body.params = #[] ∧\n    d.type.ret.ty = .int .int ∧ d.type.variadic = false",
                 "body.params = #[] ∧\n    True ∧ d.type.variadic = false")],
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
         hunks=[("(some (.extCall g (argVals sig.args s.data.regs)))",
                 "(some (.extCall g (argVals (sig.args.map fun _ => 64) s.data.regs)))")],
         test=(OPEN_TESTS, "extCall_widths")),
    dict(id="open-ret-width",
         what="Step.extRet: the result is all of rax, also for a void function",
         file=OPEN,
         hunks=[("(some (.extRet (retVal w d'.regs.rax) ops))", "(some (.extRet (retVal (some 64) d'.regs.rax) ops))")],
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
         hunks=[("    if f.linkage == .external && f.type.prototyped && (S.funDefs ⟨none, f.symbol⟩).isEmpty &&",
                 "    if f.linkage == .external && f.type.prototyped &&")],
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
         hunks=[('def mainEntry : Entry := ⟨"main", "main", ⟨[], some 32⟩⟩', 'def mainEntry : Entry := ⟨"main", "main", ⟨[], some 64⟩⟩')],
         test=(OPEN_TESTS, "boot_calls_main")),
]

# --- Milestone 3, lane A4: Lc after the C semantics' third review ---
MUTATIONS += [
    dict(id="lc-envstep-free",
         what="Step.envStep: the environment may make operations during a call whatever its contract says",
         file=LC_SEM,
         hunks=[("  | envStep {f args hist rt dst k a stk m ops m₁} : (E.contract f).allowed log args hist (.envStep ops) →",
                 "  | envStep {f args hist rt dst k a stk m ops m₁} : True →")],
         test=(LC_TESTS, "lc_envStep_needs_contract")),
    dict(id="lc-extret-no-log",
         what="Step.extRet: the contract sees an empty trace, not the execution's",
         file=LC_SEM,
         hunks=[("      (E.contract f).allowed log args hist (.extRet r ops) → m.EnvOps E.imageArea ops m₁ →",
                 "      (E.contract f).allowed [] args hist (.extRet r ops) → m.EnvOps E.imageArea ops m₁ →")],
         test=(LC_TESTS, "lc_contract_sees_log")),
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
         hunks=[("    (x.size = 1 ∧ y.off ≤ x.off ∧ x.off < y.off + y.size) ∨ (y.size = 1 ∧ x.off ≤ y.off ∧ y.off < x.off + x.size))",
                 "    False)")],
         test=(C_TESTS_R4, "char_alias_conflicts")),
    dict(id="c-r4-char-alias-span",
         what="Touch.Same: any two accesses to one block are to one scalar, so distinct array elements conflict",
         file=C_EXPR,
         hunks=[("∨ (y.size = 1 ∧ x.off ≤ y.off ∧ y.off < x.off + x.size))", "∨ x.blk = x.blk)")],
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
         hunks=[("    functions := p.functions.filter fun f => !funPrunable sys f || kept.contains f.symbol",
                 "    functions := p.functions.filter fun f => !funPrunable sys f")],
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

# --- Milestone 3, lane G3 (Open after PR 10 review 4, lane E's findings) ---
MUTATIONS += [
    dict(id="open-callin-addr",
         what="Step.callIn: the event carries address 0, not the address of the entry called",
         file=OPEN,
         hunks=[("(some (.callIn pc.toBitVec.toNat (argVals e.sig.args d'.regs) ops))",
                 "(some (.callIn 0 (argVals e.sig.args d'.regs) ops))")],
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
         hunks=[("if f.linkage == .external && f.type.prototyped && (S.funDefs", "if f.linkage == .external && (S.funDefs")],
         test=(OPEN_TESTS, "iface_old_decl")),
    dict(id="open-objs-none",
         what="ifaceOf: the declared objects are not listed, so objsFit asks nothing",
         file=OPEN,
         hunks=[("objs := objsOf S, objAligns", "objs := [], objAligns")],
         test=(OPEN_TESTS, "iface_used_decl")),
]

# --- Milestone 3, lane A5: Lc and Cfg after the C semantics' fourth review ---
MUTATIONS += [
    dict(id="lc-r4-idle-bad",
         what="Lc Step.envIdleBad restored: silent divergence the contract forbids is a finite contract violation",
         file=LC_SEM,
         hunks=[("      Step (.wait (.pending f args hist rt dst k a :: stk) m) none (.wait (.pending f args hist rt dst k a :: stk) m)\n",
                 "      Step (.wait (.pending f args hist rt dst k a :: stk) m) none (.wait (.pending f args hist rt dst k a :: stk) m)\n"
                 "  | envIdleBad {f args hist rt dst k a stk m} : ¬ (E.contract f).diverge log args hist →\n"
                 "      Step (.wait (.pending f args hist rt dst k a :: stk) m) none .envWrong\n")],
         test=(LC_TESTS, "lc_idle_forbidden_envBad")),
    dict(id="lc-r4-callin-addr",
         what="Lc CallInTarget: the callee is not identified by its address",
         file=LC_SEM,
         hunks=[("  ∃ b blk f, m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ blk.addr = some fa ∧\n"
                 "    blk.kind = .function (some u) f ∧ funcIn us u f = some fn",
                 "  ∃ b blk f, m.blocks b = some blk ∧ blk.alive ∧ blk.shared ∧ True ∧\n"
                 "    blk.kind = .function (some u) f ∧ funcIn us u f = some fn")],
         test=(LC_TESTS, "lc_callIn_by_address")),
    dict(id="cfg-r4-idle-bad",
         what="Cfg Step.envIdleBad restored: silent divergence the contract forbids is a finite contract violation",
         file=CFG_SEM,
         hunks=[("        (.wait (.pending f args hist rt dst body term a :: stk) m)\n  /-- During an external call, the environment makes operations",
                 "        (.wait (.pending f args hist rt dst body term a :: stk) m)\n"
                 "  | envIdleBad {f args hist rt dst body term a stk m} : ¬ (E.contract f).diverge log args hist →\n"
                 "      Step (.wait (.pending f args hist rt dst body term a :: stk) m) none .envWrong\n"
                 "  /-- During an external call, the environment makes operations")],
         test=(CFG_TESTS, "idle_forbidden_envBad")),
]

# --- Milestone 3, lane D3: flat and Mx on the fourth C semantics (call in by address, envStep) ---
MUTATIONS += [
    dict(id="flat-callin-any-addr",
         what="Cfg.findByAddr: the call in ignores the address (the first function the units define)",
         file=FLAT_CFG,
         hunks=[("(funcsOf gs).find? fun (u, fn) => FL.symAddr (symOfRef u fn.name) == some fa",
                 "(funcsOf gs).find? fun (_, _) => true")],
         test=(FLAT_TESTS, "callIn_decl_addr_bad")),
    dict(id="mx-callin-any-addr",
         what="Mx.findByAddr: the call in ignores the address (the first function the units define)",
         file=MX_SEM,
         hunks=[("(funcsOf P).find? fun (u, fn) => FL.symAddr (Cfg.symOfRef u fn.name) == some fa",
                 "(funcsOf P).find? fun (u, fn) => FL.symAddr (Cfg.symOfRef u fn.name) == some fa || true")],
         test=(MX_TESTS, "callIn_object_addr_envBad")),
    dict(id="flat-envstep-heap",
         what="Cfg.FStep.envStep: the operations' allocations are not recorded",
         file=FLAT_CFG,
         hunks=[("(.wait (.pending a dst ret f rest term :: stk) m' sp (heapAfter h ops))",
                 "(.wait (.pending a dst ret f rest term :: stk) m' sp h)")],
         test=(FLAT_TESTS, "envStep_alloc_heap")),
    dict(id="mx-envstep-heap",
         what="Mx.Step.envStep: the operations' allocations are not recorded",
         file=MX_SEM,
         hunks=[("(.wait (.pending a ret is t :: stk) m' sp (heapAfter h ops))",
                 "(.wait (.pending a ret is t :: stk) m' sp h)")],
         test=(MX_TESTS, "envStep_alloc_heap")),
    dict(id="flat-envstep-bad-unchecked",
         what="Cfg.EnvWrong: impermissible operations of an envStep are no violation",
         file=FLAT_CFG,
         hunks=[("""  | .envStep ops => ∃ a dst ret f rest term stk', stk = .pending a dst ret f rest term :: stk' ∧
      EnvRespBad gs FL stk sp m h ops""", "  | .envStep _ => False")],
         test=(FLAT_TESTS, "envStep_read_reserved_bad")),
    dict(id="mx-envstep-bad-unchecked",
         what="Mx.EnvWrong: impermissible operations of an envStep are no violation",
         file=MX_SEM,
         hunks=[("  | .envStep ops => ∃ a r rest t stk', stk = .pending a r rest t :: stk' ∧ EnvRespBad P FL stk sp m h ops",
                 "  | .envStep _ => False")],
         test=(MX_TESTS, "envStep_retaddr_envBad")),
]

# --- Milestone 3, lane D3: a program store writes only bytes known to be writable ---
MUTATIONS += [
    dict(id="mx-store-mapped",
         what="Mx exec .store: every mapped byte that is not read-only is writable (padding, foreign data)",
         file=MX_SEM,
         hunks=[("      let m' ← storeBytes R (fun x => !writable P FL a.heap x) m p (bytesOf w v)",
                 "      let m' ← storeBytes R (readOnly P FL) m p (bytesOf w v)")],
         test=(MX_TESTS, "store_padding_wrong")),
    dict(id="mx-writable-heap-syms",
         what="Mx.writable: an allocation of the environment makes the units' symbols writable",
         file=MX_SEM,
         hunks=[("    (inHeap h x && !(symsOf P).any fun (s, n) => covers (FL.symAddr s) n x)",
                 "    (inHeap h x && !(symsOf P).any fun (s, n) => covers (FL.symAddr s) n x && false)")],
         test=(MX_TESTS, "store_heap_over_rodata_wrong")),
    dict(id="mx-writable-no-heap",
         what="Mx.writable: the environment's live allocations are not writable",
         file=MX_SEM,
         hunks=[("    (inHeap h x && !(symsOf P).any fun (s, n) => covers (FL.symAddr s) n x)",
                 "    (false && !(symsOf P).any fun (s, n) => covers (FL.symAddr s) n x)")],
         test=(MX_TESTS, "store_heap_ok")),
    dict(id="mx-writable-no-globals",
         what="Mx.writable: the units' writable objects are not writable",
         file=MX_SEM,
         hunks=[("u.globals.any fun g => !g.readOnly && covers", "u.globals.any fun g => false && covers")],
         test=(MX_TESTS, "store_global_ok")),
    dict(id="mx-writable-defs-only",
         what="Mx.writable: an object the units only declare (the environment's) is not writable",
         file=MX_SEM,
         hunks=[("u.globals.any fun g => !g.readOnly && covers", "u.globals.any fun g => !g.readOnly && g.init.isSome && covers")],
         test=(MX_TESTS, "store_declared_ok")),
    dict(id="mx-writable-readonly",
         what="Mx.writable: read-only objects are writable",
         file=MX_SEM,
         hunks=[("u.globals.any fun g => !g.readOnly && covers", "u.globals.any fun g => covers")],
         test=(MX_TESTS, "store_rodata_wrong")),
    dict(id="mx-writable-no-stack",
         what="Mx.writable: the stack is not writable",
         file=MX_SEM,
         hunks=[("def writable (h : Heap) (x : Nat) : Bool :=\n  decide (FL.stackLo ≤ x ∧ x < FL.top) ||",
                 "def writable (h : Heap) (x : Nat) : Bool :=\n  false ||")],
         test=(MX_TESTS, "store_stack_ok")),
    dict(id="flat-store-mapped",
         what="Cfg.FStep.instr: every mapped byte that is not read-only is writable (padding, foreign data)",
         file=FLAT_CFG,
         hunks=[("      a.instr FL (runReserved a stk) (fun x => !writableB gs FL a.heap x) m i = none →",
                 "      a.instr FL (runReserved a stk) (readOnlyB gs FL) m i = none →")],
         test=(FLAT_TESTS, "store_padding_wrong")),
    dict(id="flat-store-heap-ignored",
         what="Cfg.FStep.instr: the running activation's live allocations are not passed (none is writable)",
         file=FLAT_CFG,
         hunks=[("      a.instr FL (runReserved a stk) (fun x => !writableB gs FL a.heap x) m i = some (temps, m') →",
                 "      a.instr FL (runReserved a stk) (fun x => !writableB gs FL [] x) m i = some (temps, m') →")],
         test=(FLAT_TESTS, "store_heap_ok")),
    dict(id="flat-writable-heap-syms",
         what="Cfg.writableB: an allocation of the environment makes the units' symbols writable",
         file=FLAT_CFG,
         hunks=[("    (inHeap h x && !(symsOf gs).any fun (s, n) => covers (FL.symAddr s) n x)",
                 "    (inHeap h x && !(symsOf gs).any fun (s, n) => covers (FL.symAddr s) n x && false)")],
         test=(FLAT_TESTS, "store_heap_over_rodata_wrong")),
    dict(id="flat-writable-no-globals",
         what="Cfg.writableB: the units' writable objects are not writable",
         file=FLAT_CFG,
         hunks=[("g.globals.any fun y => !y.readOnly && covers", "g.globals.any fun y => false && covers")],
         test=(FLAT_TESTS, "store_global_ok")),
    dict(id="flat-writable-defs-only",
         what="Cfg.writableB: an object the units only declare (the environment's) is not writable",
         file=FLAT_CFG,
         hunks=[("g.globals.any fun y => !y.readOnly && covers", "g.globals.any fun y => !y.readOnly && y.init.isSome && covers")],
         test=(FLAT_TESTS, "store_declared_ok")),
    dict(id="flat-writable-no-stack",
         what="Cfg.writableB: the stack is not writable",
         file=FLAT_CFG,
         hunks=[("def writableB (gs : List Unit) (FL : FlatLayout) (h : Heap) (x : Nat) : Bool :=\n  decide (FL.stackLo ≤ x ∧ x < FL.top) ||",
                 "def writableB (gs : List Unit) (FL : FlatLayout) (h : Heap) (x : Nat) : Bool :=\n  false ||")],
         test=(FLAT_TESTS, "store_stack_ok")),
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
         hunks=[("  | .conv .nullToPointer e => expr X e && isScalar e && qIsPtr ty",
                 "  | .conv .nullToPointer e => expr X e && qIsPtr ty")],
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

# --- Milestone 3, lane A8: const objects (C11 6.7.3p6, 6.7.9; C.localKind, Mem.Initialise) ---
LOWER = "VerifiedCC/Compile/Lower.lean"
MUTATIONS += [
    dict(id="lc-slot-kind",
         what="AllocSlots: a slot is allocated writable whatever its declaration (C's localKind makes a const "
              "object read-only)",
         file=LC_INSTR,
         hunks=[("      AllocSlots decls (σ.bind s (m.alloc d.size d.align (.object d.writable)).2) "
                 "(m.alloc d.size d.align (.object d.writable)).1 ss σ' m' bs →",
                 "      AllocSlots decls (σ.bind s (m.alloc d.size d.align (.object d.writable)).2) "
                 "(m.alloc d.size d.align).1 ss σ' m' bs →")],
         test=(LC_TESTS, "lc_slot_readonly")),
    dict(id="lc-init-store",
         what="InstrStep.init: an initialisation is a store, undefined on a read-only (const) object",
         file=LC_INSTR,
         hunks=[("m.Initialise (Cfg.chunkOf t) al q v b off m' → X.slot s = some b →",
                 "m.Store (Cfg.chunkOf t) al q v b off m' → X.slot s = some b →")],
         test=(LC_TESTS, "lc_init_const")),
    dict(id="lower-slot-writable",
         what="Lower.func: a const object's slot is declared writable",
         file=LOWER,
         hunks=[("writable := !C.constObj v.type } : SlotDecl)", "writable := true } : SlotDecl)")],
         test=(LOWER_TESTS, "lower_const_local")),
    dict(id="lower-init-as-store",
         what="Lower.initStep: an initialiser is lowered to a store (undefined on a const object)",
         file=LOWER,
         hunks=[("      emitI (.init addr v al)\n    pure st", "      emitI (.store addr v al)\n    pure st")],
         test=(LOWER_TESTS, "lower_const_local")),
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
    dict(id="lc-a7-pre-view",
         what="Lc CallStep.external: the precondition sees Mem.extDefs, which Lc does not keep",
         file=LC_SEM,
         hunks=[("(E.contract sym).pre log vs m.envView →", "(E.contract sym).pre log vs m →")],
         test=(LC_TESTS, "lc_ext_pre_blind")),
    dict(id="cfg-a7-pre-view",
         what="Cfg CallStep.external: the precondition sees Mem.extDefs, which Cfg does not keep",
         file=CFG_SEM,
         hunks=[("(E.contract sym).pre log vs m.envView →", "(E.contract sym).pre log vs m →")],
         test=(CFG_TESTS, "ext_pre_blind")),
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


# --- Milestone 3, lane A15: the facts of the first slice (RetsOK) ---
MUTATIONS += [
    dict(id="lower-ret-fnptr",
         what="Lower.func: a function returning a function pointer is lowered (its C result type does not "
              "lower to the lowered result type, RetsOK)",
         file=LOWER,
         hunks=[("    (if retFnPtr f.type.ret then none else sigOf? T f.type)", "    (sigOf? T f.type)")],
         test=(LOWER_TESTS, "lower_fnptr_ret")),
]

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

# --- Milestone 3, integration A: Lower.unit's declarations are the used ones (as unitRefs) ---
MUTATIONS += [
    dict(id="lower-unused-decl",
         what="Lower.unit: an unused function declaration (a header prototype) is kept in the unit's decls, "
              "and so reaches its interface",
         file=LOWER,
         hunks=[("    if f.body.isNone && (C.usedSyms P).contains f.symbol then", "    if f.body.isNone then")],
         test=(LOWER_TESTS, "lower_unused_decl")),
]

# --- Milestone 3, integration A: a const declaration is read-only in the lowered unit ---
MUTATIONS += [
    dict(id="lower-const-decl",
         what="Lower.global: a declaration of a const object keeps the frontend's placement flag (not read-only), "
              "so a store to it is defined in Mx where C's is undefined",
         file=LOWER,
         hunks=[("  let readOnly := C.constObj g.type && (g.readOnly || g.status == .declaration)\n",
                 "  let readOnly := C.constObj g.type && g.readOnly\n")],
         test=(LOWER_TESTS, "lower_const_decl")),
]

# --- Milestone 3, integration A: an init targets a current slot (the compiled init is a store) ---
MUTATIONS += [
    dict(id="lc-init-slot",
         what="InstrStep.init: an initialisation of any object, not only a current slot instance, is defined "
              "(an init of a read-only global would be defined in Lc/Cfg and refused by the flat store)",
         file=LC_INSTR,
         hunks=[("m.Initialise (Cfg.chunkOf t) al q v b off m' → X.slot s = some b →",
                 "m.Initialise (Cfg.chunkOf t) al q v b off m' →")],
         test=(LC_TESTS, "lc_init_not_slot")),
]

# --- Milestone 3, integration J: used declarations and call types are prototyped (Typed) ---
MUTATIONS += [
    dict(id="typed1-decl-proto",
         what="Typed.check: a used declaration need not be prototyped (the lowered declaration of an int g(); "
              "has no arguments, whatever the call's signature: Lc's ExtSigOK does not follow from C's check)",
         file=TYPED,
         hunks=[("    | none => !(C.usedSyms p).contains f.symbol || f.type.prototyped", "    | none => true")],
         test=(LOWER_TESTS, "typed_decl_proto")),
    dict(id="typed1-funtype-proto",
         what="Typed.funTypeOk: a function type need not be prototyped",
         file=TYPED,
         hunks=[("  f.prototyped && f.params.all (fun q => (QualType.slice? q).isSome) &&",
                 "  true && f.params.all (fun q => (QualType.slice? q).isSome) &&")],
         test=(LOWER_TESTS, "typed_funType_proto")),
]

# --- Milestone 3, lane E5: emission's checks (`unitChecks`, untrusted;
#     correctness assumes each, Proof/Emit/EmitChecks.lean) ---
EMIT = "VerifiedCC/Backend/X64/Emit.lean"
EMIT_TESTS = "VerifiedCC/Proof/Emit/Tests.lean"
MUTATIONS += [
    dict(id="emit-params-seven",
         what="unitChecks: a function may take seven parameters",
         file=EMIT,
         hunks=[("decide (f.params.length ≤ argRegs.length)", "decide (f.params.length ≤ argRegs.length + 1)")],
         test=(EMIT_TESTS, "seven_params_unchecked")),
    dict(id="emit-ret-width",
         what="retWidthOk: a return's width is not checked against the result type",
         file=EMIT,
         hunks=[("  | .ret (some (w, _)) => f.sig.ret.map (fun t => (Mx.width t).n) == some w.n",
                 "  | .ret (some (_, _)) => true")],
         test=(EMIT_TESTS, "ret_width_unchecked")),
    dict(id="emit-internal-call",
         what="callResolved: a call of an internal function the unit does not define passes",
         file=EMIT,
         hunks=[("  | .call f _ _ => !f.internal || u.funcs.any (·.name == f)", "  | .call _ _ _ => true")],
         test=(EMIT_TESTS, "undef_internal_unchecked")),
    dict(id="emit-instr-size0",
         what="dirPlaceable: an instruction of size zero (an encoding failure) is placeable",
         file=EMIT,
         hunks=[("  | .instr _ => decide (0 < d.size)", "  | .instr _ => true")],
         test=(EMIT_TESTS, "placeable_cases")),
    dict(id="emit-bytes-size0",
         what="dirPlaceable: nonempty data of size zero is placeable",
         file=EMIT,
         hunks=[("  | .byteArray b => d.size != 0 || b.isEmpty", "  | .byteArray _ => true")],
         test=(EMIT_TESTS, "placeable_cases")),
    dict(id="emit-word-size0",
         what="dirPlaceable: a nonzero-width word of size zero is placeable",
         file=EMIT,
         hunks=[("  | .word n _ => d.size != 0 || n == 0", "  | .word _ _ => true")],
         test=(EMIT_TESTS, "placeable_cases")),
    dict(id="emit-sections-unchecked",
         what="unitChecks: the model's directives are not checked",
         file=EMIT,
         hunks=[("  (sections.all fun s => s.dirs.all dirPlaceable)", "  (sections.all fun _ => true)")],
         test=(EMIT_TESTS, "placeable_cases")),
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
         hunks=[("L.pieces.any (fun p => p.foreign && p.kind != .text && decide (p.base ≤ a)",
                 "L.pieces.any (fun p => p.foreign && decide (p.base ≤ a)")],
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

# Integration round 3: the sections' alignment (`secAlign`, `ObjSection.align`)
# and the power-of-two check of defined objects' alignment (`globalAlignOk`).
MUTATIONS += [
    dict(id="emit-secalign-one",
         what="secAlign: every section has alignment 1",
         file=EMIT,
         hunks=[("    (fun a g => max a (2 ^ Nat.log2 g.align)) 1", "    (fun a _ => a) 1")],
         test=(EMIT_TESTS, "secAlign_cases")),
    dict(id="emit-global-align-unchecked",
         what="globalAlignOk: a defined object of any alignment passes",
         file=EMIT,
         hunks=[("  g.init.isNone || (decide (0 < g.align) && 2 ^ Nat.log2 g.align == g.align)",
                 "  g.init.isNone || true")],
         test=(EMIT_TESTS, "global_align_cases")),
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
         hunks=[("        if sig.args.length ≤ 6 then some (f.symbol, sig) else none", "        if true then some (f.symbol, sig) else none")],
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

# --- Milestone 3, lane E6: an external call agrees with the declarations
#     (Lc.ExtSigOK, untrusted IR semantics; C has it through ExtDefOK) ---
MUTATIONS += [
    dict(id="lc-e6-ext-sig",
         what="Lc CallStep.external: the call's signature need not be the declarations'",
         file=LC_SEM,
         hunks=[("CalleeBlock m v b (.function none sym) → ExtSigOK (us.map (·.decls)) sym sig →",
                 "CalleeBlock m v b (.function none sym) → True →")],
         test=(LC_TESTS, "lc_ext_sig_mismatch")),
    dict(id="cfg-e6-ext-sig",
         what="Cfg CallStep.external: the call's signature need not be the declarations'",
         file=CFG_SEM,
         hunks=[("      Lc.ExtSigOK (gs.map (·.decls)) sym sig → (E.contract sym).pre log vs m.envView →",
                 "      True → (E.contract sym).pre log vs m.envView →")],
         test=(CFG_TESTS, "ext_sig_mismatch")),
]

# --- Milestone 3, lane E6: Mx's indirect external call fits its declarations ---
MUTATIONS += [
    dict(id="mx-e6-declfits-args",
         what="Mx.declFits: the arguments' widths are not compared with the declaration's",
         file=MX_SEM,
         hunks=[("    (d.sig.params.map (fun t => (width t).n) == args.map (·.w.n) &&", "    (true &&")],
         test=(MX_TESTS, "declFits_cases")),
]

# --- Milestone 3, lane E6: at most six arguments per call and six
#     parameters per declaration (`unitChecks`, untrusted) ---
MUTATIONS += [
    dict(id="emit-e6-call-args",
         what="callArgsOk: a call may pass seven arguments",
         file=EMIT,
         hunks=[("  | .call _ args _ | .callInd _ args _ => decide (args.length ≤ argRegs.length)",
                 "  | .call _ args _ | .callInd _ args _ => decide (args.length ≤ argRegs.length + 1)")],
         test=(EMIT_TESTS, "seven_args_unchecked")),
    dict(id="emit-e6-decl-params",
         what="unitChecks: a declaration may have seven parameters",
         file=EMIT,
         hunks=[("  u.decls.all (fun d => decide (d.sig.params.length ≤ argRegs.length))",
                 "  u.decls.all (fun d => decide (d.sig.params.length ≤ argRegs.length + 1))")],
         test=(EMIT_TESTS, "seven_args_unchecked")),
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

# Lane E7: `Emit.symName` names a symbol of internal linkage only if its
# unit defines the label (5fc22a0).
MUTATIONS += [
    dict(id="emit-e7-symname-undefined",
         what="Emit.symName: an internal symbol is named tag.name whether or not its unit defines the label",
         file=EMIT,
         hunks=[("    if (o.tag ++ \".\" ++ s.name) ∈ o.labels then some (o.tag ++ \".\" ++ s.name) else none",
                 "    some (o.tag ++ \".\" ++ s.name)")],
         test=(EMIT_TESTS, "symName_internal_defined")),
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

# --- Milestone 3, lane A22: the lowered unit's globals are its used or defined objects ---
MUTATIONS += [
    dict(id="lower-unused-obj-decl",
         what="Lower.unit: an unused object declaration is a global of the lowered unit (no symbol of the link, "
              "unconstrained by C.Linked.WF: IfaceMx.sameSize, objLocalDef)",
         file=LOWER,
         hunks=[("    g.status != .declaration || (C.usedSyms P).contains g.symbol).mapM (global T P.composites)",
                 "    true || (C.usedSyms P).contains g.symbol).mapM (global T P.composites)")],
         test=(LOWER_TESTS, "lower_unused_obj_decl")),
]

# --- Milestone 3, lane A22: a direct external call has a declaration of its widths (unitChecks) ---
MUTATIONS += [
    dict(id="emit-call-declared",
         what="callDeclared: a direct call of an external function the unit does not define needs no declaration",
         file=EMIT,
         hunks=[("  | .call f args ret => f.internal || u.funcs.any (·.name == f) ||",
                 "  | .call f args ret => true || f.internal || u.funcs.any (·.name == f) ||")],
         test=(EMIT_TESTS, "undeclared_call_unchecked")),
    dict(id="emit-call-declared-widths",
         what="callDeclared: the declaration's parameter widths are not compared with the call's",
         file=EMIT,
         hunks=[("      u.decls.any fun d => d.name == f && d.sig.params.map (fun t => (Mx.width t).n) == args.map (·.w.n) &&",
                 "      u.decls.any fun d => d.name == f && true &&")],
         test=(EMIT_TESTS, "undeclared_call_unchecked")),
]

# The bridge's startup relation and invariant ask the loaded flat memory to
# map the stack, not the 16 bytes below it, which in a loaded image are the
# loader's unmapped guard (docs/design/MUTATIONS.md, *Milestone 3, the
# bridge's startup*).
BRIDGE_INIT_TESTS = "VerifiedCC/Bridge/InitTests.lean"
MUTATIONS += [
    dict(id="bridge-init-guard16",
         what="InitInv.stackMapped: the 16 bytes below the stack must be mapped too",
         file="VerifiedCC/Bridge/Init.lean",
         hunks=[("stackMapped : ∀ x, FL.stackLo ≤ x → x < FL.top → (f₀ x).isSome",
                 "stackMapped : ∀ x, FL.stackLo - 16 ≤ x → x < FL.top → (f₀ x).isSome")],
         test=(BRIDGE_INIT_TESTS, "guard_unmapped_init")),
    dict(id="bridge-inv-guard16",
         what="StackMapped: the 16 bytes below the stack must be mapped too",
         file="VerifiedCC/Bridge/Inv.lean",
         hunks=[("  ∀ x, FL.stackLo ≤ x → x < FL.top → (f x).isSome",
                 "  ∀ x, FL.stackLo - 16 ≤ x → x < FL.top → (f x).isSome")],
         test=(BRIDGE_INIT_TESTS, "guard_unmapped_stackMapped")),
]
MUTATIONS += [
    dict(id="reflabel-any-internal",
         what="refLabel: a name is internal if any entry of the unit is (not the first, as C.declLinkage)",
         file="VerifiedCC/Backend/X64/Emit.lean",
         hunks=[("  match u.globals.find? (·.name.name == n) with\n  | some g => g.name.internal\n  | none =>",
                 "  match u.globals.find? (fun g => g.name.name == n && g.name.internal) with\n  | some g => g.name.internal\n  | none =>")],
         test=("VerifiedCC/Backend/X64/RefLabelTests.lean", "refLabel_first")),
]

# --- Milestone 3, StartBlocksPiece: only a const object is read-only in the lowered unit ---
MUTATIONS += [
    dict(id="lower-readonly-nonconst",
         what="Lower.global: the frontend's readOnly flag makes any object read-only, also one whose type is not "
              "const (writable in C, C.objKind), so a defined store to it faults on the machine",
         file=LOWER,
         hunks=[("  let readOnly := C.constObj g.type && (g.readOnly || g.status == .declaration)\n",
                 "  let readOnly := g.readOnly || (C.constObj g.type && g.status == .declaration)\n")],
         test=(LOWER_TESTS, "lower_readonly_nonconst")),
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
         hunks=[("objs := objsOf S, objAligns := objAlignsOf S }", "objs := objsOf S, objAligns := [] }")],
         test=(OPEN_TESTS, "iface_incomplete_align")),
]

# --- PR 21, round 1: the compiled unit's writable objects reach the link
#     (Backend/X64/Emit.lean, Obj.lean) ---
OBJ = "VerifiedCCSpec/Target/X64/Obj.lean"
LINK_PIPE_TESTS = "VerifiedCC/Compile/LinkPipelineTests.lean"
MUTATIONS += [
    dict(id="emit-drop-writable",
         what="Emit.emit: the object's writable metadata is dropped (a declared non-const object links "
              "against a foreign .rodata definition)",
         file=EMIT,
         hunks=[("tag := o.unitTag, writable := e.writable }", "tag := o.unitTag, writable := [] }")],
         test=(LINK_PIPE_TESTS, "rw_main_writable_link")),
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
    dict(id="cunit-drop-align",
         what="CUnit.unitOfObj: the compiled sections' alignment is not carried to the check",
         file="Driver/CUnit.lean",
         hunks=[("dirs := s.dirs, align := s.align }", "dirs := s.dirs }")],
         test=("tests/lean/DriverTests.lean", "unitOfObj_align")),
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
    dict(id="cunit-iface-empty",
         what="CUnit.ifaceOfTagged: the C units' sources are dropped, so the linked-image check asks nothing of the "
              "foreign definitions of their declarations",
         file="Driver/CUnit.lean",
         hunks=[("units := srcs.map (·.1) }", "units := [] }")],
         test=("tests/lean/DriverTests.lean", "ifaceOfC_objs")),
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
         hunks=[("      OfAbiRet L m₁ rt.ty r m₂ v → Plug e (.hole fp) (.val v fp.settle) e' →\n"
                 "      Step (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet r ops))",
                 "      OfAbiRet L m rt.ty r m₂ v → Plug e (.hole fp) (.val v fp.settle) e' →\n"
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
    dict(id="cunit-tag-stem",
         what="CUnit.tagOf: the tag is the file's stem only, so a/io.c and b/io.c get one tag",
         file="Driver/CUnit.lean",
         hunks=[("\"unit\") ++ \"_\" ++ String.ofList (Nat.toDigits 16 (hash path).toNat)", "\"unit\")")],
         test=("tests/lean/DriverTests.lean", "tagOf_distinct")),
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
DTESTS = "tests/lean/DriverTests.lean"
CCTESTS = "tests/lean/CompiledLoadedTests.lean"
MUTATIONS += [
    dict(id="cunit-tag-chars",
         what="CUnit.sanitizeTag: characters outside letters, digits and _ are kept (d-x stays d-x)",
         file="Driver/CUnit.lean",
         hunks=[("c.toNat < 128 || c == '_' then c else '_'", "c.toNat < 128 || c == '_' then c else c")],
         test=(DTESTS, "tag_sanitized")),
    dict(id="cunit-tag-prefix",
         what="CUnit.sanitizeTag: a tag starting with a digit or __vcc_ gets no u_ prefix",
         file="Driver/CUnit.lean",
         hunks=[('!t.startsWith "__vcc_" then t else "u_" ++ t', '!t.startsWith "__vcc_" then t else t')],
         test=(DTESTS, "tag_sanitized")),
    dict(id="cunit-unique-tag",
         what="CUnit.uniqueTag: a second unit of one stem gets the same tag",
         file="Driver/CUnit.lean",
         hunks=[("if !used.contains t then t else", "if true then t else")],
         test=(DTESTS, "unique_tag")),
    dict(id="cunit-foreign-arity",
         what="CUnit.foreignOf: every foreign function's contract has arity 0",
         file="Driver/CUnit.lean",
         hunks=[("arity := sig.args.length", "arity := 0")],
         test=(DTESTS, "foreign_arities")),
    dict(id="cunit-reject-reasons",
         what="intakeMessage (CUnit.errorMessage): compileUnit's rejection reasons are not reported",
         file="Driver/Frontend.lean",
         hunks=[("(rs.toList.map (·.render) ++", "((rs.toList.map (·.render)).take 0 ++")],
         test=(DTESTS, "rejection_reported")),
    dict(id="build-frame-pointer",
         what="verifiedUnhonoured: -fomit-frame-pointer refused, -fno-omit-frame-pointer accepted (the backend keeps none)",
         file="Driver/Build.lean",
         hunks=[("c.omitFramePointer == some false then", "c.omitFramePointer == some true then")],
         test=(DTESTS, "verified_refusals")),
    dict(id="build-require-check",
         what="linkRefusal: -fvcc-require-image-check does not refuse a link with the C library",
         file="Driver/Build.lean",
         hunks=[("else if o.requireImageCheck && !isFreestanding o then", "else if false then")],
         test=(DTESTS, "link_refusals")),
    dict(id="build-free-pie",
         what="linkRefusal: -nostdlib -pie (a PIE the check does not read) is not refused",
         file="Driver/Build.lean",
         hunks=[('isFreestanding o && effectivePie o.items == some true', 'false && effectivePie o.items == some true')],
         test=(DTESTS, "link_refusals")),
    dict(id="build-freestanding",
         what="isFreestanding: a -nostdlib link is not taken for freestanding (so not checked)",
         file="Driver/Build.lean",
         hunks=[('hasDriverFlag o.items "-nostdlib"', 'hasDriverFlag o.items "-nostdlib-x"')],
         test=(DTESTS, "link_refusals")),
    dict(id="build-host-eager",
         what="dynLinkFlags (hostLinkArgs): a link with the host C library binds lazily (no -z now), outside the dynamic image check's scope",
         file="Driver/CheckImage.lean",
         hunks=[('def dynLinkFlags : List String := ["-no-pie", "-Wl,-z,now", "-Wl,--emit-relocs"]', 'def dynLinkFlags : List String := ["-no-pie", "-Wl,--emit-relocs"]')],
         test=(DTESTS, "host_link_args")),
]

# Integration K: the intake's one decision (Compile.sourceCheck) gives
# -fsyntax-only and compilation the same diagnostics.
MUTATIONS += [
    dict(id="cunit-error-differs",
         what="CUnit.errorMessage: compilation's diagnostic of a rejected unit differs from -fsyntax-only's (intakeMessage)",
         file="Driver/CUnit.lean",
         hunks=[("  intakeMessage path e\n", "  intakeMessage (path ++ \" \") e\n")],
         test=(DTESTS, "intake_agrees")),
]

# Integration K, after lane D: the driver checks default links with the
# host C library; only the user's -pie, -static and -z lazy are not.
MUTATIONS += [
    dict(id="build-unchecked-lazy",
         what="uncheckedReason: the user's -z lazy is not recognised (the check would run on a lazily bound image)",
         file="Driver/Build.lean",
         hunks=[('if k == "lazy" then true else', 'if k == "lazy-x" then true else')],
         test=(DTESTS, "link_refusals")),
    dict(id="build-unchecked-wl",
         what="zKeywords: the -z keywords of -Wl, and -Xlinker are not read",
         file="Driver/Build.lean",
         hunks=[('    (ldArgs items).filterMap fun a => if a.name? == some "-z" then a.value? else none',
                 '    ([] : List Arg).filterMap fun a => if a.name? == some "-z" then a.value? else none')],
         test=(DTESTS, "link_refusals")),
    dict(id="build-unchecked-static",
         what="uncheckedReason: -static (a static glibc) is taken for a checked link",
         file="Driver/Build.lean",
         hunks=[('if hasDriverFlag items "-static" then', 'if false then')],
         test=(DTESTS, "link_refusals")),
]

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
    dict(id="r4-pie-last",
         what="effectivePie: a later -no-pie does not undo -pie (-pie -no-pie taken for a PIE, left unchecked)",
         file="Driver/Build.lean",
         hunks=[('    | ("-no-pie", none) => some false\n', '    | ("-no-pie", none) => acc\n')],
         test=(DTESTS, "effective_link_options")),
    dict(id="r4-lazy-last",
         what="effectiveLazy: a later -z now does not undo -z lazy (-z lazy,-z now left unchecked)",
         file="Driver/Build.lean",
         hunks=[('else if k == "now" then false else acc', 'else acc')],
         test=(DTESTS, "effective_link_options")),
    dict(id="r4-partial-link",
         what="isPartialLink: -r is not a partial link (it gets startup code and the executable check)",
         file="Driver/Build.lean",
         hunks=[('  hasDriverFlag o.items "-r" || ldPartialLink', '  false || ldPartialLink')],
         test=(DTESTS, "effective_link_options")),
    dict(id="r4-frontend-args",
         what="CheckImage.frontendArg: -D is not replayed for --c-unit (a unit compiled with -DVAL=2 is checked with VAL=1)",
         file="Driver/CheckImage.lean",
         hunks=[('(a.startsWith "-D" && a.length > 2) ||', 'false ||')],
         test=(DTESTS, "check_image_frontend_args")),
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


# PR 21's fifth review (lane R5): the driver reads the link options with
# their operands, makes a forwarded partial link the driver's -r, and boots
# only int main(void) on the freestanding startup path. (CLinkCheck's
# length-based initOKB is proved sound, initOKB_sound, so a mutant of it
# fails that proof first.)
MUTATIONS += [
    dict(id="r5-partial-raw",
         what="isPartialLink: the forwarded words are read without operands (-Wl,-Map,-r taken for -r, left unchecked)",
         file="Driver/Build.lean",
         hunks=[("  hasDriverFlag o.items \"-r\" || ldPartialLink o.items\n",
                 "  hasDriverFlag o.items \"-r\" || (linkerWords o.items).any (ldRelocatable.contains ·.1)\n")],
         test=(DTESTS, "link_operands")),
    dict(id="r5-driver-operand",
         what="driverLinkArgs: -T takes no operand (-T -r taken for the driver's -r)",
         file="Driver/Args.lean",
         hunks=[('      if a == "-Xlinker" || a == "-T" || a == "-u" || a == "-z" then pending := some a\n      else out := out.push (a, none)',
                 '      if a == "-Xlinker" || a == "-u" || a == "-z" then pending := some a\n      else out := out.push (a, none)')],
         test=(DTESTS, "link_operands")),
    dict(id="r5-partial-normalise",
         what="parse: a forwarded partial link (-Wl,-r) is not made the driver's -r (GCC links startup files and -lc)",
         file="Driver/Args.lean",
         hunks=[('    return { o with items := o.items.push (.arg "-r") }\n', '    return o\n')],
         test=(DTESTS, "link_operands")),
    dict(id="r5-main-params",
         what="CLinkCheck.mainProblem: a main with parameters passes on the freestanding path",
         file="Driver/CLinkCheck.lean",
         hunks=[("!(body.params.isEmpty && d.type.ret.ty", "!(true && d.type.ret.ty")],
         test=(DTESTS, "freestanding_main")),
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



# PR 21's sixth review (lane R6, driver): the freestanding startup's main
# must be a unit's checked int main(void); every write of a staged build
# is compared with the output (the time report included); the linker's
# outputs derived from the staging name are refused.
MUTATIONS += [
    dict(id="r6-drv-main-foreign",
         what="CLinkCheck.mainProblem: units that define no main pass (the startup calls a foreign object's main)",
         file="Driver/CLinkCheck.lean",
         hunks=[("  if mains.isEmpty then\n    some \"a freestanding link", "  if false then\n    some \"a freestanding link")],
         test=(DTESTS, "freestanding_main")),
    dict(id="r6-drv-main-static",
         what="CLinkCheck.mainProblem: a static main counts as the one the startup calls",
         file="Driver/CLinkCheck.lean",
         hunks=[('if f.symbol == "main" && f.linkage == .external then', 'if f.symbol == "main" then')],
         test=(DTESTS, "freestanding_main")),
    dict(id="r6-drv-timereport",
         what="unplannedWrites: the time report is not compared with the staged link's output",
         file="Driver/Build.lean",
         hunks=[("def unplannedWrites (o : Options) : List String := o.timeReport.toList",
                 "def unplannedWrites (o : Options) : List String := []")],
         test=(DTESTS, "staged_writes_named")),
    dict(id="r6-drv-map-dir",
         what="stagedLinkProblem: a link map named by a directory (named after the staging name) is accepted",
         file="Driver/Build.lean",
         hunks=[("(v.contains '%' || isDir v)", "(v.contains '%')")],
         test=(DTESTS, "staged_link_derived")),
    dict(id="r6-drv-depfile",
         what="stagedLinkProblem: the linker's --dependency-file (its target the staging name) is accepted",
         file="Driver/Build.lean",
         hunks=[('      else if s.slotName == "deps" then\n', '      else if false then\n')],
         test=(DTESTS, "staged_link_derived")),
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


# PR 21's seventh review (lane R7, driver): the alias check resolves
# dangling symbolic links (and refuses a looping one).
MUTATIONS += [
    dict(id="r7-drv-dangling",
         what="canonicalPath: a dangling symlink stands for its own name, not its target (a time report through it may write the output)",
         file="Driver/Build.lean",
         hunks=[('  if ← isSymlink p then\n    let out ← IO.Process.output { cmd := "readlink"',
                 '  if false then\n    let out ← IO.Process.output { cmd := "readlink"')],
         test=(DTESTS, "aliases_dangling")),
    dict(id="r7-drv-symlink-loop",
         what="canonicalPath: a looping symlink chain resolves to a link of it instead of being refused",
         file="Driver/Build.lean",
         hunks=[("    if out.exitCode != 0 || r.isEmpty || (← isSymlink r) then", "    if out.exitCode != 0 || r.isEmpty then")],
         test=(DTESTS, "aliases_dangling")),
]


# PR 21's seventh review (lane R7, driver): the freestanding startup's
# call reaches the compiled main.
MUTATIONS += [
    dict(id="r7-drv-start-dest",
         what="startCallProblemOf: the startup's call may reach another address than the compiled main (--wrap=main)",
         file="Driver/CheckImage.lean",
         hunks=[("        if dest != m then\n", "        if false then\n")],
         test=(DTESTS, "start_calls_main")),
    dict(id="r7-drv-start-ret",
         what="startCallProblemOf: the environment's return label need not be the startup call's return site",
         file="Driver/CheckImage.lean",
         hunks=[("    else if er.value != a + 5 then\n", "    else if false then\n")],
         test=(DTESTS, "start_calls_main")),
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
    # PR #96's first review: the driver returns compileUnit's object unchanged.
    dict(id="r96-drv-compile-result",
         what="compileProgram: the driver returns another object than compileUnit's (its tag changed)",
         file="Driver/CUnit.lean",
         hunks=[("  | .ok o => .ok o\n", "  | .ok o => .ok { o with tag := o.tag ++ \"_\" }\n")],
         test=("Driver/CUnit.lean", "compileProgram_eq")),
    # PR #96's second review: the text the driver assembles is the object's printing.
    dict(id="r96-drv-emit-text",
         what="emitText: the driver assembles other text than the asm library's printing of the object",
         file="Driver/CUnit.lean",
         hunks=[("  (compileProgram path tag p).map fun o => (o, o.asm.print)\n", "  (compileProgram path tag p).map fun o => (o, \"\")\n")],
         test=("Driver/CUnit.lean", "emitText_eq")),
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
    dict(id="r8-drv-readlink-trim",
         what="canonicalPath: readlink's output is trimmed of all whitespace (a target ending in a space loses it)",
         file="Driver/Build.lean",
         hunks=[('    let r := if out.stdout.endsWith "\\n" then String.ofList out.stdout.toList.dropLast else out.stdout\n',
                 '    let r := out.stdout.trimAscii.toString\n')],
         test=(DTESTS, "aliases_trailing_space")),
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
    dict(id="r9-drv-object-only",
         what="linkRefusal: -fvcc-require-image-check accepts a final link of objects with no C source (unchecked)",
         file="Driver/Build.lean",
         hunks=[("  if o.requireImageCheck && uncheckedFinalLink o && !records then\n", "  if false then\n")],
         test=(DTESTS, "object_only_links")),
    dict(id="r9-drv-staging-name",
         what="stagingPath: the staging name includes the output's name (too long for a long valid output name)",
         file="Driver/Build.lean",
         hunks=[("def Staging.path (s : Staging) : String := (System.FilePath.mk s.dir / stagedName).toString",
                 "def Staging.path (s : Staging) : String := (System.FilePath.mk s.dir / (stagedName ++ String.ofList (List.replicate 40 'x'))).toString")],
         test=(DTESTS, "staging_name_short")),
    dict(id="r10-drv-plan-unchecked",
         what="uncheckedFinalLink: decided by input kinds (objects, archives) again: -l and assembly links pass unchecked",
         file="Driver/Build.lean",
         hunks=[("    | .ok p => p.linksExecutable o && p.compiledUnits == 0\n",
                 "    | .ok p => p.linksExecutable o && p.compiledUnits == 0 && o.inputs.any fun i => i.lang == .object || i.lang == .archive\n")],
         test=(DTESTS, "object_only_links")),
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
         hunks=[("  | .int128 | .uint128 => false", "  | .bool | .int128 | .uint128 => false")],
         test=(INTS_TESTS, "bool_in_int128_outside")),
    dict(id="m4a-int128-in",
         what="Slice.intKindOk: __int128 is a slice type, wider than any register the lowering uses",
         file=SLICE,
         hunks=[("  | .int128 | .uint128 => false", "  | .uint128 => false")],
         test=(INTS_TESTS, "bool_in_int128_outside")),
    dict(id="m4a-ptrconv-ints",
         what="Slice.checkConv: a pointerToPointer conversion between integer types is accepted",
         file=SLICE,
         hunks=[("(k != .pointerToPointer && intToIntConv src dst)", "intToIntConv src dst")],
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

# --- Milestone 5, lane D: -pthread with C input is GCC's -D_REENTRANT at
# preprocessing (Driver.pthreadFirst, Driver.pthreadIn), against
# tests/lean/DriverTests.lean.
MUTATIONS += [
    dict(id="m5d-pthread-last",
         what="Driver.pthreadFirst: -pthread's _REENTRANT comes after the command line's -D and -U, "
              "so -pthread -U_REENTRANT leaves it defined (GCC's specs put it first)",
         file="Driver/Frontend.lean",
         hunks=[('{ f with macros := #[.define "_REENTRANT"] ++ f.macros }',
                 '{ f with macros := f.macros ++ #[.define "_REENTRANT"] }')],
         test=("tests/lean/DriverTests.lean", "pthread_reentrant")),
    dict(id="m5d-pthread-drop",
         what="Driver.pthreadIn: -pthread is dropped at preprocessing (no _REENTRANT)",
         file="Driver/Frontend.lean",
         hunks=[('    if a == "-pthread" then true\n', '    if a == "-pthread" then false\n')],
         test=("tests/lean/DriverTests.lean", "pthread_reentrant")),
    dict(id="m5d-pthread-operand",
         what="Driver.pthreadIn: the operand of -include (a file named -pthread) is taken for -pthread",
         file="Driver/Frontend.lean",
         hunks=[('      | _ :: rest\' => pthreadIn rest\'\n', '      | r :: rest\' => r == "-pthread" || pthreadIn rest\'\n')],
         test=("tests/lean/DriverTests.lean", "pthread_reentrant")),
]

# --- PR 50's first review: --check-image replays -pthread for its
# --c-units (Driver.CheckImage.frontendArg), against tests/lean/DriverTests.lean.
MUTATIONS += [
    dict(id="m5d-checkimage-pthread",
         what="CheckImage.frontendArg: --check-image does not take -pthread, so a unit compiled with it "
              "cannot be checked as compiled",
         file="Driver/CheckImage.lean",
         hunks=[('    a.startsWith "-std=" || a == "-w" || a == "-pthread"\n', '    a.startsWith "-std=" || a == "-w"\n')],
         test=("tests/lean/DriverTests.lean", "check_image_frontend_args")),
]

# PR 21's eleventh review (issue #40) and issue #39.
MUTATIONS += [
    dict(id="r11-drv-staging-private",
         what="stagingPath: the image is staged in the output's directory itself, not a private directory",
         file="Driver/Build.lean",
         hunks=[("  let d := if r.stdout.endsWith \"\\n\" then String.ofList r.stdout.toList.dropLast else r.stdout\n",
                 "  let d := root\n")],
         test=(DTESTS, "staging_name_short")),
    dict(id="r11-drv-staging-reserved",
         what="stagingPath: the staged file is not created (reserved) before the link",
         file="Driver/Build.lean",
         hunks=[("(reserve : String → IO Unit := fun p => discard <| IO.FS.Handle.mk p .writeNew)",
                 "(reserve : String → IO Unit := fun _ => pure ())")],
         test=(DTESTS, "staging_name_short")),
    dict(id="r11-elf-verneed-file",
         what="lookupTableErrors: a DT_VERNEED entry's vn_file need not name a DT_NEEDED dependency",
         file=ELF,
         hunks=[("        unless file.any needed.contains do\n",
                 "        unless true do\n")],
         test=(ELFTESTS, "dyn_verneed_file")),
    dict(id="r11-replay-foreign",
         what="replayForeign: the replay takes the explicit --foreign functions only (putchar unknown)",
         file="Driver/CheckImage.lean",
         hunks=[("  (foreign ++ derived.filter fun d => !foreign.any (·.name == d.name)).eraseDups",
                 "  (foreign ++ derived.filter fun _ => false).eraseDups")],
         test=(DTESTS, "replay_foreign")),
    dict(id="r11-replay-foreign-override",
         what="replayForeign: an explicit arity no longer replaces the derived one (both declared)",
         file="Driver/CheckImage.lean",
         hunks=[("derived.filter fun d => !foreign.any", "derived.filter fun d => true || !foreign.any")],
         test=(DTESTS, "replay_foreign")),
    dict(id="r11-dep-env-guard",
         what="frontendSlice: the frontend's host preprocessor runs with DEPENDENCIES_OUTPUT set",
         file="Driver/Frontend.lean",
         hunks=[("  if let some v ← depEnvSet getEnv then\n", "  if let some v ← depEnvSet (fun _ => pure none) then\n")],
         test=(DTESTS, "dep_env_guard")),
    dict(id="r11-drv-stage-unchecked",
         what="stagedLink: a link outside the check's scope (-pie) is staged too",
         file="Driver/Build.lean",
         hunks=[("    (isFreestanding o || (uncheckedReason o).isNone)\n", "    true\n")],
         test=(DTESTS, "staged_only_checked")),
    dict(id="i39-linker-query",
         what="linkerQuery: -Wl,--version is an unchecked final link (refused under -fvcc-require-image-check)",
         file="Driver/Build.lean",
         hunks=[("!o.items.isEmpty && !linkerQuery o &&", "!o.items.isEmpty &&")],
         test=(DTESTS, "linker_queries")),
    dict(id="i39-linker-query-v",
         what="ldQueryNames: -v counts as a pure linker query (ld goes on to link)",
         file="Driver/Build.lean",
         hunks=[('def ldQueryNames : List String := ["--version", "-version", "--help", "-help"]',
                 'def ldQueryNames : List String := ["--version", "-version", "--help", "-help", "-v"]')],
         test=(DTESTS, "linker_queries")),
    dict(id="i39-linker-query-operand",
         what="linkerQuery: a word that is another option's operand (a map named --version) counts as a query",
         file="Driver/Build.lean",
         hunks=[("    as.any fun | .opt s none _ => ldQueryNames.contains s.name | _ => false",
                 "    as.any fun | .opt s _ ws => ldQueryNames.any ws.contains || ldQueryNames.contains s.name | _ => false")],
         test=(DTESTS, "linker_queries")),
]

# PR #43, Codex round 1.
MUTATIONS += [
    dict(id="p43-staging-cleanup-ours",
         what="Staging.cleanup: removes through a replaced staging entry (no ours check)",
         file="Driver/Build.lean",
         hunks=[("  unless ← s.ours do return\n  if (← entryInfo s.path).isSome then", "  if (← entryInfo s.path).isSome then")],
         test=(DTESTS, "staging_cleanup")),
    dict(id="p43-staging-publish-ours",
         what="Staging.publish: renames from a replaced staging entry",
         file="Driver/Build.lean",
         hunks=[("  unless ← s.ours do\n    die s!\"lean-cc: {shown}: the staging directory {s.dir} was replaced during the build; the checked image is not published\"",
                 "  unless true do\n    die s!\"lean-cc: {shown}: the staging directory {s.dir} was replaced during the build; the checked image is not published\"")],
         test=(DTESTS, "staging_cleanup")),
    dict(id="p43-staging-reserve-cleanup",
         what="stagingPath: a failed reservation leaves the staging directory",
         file="Driver/Build.lean",
         hunks=[("  catch e => s.cleanup; throw e\n", "  catch e => throw e\n")],
         test=(DTESTS, "staging_cleanup")),
    dict(id="p43-staging-mode",
         what="stagingPath: the staging directory readable by the group (mode 750)",
         file="Driver/Build.lean",
         hunks=[("  let some id ← entryInfo d\n", "  discard <| IO.Process.output { cmd := \"chmod\", args := #[\"750\", \"--\", d] }\n  let some id ← entryInfo d\n")],
         test=(DTESTS, "staging_name_short")),
    dict(id="p43-replay-mixed",
         what="replayForeign: with registry units the C units' externals are derived too",
         file="Driver/CheckImage.lean",
         hunks=[("  if mixed then foreign else\n", "  if false then foreign else\n")],
         test=(DTESTS, "replay_foreign")),
    dict(id="p43-c-linker-query",
         what="linkRefusal: a link of C with -Wl,--version is not refused (an empty image checked)",
         file="Driver/Build.lean",
         hunks=[("  else if linkerQuery o && o.inputs.any (·.lang == .c) then\n", "  else if false then\n")],
         test=(DTESTS, "linker_queries")),
    dict(id="p43-elf-verneed-offset",
         what="lookupTableErrors: vn_file compared with the DT_NEEDED offsets, not their names",
         file=ELF,
         hunks=[("        unless file.any needed.contains do\n",
                 "        unless f.dynamic.any (fun (t, v) => t == 1 && v == off) do\n")],
         test=(ELFTESTS, "dyn_verneed_file")),
]

# PR #43, Codex round 2.
MUTATIONS += [
    dict(id="p43r2-stable-chain",
         what="stableDir: only the output's directory examined, not the directories above it",
         file="Driver/Build.lean",
         hunks=[("  for d in dirChain real do\n", "  for d in [real] do\n")],
         test=(DTESTS, "staging_stable")),
    dict(id="p43r2-stable-real",
         what="stableDir: the output's directory examined (and staged in) by its path as given, not its real path",
         file="Driver/Build.lean",
         hunks=[("    | .ok r => pure r.toString\n    | .error e => return .error s!\"{dir} cannot be resolved: {e}\"",
                 "    | .ok _ => pure dir\n    | .error e => return .error s!\"{dir} cannot be resolved: {e}\"")],
         test=(DTESTS, "staging_stable")),
    dict(id="p43r2-stable-owner",
         what="unstableReason: a directory of another user accepted",
         file="Driver/Build.lean",
         hunks=[("  else if e.uid != euid && e.uid != 0 then some", "  else if false then some")],
         test=(DTESTS, "staging_stable_rule")),
    dict(id="p43r2-stable-group",
         what="unstableReason: a group-writable directory (not sticky, not the user's private group) accepted",
         file="Driver/Build.lean",
         hunks=[("  else if e.mode &&& 0o020 != 0 then some s!\"is writable by its group", "  else if false then some s!\"is writable by its group")],
         test=(DTESTS, "staging_stable_rule")),
    dict(id="p43r2-stable-other",
         what="unstableReason: a directory writable by others (not sticky) accepted",
         file="Driver/Build.lean",
         hunks=[("  else if e.mode &&& 0o002 != 0 then some \"is writable by other users and not sticky\"",
                 "  else if false then some \"is writable by other users and not sticky\"")],
         test=(DTESTS, "staging_stable_rule")),
    dict(id="p43r2-stable-sticky",
         what="unstableReason: a sticky directory writable by others (as /tmp) refused",
         file="Driver/Build.lean",
         hunks=[("  else if e.mode &&& 0o1000 != 0 then none\n", "  else if false then none\n")],
         test=(DTESTS, "staging_stable")),
    dict(id="p43r2-stable-symlink",
         what="unstableReason: an entry that is not a directory (a symbolic link) accepted",
         file="Driver/Build.lean",
         hunks=[("  if !isDirMode e.mode then some \"is not a directory\"", "  if false then some \"is not a directory\"")],
         test=(DTESTS, "staging_stable_rule")),
    dict(id="p43r2-numeric-mode",
         what="parseEntryInfo: stat's %f mode read as decimal (no mode parsed: no staging is private)",
         file="Driver/Build.lean",
         hunks=[("mode := ← hexValue? f }", "mode := ← f.toNat? }")],
         test=(DTESTS, "staging_stable_rule")),
    dict(id="p43r2-private-owner",
         what="privateStaging: a staging directory of another user accepted",
         file="Driver/Build.lean",
         hunks=[("  isDirMode e.mode && e.uid == euid && e.mode &&& 0o777 == 0o700",
                 "  isDirMode e.mode && e.mode &&& 0o777 == 0o700")],
         test=(DTESTS, "staging_stable_rule")),
    dict(id="p43r2-private-mode",
         what="privateStaging: a staging directory others may enter (mode 0701) accepted",
         file="Driver/Build.lean",
         hunks=[("  isDirMode e.mode && e.uid == euid && e.mode &&& 0o777 == 0o700",
                 "  isDirMode e.mode && e.uid == euid && e.mode &&& 0o770 == 0o700")],
         test=(DTESTS, "staging_stable_rule")),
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
         hunks=[("  | .array (.mk t _ _) (.fixed n) => (elemSize T cs t).map (n * ·)",
                 "  | .array (.mk t _ _) (.fixed n) => (elemSize T cs t).map (1 * ·)")],
         test=(C_TESTS_STRUCTS, "struct_layout")),
    dict(id="m4s-elemsize-comp",
         what="elemSize: a structure has no size (it is read as a scalar)",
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
CLINK = "Driver/CLinkCheck.lean"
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
         hunks=[("      compSize (X.L.comps X.act.unit) c = some sz → m.PtrAdd (m.norm p) sz q →\n",
                 "      compSize (X.L.comps X.act.unit) c = some sz → m.PtrAdd (m.norm p) 0 q →\n")],
         test=(C_TESTS_STRUCTS, "member_one_past_ub")),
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
         hunks=[("            mm.1.align == mm.2.align && qtCompatIn R mm.1.type mm.2.type))",
                 "            mm.1.align == mm.2.align))")],
         test=(C_TESTS_STRUCTS, "compat_members_deep")),
    dict(id="m4s-r1-compatby-diag",
         what="Linked.CompatBy: within one unit, two table entries with the same members are one type",
         file=C_PROG,
         hunks=[("  ∃ R, L.CompRel u₁ u₂ R ∧ (u₁ = u₂ → ∀ a b, R a b = true → a = b) ∧ P R = true",
                 "  ∃ R, L.CompRel u₁ u₂ R ∧ P R = true")],
         test=(C_TESTS_STRUCTS, "compat_same_unit_by_entry")),
    dict(id="m4s-r1-clink-closure",
         what="CLinkCheck.candidate: the candidate relation is only the pairs the types meet, not those their "
              "members meet, so units sharing a structure holding a structure do not link",
         file=CLINK,
         hunks=[("  closure (L.comps u₁) (L.comps u₂) ((L.comps u₁).size * (L.comps u₂).size + 1) [] init.eraseDups",
                 "  closure (L.comps u₁) (L.comps u₂) 0 [] init.eraseDups")],
         test=(STRUCTS_TESTS, "link_structural")),
]



JUMPTESTS = "VerifiedCC/C/SemTestsJump.lean"
MUTATIONS += [
    dict(id="m4-break-switch",
         what="Cont.breakOut: break passes over the end of a switch to the enclosing loop",
         file=C_STEP,
         hunks=[("  | .seq _ k | .initRest _ _ _ k => k.breakOut", "  | .seq _ k | .initRest _ _ _ k | .endSwitch k => k.breakOut"),
                ("  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ k | .endSwitch k => some ([], k)",
                 "  | .loopWhile _ _ k | .loopDo _ _ k | .loopFor _ _ _ k => some ([], k)")],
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

LC_IR = "VerifiedCC/IR/Lc.lean"
MUTATIONS += [
    dict(id="m4-lin-case-lo",
         what="caseTest: a case range excludes its low end",
         file=LIN,
         hunks=[(".bin .and (.cmp .ge e (.const (BitVec.ofInt w.n lo)))", ".bin .and (.cmp .gt e (.const (BitVec.ofInt w.n lo)))")],
         test=(LIN_TESTS, "lin_switch")),
    dict(id="m4-lin-nodefault",
         what="switchFallback: a switch with no matching case skips its default label",
         file=LIN,
         hunks=[("  | some (fs, t) => enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)\n  | none => ([], goto after)",
                 "  | some _ => ([], goto after)\n  | none => ([], goto after)")],
         test=(LIN_TESTS, "lin_switch")),
    dict(id="m4-lin-chain-swap",
         what="chain: a test that holds goes on to the next test, one that fails to its case",
         file=LIN,
         hunks=[("    (([], .branch c ⟨lt.1, []⟩ ⟨lr.1, []⟩), lt.2)", "    (([], .branch c ⟨lr.1, []⟩ ⟨lt.1, []⟩), lt.2)")],
         test=(LIN_TESTS, "lin_switch")),
    dict(id="m4-lin-goto-noalloc",
         what="linearise: a goto enters the scopes on its path without allocating them",
         file=LIN,
         hunks=[("allocs (path.drop (Lc.keptScopes S path).length), goto l), s)", "allocs [], goto l), s)")],
         test=(LIN_TESTS, "lin_goto_enter")),
    dict(id="m4-lin-goto-realloc",
         what="linearise: a goto allocates anew the scopes it stays in",
         file=LIN,
         hunks=[("allocs (path.drop (Lc.keptScopes S path).length), goto l), s)", "allocs path, goto l), s)")],
         test=(LIN_TESTS, "lin_goto_enter")),
    dict(id="m4-lin-goto-nofree",
         what="linearise: a goto leaves scopes without freeing them",
         file=LIN,
         hunks=[("((freeOf (S.filter (· ∉ Lc.keptSlots S path)) ++ allocs", "((allocs")],
         test=(LIN_TESTS, "lin_goto_leave")),
    dict(id="m4-lc-goto-path",
         what="Stmt.gotosOk: a goto's path need not be the scopes on the way to its label",
         file=LC_IR,
         hunks=[("    | some (fs, _) => PathFrame.scopes fs == path && S.filter", "    | some (fs, _) => S.filter")],
         test=(LIN_TESTS, "lc_goto_checked")),
]

# Milestone 4, switch: the compare chain and caseFits at the promoted
# type of the controlling expression, not only int.
MUTATIONS += [
    dict(id="m4-lin-case-32",
         what="caseTest: a case range's upper end truncated to 32 bits",
         file=LIN,
         hunks=[("(.cmp .le e (.const (BitVec.ofInt w.n hi)))", "(.cmp .le e (.const (BitVec.ofInt w.n (hi % 4294967296))))")],
         test=(LIN_TESTS, "lin_switch_u64")),
    dict(id="m4-lc-casefits-signed",
         what="caseFits: an unsigned controlling type's values read as signed",
         file=LC_IR,
         hunks=[("  (if s then (BitVec.ofInt w.n v).toInt else", "  (if true then (BitVec.ofInt w.n v).toInt else")],
         test=(LIN_TESTS, "case_fits_types")),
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
    dict(id="m4-lc-goto-case",
         what="JumpTo.hits: a goto reaches a case label with its number",
         file=LC_IR,
         hunks=[("  | .label l, .label l' _ => l == l'", "  | .label l, .label l' _ => l == l'\n  | .label l, .case l' _ _ _ => l == l'")],
         test=(LIN_TESTS, "lc_jump_kinds")),
    dict(id="m4-lin-block-exit",
         what="go: a block nested in a switch body is no exit target",
         file=LIN,
         hunks=[("    go body (.target l.1 :: env) ([], goto l.1) l.2", "    go body env ([], goto l.1) l.2")],
         test=(LIN_TESTS, "lin_switch_exit_depth")),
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
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b => jumps true true b",
                 "  | .while _ b | .doWhile b _ | .for _ _ b => jumps brk cont b")],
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
         hunks=[("      | some e => checkExpr e\n      | none => ok) ++ checkStmt loc b",
                 "      | some _ => ok\n      | none => ok) ++ checkStmt loc b")],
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
    dict(id="m4-for-decl-fun",
         what="forDeclFunctions: a function declarator in a for clause 1 is not reported (C17 6.8.5p3)",
         file="Driver/Frontend.lean",
         hunks=[("  match declKind d with\n  | 2 => true\n", "  match declKind d with\n  | 2 => false\n")],
         test=(DTESTS, "for_decl_functions")),
    dict(id="m4-for-decl-typedef",
         what="forDeclFunctions: a typedef name for a function type in a for clause 1 is not reported",
         file="Driver/Frontend.lean",
         hunks=[("    | .type (.typedefName _ n) => funTypedefs.contains n\n", "    | .type (.typedefName _ _) => false\n")],
         test=(DTESTS, "for_decl_functions")),
    dict(id="m4-for-decl-block-typedef",
         what="forDeclFunctions: block-scope typedefs are not added to the function typedef names",
         file="Driver/Frontend.lean",
         hunks=[("    | .decl d => (addFunTypedefs acc.1 d, acc.2)\n    | .stmt s => forDeclStmt acc s",
                 "    | .decl _ => acc\n    | .stmt s => forDeclStmt acc s")],
         test=(DTESTS, "for_decl_functions")),
    dict(id="m4-for-decl-ptr",
         what="declKind: a pointer to a function counts as a function, so valid clause-1 objects are reported",
         file="Driver/Frontend.lean",
         hunks=[("    | .func _ inner .. => let k := directKind inner; if k == 0 then 2 else k",
                 "    | .func _ inner .. => 2")],
         test=(DTESTS, "for_decl_functions")),
    dict(id="m4-do-continue-body",
         what="nullDo: the end of a do loop's body (and continue) runs the body again without the condition",
         file=C_STEP,
         hunks=[("      (.expr (.src c) (.doCond body c) k a stk m)\n", "      (.stmt (.doWhile body c) k a stk m)\n")],
         test=(JUMPTESTS, "continue_do_cond")),
    dict(id="m4-for-continue-no-step",
         what="nullForStep: the end of a for loop's body (and continue) skips the step",
         file=C_STEP,
         hunks=[("      (.expr (.src e) (.forStep cond (some e) body) k a stk m)\n", "      (.stmt (.for cond (some e) body) k a stk m)\n")],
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
    dict(id="m4s-r2-zero-bound",
         what="Lower.zeroBody: the zeroing loop stops one element early (the last bytes keep their old values)",
         file=LOWER,
         hunks=[("  .seq (.ite (.cmp .lt (.temp i) (constOf .b64 true k)) .skip (.exit 0))",
                 "  .seq (.ite (.cmp .lt (.temp i) (constOf .b64 true (k - 1))) .skip (.exit 0))")],
         test=(LOWER_TESTS, "lower_union_zero")),
    dict(id="m4s-r2-zero-start",
         what="Lower.zeroLoop: the zeroing loop's counter starts at 1 (the first element keeps its old value)",
         file=LOWER,
         hunks=[("    emitI (.set i (constOf .b64 true 0))", "    emitI (.set i (constOf .b64 true 1))")],
         test=(LOWER_TESTS, "lower_union_zero")),
    dict(id="m4s-r2-zero-step",
         what="Lower.zeroBody: the zeroing loop's counter counts by 2 (every other element zeroed)",
         file=LOWER,
         hunks=[("        (.instr (.set i (.bin .add (.temp i) (constOf .b64 true 1))))))",
                 "        (.instr (.set i (.bin .add (.temp i) (constOf .b64 true 2))))))")],
         test=(LOWER_TESTS, "lower_union_zero")),
    dict(id="m4s-r2-zero-value",
         what="Lower.zeroBody: the zeroing loop stores ones",
         file=LOWER,
         hunks=[("      (.seq (.instr (.init (.temp p) (constOf w false 0) 1))",
                 "      (.seq (.instr (.init (.temp p) (constOf w false 1) 1))")],
         test=(LOWER_TESTS, "lower_union_zero")),
    dict(id="m4s-r2-zero-scale",
         what="Lower.zeroBody: the zeroing loop steps its address by one byte, not one element",
         file=LOWER,
         hunks=[("    (.seq (.instr (.ptrAdd p base (.temp i) es))", "    (.seq (.instr (.ptrAdd p base (.temp i) 1))")],
         test=(LOWER_TESTS, "lower_array_zero")),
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
         what="Slice.checkEnumReach: the walk from the unit's types is skipped",
         file=SLICE,
         hunks=[("  if reachAll p.composites enumFree roots then ok else", "  if true then ok else")],
         test=(STRUCTS_TESTS, "enum_reach_unit")),
    dict(id="m4s-r3-enum-reach-roots",
         what="Slice.checkEnumReach: the globals' types are no roots",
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
    dict(id="m4s-r3-align-alignas",
         what="Driver.alignedScan: an alignment specifier on a member is not refused",
         file="Driver/Frontend.lean",
         hunks=[("      | .kw .alignas => if inBody then some .member else alignedScan toks fuel (i + 1) stack 0",
                 "      | .kw .alignas => alignedScan toks fuel (i + 1) stack 0")],
         test=("tests/lean/DriverTests.lean", "aligned_member_at")),
    dict(id="m4s-r3-align-attr",
         what="Driver.alignedScan: an aligned attribute on a member is not refused",
         file="Driver/Frontend.lean",
         hunks=[("        let (j, a, br) := alignGroupEnd toks (toks.size + 1) (i + 1) 0 false false\n        alignGroupHit inBody a br",
                 "        let (j, a, br) := alignGroupEnd toks (toks.size + 1) (i + 1) 0 false false\n        alignGroupHit false a br")],
         test=("tests/lean/DriverTests.lean", "aligned_member_at")),
    dict(id="m4s-r3-align-tag",
         what="Driver.alignedScan: a tagged structure's body is not recognised (only anonymous ones)",
         file="Driver/Frontend.lean",
         hunks=[("      | .ident _ => alignedScan toks fuel (i + 1) stack (if pend == 1 then 2 else 0)",
                 "      | .ident _ => alignedScan toks fuel (i + 1) stack 0")],
         test=("tests/lean/DriverTests.lean", "aligned_member_at")),
    dict(id="m4s-r3-align-body",
         what="Driver.alignedScan: every brace opens a structure body (a function's objects are refused)",
         file="Driver/Frontend.lean",
         hunks=[("      | .punct .lbrace => alignedScan toks fuel (i + 1) ((pend != 0) :: stack) 0",
                 "      | .punct .lbrace => alignedScan toks fuel (i + 1) (true :: stack) 0")],
         test=("tests/lean/DriverTests.lean", "aligned_member_at")),
    dict(id="m4s-r3-align-sys",
         what="Driver.alignedMemberAt: the declarations of system headers are not scanned (round 4: only max_align_t is admitted)",
         file="Driver/Frontend.lean",
         hunks=[("      | some h => if sys pos.file && alignedAllowed.contains text then none else some (pos, h)",
                 "      | some h => if sys pos.file then none else some (pos, h)")],
         test=("tests/lean/DriverTests.lean", "aligned_member_at")),
    dict(id="m4s-r3-zero-run-adjacent",
         what="Lower.groupCons: zeros are merged only when the next starts a byte later (never, for adjacent ones)",
         file=LOWER,
         hunks=[("    | some (off', k', es') => if off' = off + k * es ∧ es' = es then",
                 "    | some (off', k', es') => if off' = off + k * es + 1 ∧ es' = es then")],
         test=(LOWER_TESTS, "lower_zero_run")),
    dict(id="m4s-r3-zero-run-count",
         what="Lower.groupCons: a merged run drops the elements of its first step",
         file=LOWER,
         hunks=[("    if off' = off + k * es ∧ es' = es then .run off es (k + K) :: gs' else .one i :: gs",
                 "    if off' = off + k * es ∧ es' = es then .run off es K :: gs' else .one i :: gs")],
         test=(LOWER_TESTS, "lower_zero_run")),
    dict(id="m4s-r3-zero-run-pair",
         what="Lower.groupCons: a pair of zeros merged keeps the elements of the second only",
         file=LOWER,
         hunks=[("then .run off es (k + k') :: gs' else .one i :: gs", "then .run off es k' :: gs' else .one i :: gs")],
         test=(LOWER_TESTS, "lower_zero_run")),
]

# --- Milestone 4, lane A2: the follow-ups of the integer slice (issue #48)
# and _Bool, against tests/lean/DriverTests.lean and tests/lean/BoolTests.lean.
BOOL_TESTS = "tests/lean/BoolTests.lean"
MUTATIONS += [
    dict(id="m4b-folded-rem-off",
         what="FoldedRem.foldedRems: no '%' token is taken for a folded remainder, so a constant "
              "expression hiding INT_MIN % -1 (C17 6.5.5p6) is accepted",
         file="Driver/FoldedRem.lean",
         hunks=[("if (t.kind == .punct .percent || t.kind == .punct .modAssign) && !kept.contains t.pos",
                 "if false && !kept.contains t.pos")],
         test=(DTESTS, "folded_rems")),
    dict(id="m4b-folded-rem-kept",
         what="FoldedRem.exprRems: a remainder node of a function body is not counted, so every "
              "run-time '%' is refused",
         file="Driver/FoldedRem.lean",
         hunks=[("    | .arith .rem _ a b => loc :: (exprRems a ++ exprRems b)", "    | .arith .rem _ a b => exprRems a ++ exprRems b")],
         test=(DTESTS, "folded_rems")),
    dict(id="m4b-argext-signed",
         what="argExt: a signed 8-bit call argument is zero-extended to 32 bits, so a foreign callee "
              "relying on the extension (Clang's) reads -5 as 251",
         file="VerifiedCC/Backend/X64/Frame.lean",
         hunks=[("  | .b8, true => [i64 (w := .W32) (.movsx (w' := .W8) (.reg (r32 R)) (.reg (.low R .W8)))]",
                 "  | .b8, true => zext .b8 R")],
         test=(BOOL_TESTS, "arg_ext_32")),
    dict(id="m4b-argext-off",
         what="argExt: narrow call arguments are passed without extension to 32 bits",
         file="VerifiedCC/Backend/X64/Frame.lean",
         hunks=[("def argExt (a : Mx.Arg) (R : Reg64) : Code :=\n  match", "def argExt (a : Mx.Arg) (R : Reg64) : Code :=\n  if True then [] else\n  match")],
         test=(BOOL_TESTS, "arg_ext_32")),
    dict(id="m4b-tobool-trunc",
         what="Lower: a conversion to _Bool truncates to the byte instead of comparing with 0, so "
              "(_Bool)256 is 0 (C17 6.3.1.2)",
         file=LOWER,
         hunks=[("some <$> setFresh ⟨.int .b8 false, .conv (.cmp .ne c (constOf _ _ 0))⟩",
                 "some <$> setFresh ⟨.int .b8 false, .conv c⟩")],
         test=(BOOL_TESTS, "toBool_values")),
    dict(id="m4b-bool-signed",
         what="Lower.styOf?: _Bool is lowered to the signed byte, so a unit with a _Bool object and a "
              "conversion to it (an unsigned byte) does not lower",
         file=LOWER,
         hunks=[("then some (.int .b8 false) else none", "then some (.int .b8 true) else none")],
         test=(BOOL_TESTS, "bool_intake")),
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
         hunks=[("  | .conv .toBool e => expr X e && isScalar e && qIsBool ty",
                 "  | .conv .toBool e => expr X e && isScalar e")],
         test=(BOOL_TESTS, "bool_typed")),
    dict(id="m4b-arith-bool",
         what="Typed.arithOk: arithmetic is typed in _Bool",
         file=TYPED,
         hunks=[("  | some (.int ik) => ik != .bool && decide (k = kindOf ik)",
                 "  | some (.int ik) => decide (k = kindOf ik)")],
         test=(BOOL_TESTS, "bool_typed")),
]


# --- Milestone 4, lane A2, PR #53 reviews 1 and 2: folded remainders
# (no system-header exemption, '%=' too), the system headers given to the
# elaborator, the allowlist of static integer initialisers, and the null
# pointer's conversion to _Bool.
BINIT = "Driver/BoolInit.lean"
FREM = "Driver/FoldedRem.lean"
MUTATIONS += [
    dict(id="m4b-folded-rem-sysexempt",
         what="FoldedRem.foldedRems: a '%' token flagged as in a system header is exempt (also one of "
              "a system macro expanded into user code, or of a user header after a nested include)",
         file=FREM,
         hunks=[("(t.kind == .punct .percent || t.kind == .punct .modAssign) && !kept.contains t.pos",
                 "(t.kind == .punct .percent || t.kind == .punct .modAssign) && !t.sysHeader && !kept.contains t.pos")],
         test=(DTESTS, "folded_rems_sys")),
    dict(id="m4b-folded-rem-modassign",
         what="FoldedRem.foldedRems: a '%=' token is not checked, so a discarded or folded one passes",
         file=FREM,
         hunks=[("(t.kind == .punct .percent || t.kind == .punct .modAssign)", "(t.kind == .punct .percent)")],
         test=(DTESTS, "folded_rems_assign")),
    dict(id="m4b-folded-rem-modassign-kept",
         what="FoldedRem.exprRems: a '%=' node evaluated at run time is not counted, so it is refused",
         file=FREM,
         hunks=[("    | .compoundAssign .rem _ a b _ _ _ => loc :: (exprRems a ++ exprRems b)\n", "")],
         test=(DTESTS, "folded_rems_assign")),
    dict(id="m4b-overflow-sys",
         what="Overflow.overflowIn: the second elaboration drops the warnings of the files with a token "
              "flagged as in a system header, so an overflow in user code expanding a system macro, or "
              "after a forged line marker, passes",
         file="Driver/Overflow.lean",
         hunks=[("  let (tu, _, _) := Syntax.parseTextFull fo.dialect file text\n  let ds := (Elab.elaborate fo {} tu).2",
                 "  let (tu, _, sys) := Syntax.parseTextFull fo.dialect file text\n  let ds := (Elab.elaborate fo sys tu).2")],
         test=(DTESTS, "overflow_anywhere")),
    dict(id="m4b-boolinit-ident",
         what="BoolInit.intInitBad: an identifier in an integer object's static initialiser is accepted, "
              "so `int x = (B)(a + 100);` through a typedef B of _Bool passes, and an enumerator too",
         file=BINIT,
         hunks=[("      | .ident _ | .kw .bool => some t.pos", "      | .kw .bool => some t.pos")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-boolinit-boolkw",
         what="BoolInit.intInitBad: a _Bool cast in an integer object's static initialiser is accepted, "
              "so `int x = (_Bool)(a + 100);` passes",
         file=BINIT,
         hunks=[("      | .ident _ | .kw .bool => some t.pos", "      | .ident _ => some t.pos")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-boolinit-kw",
         what="BoolInit.boolOk: keywords (casts, sizeof) are in the _Bool allowlist, so "
              "`_Bool f = (int *)0 + 1;` passes",
         file=BINIT,
         hunks=[("  | .punct p => boolPunct p\n  | _ => false", "  | .punct p => boolPunct p\n  | .kw _ => true\n  | _ => false")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-boolinit-array",
         what="BoolInit.cHasInt: an array of integers is not checked",
         file=BINIT,
         hunks=[("  | .array (.mk t _ _) _ => cHasInt t\n", "")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-boolinit-qcomma",
         what="BoolInit.initEnd: a comma in the middle operand of '?:' ends the initialiser, so the "
              "arm after it is not checked",
         file=BINIT,
         hunks=[("    else if d == 0 && k == .punct .comma && q == 0 then i",
                 "    else if d == 0 && k == .punct .comma then i")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-boolinit-sizeof",
         what="BoolInit.intInitBad: the operand of sizeof is checked too, so "
              "`sizeof(g) / sizeof(g[0])` is refused",
         file=BINIT,
         hunks=[("      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => intInitBad ts 0 1\n      | .ident _ | .kw .bool",
                 "      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => intInitBad ts 0 0\n      | .ident _ | .kw .bool")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-boolinit-postfix",
         what="BoolInit.intInitBad: the operand of an unparenthesised sizeof never ends, so everything "
              "after `sizeof g[0]` is skipped (`int q = sizeof g[0] + (_Bool)g;` passes)",
         file=BINIT,
         hunks=[("        | .punct .inc | .punct .dec => intInitBad ts 0 2\n        | _ => ordinary ()",
                 "        | .punct .inc | .punct .dec => intInitBad ts 0 2\n        | _ => intInitBad ts 0 2")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-boolinit-eager",
         what="BoolInit.intInitBad: the ordinary step is computed at every token, also where the scan "
              "skips a sizeof operand, so each sizeof doubles the work (exponential)",
         file=BINIT,
         hunks=[("    let ordinary : Unit → Option SrcPos := fun _ => match k with\n"
                 "      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => intInitBad ts 0 1\n"
                 "      | .ident _ | .kw .bool => some t.pos\n"
                 "      -- A type name spelled with `typeof` (C23, GNU `__typeof__`) may be\n"
                 "      -- `_Bool` (`(typeof(true))p`, issue #62).\n"
                 "      | .kw .typeof | .kw .typeofUnqual => some t.pos\n"
                 "      | _ => intInitBad ts 0 0",
                 "    let o : Option SrcPos := match k with\n"
                 "      | .kw .sizeof | .kw .alignof | .kw .gnuAlignof => intInitBad ts 0 1\n"
                 "      | .ident _ | .kw .bool => some t.pos\n"
                 "      | .kw .typeof | .kw .typeofUnqual => some t.pos\n"
                 "      | _ => intInitBad ts 0 0\n"
                 "    let ordinary : Unit → Option SrcPos := fun _ => if o.isSome || ts.length > 0 then o else o")],
         test=(DTESTS, "bool_init_linear")),
    dict(id="m4b-boolinit-zero",
         what="BoolInit.boolInitPtrs: an object without an initialiser (zero-initialised) is refused",
         file=BINIT,
         hunks=[("        | none => if zeroInit g.init then none else some g.loc", "        | none => some g.loc")],
         test=(DTESTS, "bool_init_zero")),
    dict(id="m4b-boolinit-braces",
         what="BoolInit.boolInitBad: the outer braces of a _Bool initialiser are refused",
         file=BINIT,
         hunks=[("  let inner : List Token := if braced then (ts.drop 1).take (ts.length - 2) else ts",
                 "  let inner : List Token := ts")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-tobool-ptr-one",
         what="Lower: a pointer converted to _Bool is 1 whatever its truth, so a null pointer converts "
              "to 1",
         file=LOWER,
         hunks=[("    let ⟨_, _, c⟩ ← condOf v\n    some <$> setFresh ⟨.int .b8 false, .conv (.cmp .ne c (constOf _ _ 0))⟩",
                 "    let ⟨w, s, c⟩ ← condOf v\n    some <$> setFresh ⟨.int .b8 false, .conv (.cmp .ne "
                 "(if v.1 = .ptr then constOf w s 1 else c) (constOf _ _ 0))⟩")],
         test=(BOOL_TESTS, "toBool_values")),
    dict(id="m4b-boolinit-generic",
         what="BoolInit.intInitBad: an unparenthesised generic selection ends the sizeof operand, so "
              "`sizeof _Generic(0, int: a)` is refused",
         file=BINIT,
         hunks=[("        -- A generic selection: its parenthesised group is skipped next.\n"
                 "        | .kw .generic => intInitBad ts 0 1\n", "")],
         test=(DTESTS, "bool_init_ptrs")),
    dict(id="m4b-overflow-errors",
         what="Overflow.overflowIn: an error of the second elaboration (without the system headers' "
              "leniency) is ignored, so an overflow it never reaches passes",
         file="Driver/Overflow.lean",
         hunks=[("    | some d => .incomplete d", "    | some _ => .clean")],
         test=(DTESTS, "overflow_fail_closed")),
]

# Issue #62 (PR #53, Codex round 5): the _Bool follow-ups.
MUTATIONS += [
    dict(id="m4c-boolinit-typeof",
         what="BoolInit.intInitBad: a type name spelled with typeof is accepted, so C23's "
              "`int x = (typeof(true))((int *)0 + 1);` passes",
         file=BINIT,
         hunks=[("      | .kw .typeof | .kw .typeofUnqual => some t.pos\n", "")],
         test=(DTESTS, "bool_init_typeof")),
]

# PR #43, Codex round 3: staging in a stable root, publication by bytes.
MUTATIONS += [
    dict(id="p43r3-root-unchecked",
         what="stagingRoot: TMPDIR used though it is not stable",
         file="Driver/Build.lean",
         hunks=[("    | .ok r => return .ok r\n    | .error w => why := why ++ [w]\n",
                 "    | .ok r => return .ok r\n    | .error _ => return .ok c\n")],
         test=(DTESTS, "staging_stable")),
    dict(id="p43r3-root-no-fallback",
         what="stagingRoot: no /tmp fallback for an unstable TMPDIR",
         file="Driver/Build.lean",
         hunks=[("| none => []) ++ [\"/tmp\"]", "| none => []) ++ []")],
         test=(DTESTS, "staging_stable")),
    dict(id="p43r3-cleanup-recursive",
         what="Staging.cleanup: the intact staging directory removed recursively",
         file="Driver/Build.lean",
         hunks=[("  try IO.FS.removeDir s.dir catch _ => pure ()\n", "  try IO.FS.removeDirAll s.dir catch _ => pure ()\n")],
         test=(DTESTS, "staging_cleanup")),
    dict(id="p43r3-scratch-root",
         what="mkTempDir: the build's scratch directory made in TMPDIR whether or not it is stable",
         file="Driver/Build.lean",
         hunks=[("  let out ← IO.Process.output { cmd := \"mktemp\", args := #[\"-d\", \"-p\", root, \"lean-cc.XXXXXX\"] }\n",
                 "  let out ← IO.Process.output { cmd := \"mktemp\", args := #[\"-d\", \"-p\", t.getD root, \"lean-cc.XXXXXX\"] }\n")],
         test=(DTESTS, "scratch_root")),
]

# PR #43, Codex round 4: publication only into a stable output directory.
MUTATIONS += [
    dict(id="p43r4-outdir-unstable",
         what="stagingPath: an output directory other users can change accepted",
         file="Driver/Build.lean",
         hunks=[("  match ← stableDir odir with\n    | .ok r => pure (r, base)\n", "  match (Except.ok odir : Except String String) with\n    | .ok r => pure (r, base)\n")],
         test=(DTESTS, "staging_publish")),
    dict(id="p43r4-outdir-lexical",
         what="stagingPath: the output's directory used by its path as given, not the validated real path",
         file="Driver/Build.lean",
         hunks=[("    | .ok r => pure (r, base)\n", "    | .ok _ => pure (odir, base)\n")],
         test=(DTESTS, "staging_publish")),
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


# PR #43, Codex round 5: one publication path, through a private
# directory made in the output's directory.
MUTATIONS += [
    dict(id="p43r5-rename-first",
         what="Staging.publish: the staged file renamed onto the output first (its group and inode the staging's)",
         file="Driver/Build.lean",
         hunks=[("  let bytes ← IO.FS.readBinFile s.path\n  let euid ← effectiveUid\n",
                 "  match ← (IO.FS.rename s.path s.out).toBaseIO with\n  | .ok _ => return\n  | .error _ => pure ()\n"
                 "  let bytes ← IO.FS.readBinFile s.path\n  let euid ← effectiveUid\n")],
         test=(DTESTS, "staging_publish")),
    dict(id="p43r5-private-mode",
         what="Staging.publish: the publication's directory made with mode 0755, not private",
         file="Driver/Build.lean",
         hunks=[('args := #["-m", "0700", "--", pd]', 'args := #["-m", "0755", "--", pd]')],
         test=(DTESTS, "staging_publish")),
    dict(id="p43r5-publish-mode",
         what="Staging.publish: the copy published with mode 0644, not the checked file's",
         file="Driver/Build.lean",
         hunks=[("setMode f (linkerMode c.mode (← currentUmask) (img.mode &&& 0o111 != 0))", "setMode f 0o644")],
         test=(DTESTS, "staging_publish")),
    dict(id="p43r5-publish-taken",
         what="Staging.publish: a taken name (a link, a FIFO) fails the publication instead of trying another",
         file="Driver/Build.lean",
         hunks=[("      if (← info pd).isSome then continue\n", "")],
         test=(DTESTS, "staging_publish")),
    dict(id="p43r5-failed-copy-left",
         what="Staging.publish: a failed publication's copy left in its private directory",
         file="Driver/Build.lean",
         hunks=[("    | some true =>\n      try IO.FS.removeFile f catch _ => pure ()\n", "    | some true =>\n")],
         test=(DTESTS, "staging_publish")),
    dict(id="p43r5-failed-dir-left",
         what="Staging.publish: a failed publication's private directory left in the output's directory",
         file="Driver/Build.lean",
         hunks=[("      try IO.FS.removeFile f catch _ => pure ()\n      try IO.FS.removeDir pd catch _ => pure ()\n",
                 "      try IO.FS.removeFile f catch _ => pure ()\n")],
         test=(DTESTS, "staging_publish")),
    dict(id="p43r5-dir-left",
         what="Staging.publish: the private directory left after a successful publication",
         file="Driver/Build.lean",
         hunks=[("  if ours == some true then\n    try IO.FS.removeDir pd catch _ => pure ()\n", "")],
         test=(DTESTS, "staging_publish")),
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
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b => casePastInit seen b\n",
                 "  | .while _ _ | .doWhile _ _ | .for _ _ _ => false\n")],
         test=(INTAKE_TESTS, "switch_past_init_rejected")),
    dict(id="m4-slice1-switch-init-nested",
         what="casePastInit: the labels of a nested switch count for the outer one",
         file=SLICE,
         hunks=[("  | .switch _ _ | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null => false\n\ndef casePastInitArr",
                 "  | .switch _ b => casePastInit seen b\n  | .expr _ | .init _ _ | .goto _ | .break | .continue | .ret _ | .null => false\n\ndef casePastInitArr")],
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

# PR #69, Codex round 1: every GNU case range is refused before
# elaboration (kim-em/lean-c-frontend#92).
MUTATIONS += [
    dict(id="m4-case-range-off",
         what="CaseRange.isRange: a '...' at depth 0 does not make a case label a range, so a GNU "
              "range the frontend drops as empty before conversion is accepted",
         file="Driver/CaseRange.lean",
         hunks=[("    | .punct .ellipsis => if d = 0 then true else isRange ts d q",
                 "    | .punct .ellipsis => if d = 0 then false else isRange ts d q")],
         test=(DTESTS, "case_ranges")),
    dict(id="m4-case-range-ternary",
         what="CaseRange.isRange: the ':' of a conditional expression in a case label ends the label, "
              "so a range after it is missed",
         file="Driver/CaseRange.lean",
         hunks=[("      if d = 0 then (if q = 0 then false else isRange ts d (q - 1)) else isRange ts d q",
                 "      if d = 0 then false else isRange ts d q")],
         test=(DTESTS, "case_ranges")),
]

# Issue #65: the output resolved once; the linker's mode in the output's
# directory; cleanup when a tool cannot be started; empty dependency
# variables count as set.
MUTATIONS += [
    dict(id="i65-resolved-ignored",
         what="stagingPath: the output resolved again, not as build resolved it",
         file="Driver/Build.lean",
         hunks=[("    | some r => pure r\n    | none => resolveOutput out\n",
                 "    | some _ => resolveOutput out\n    | none => resolveOutput out\n")],
         test=(DTESTS, "staging_resolved")),
    dict(id="i65-mode-staged",
         what="Staging.publish: the staged file's mode, not the linker's in the output's directory",
         file="Driver/Build.lean",
         hunks=[("setMode f (linkerMode c.mode (← currentUmask) (img.mode &&& 0o111 != 0))",
                 "setMode f (img.mode &&& 0o777)")],
         test=(DTESTS, "staging_publish")),
    dict(id="i65-mode-umask",
         what="linkerMode: every execute bit added, whatever the umask",
         file="Driver/Build.lean",
         hunks=[("  if exec then (created ||| (0o111 &&& (0o777 - (umask &&& 0o777)))) &&& 0o777 else created &&& 0o777",
                 "  if exec then (created ||| 0o111) &&& 0o777 else created &&& 0o777")],
         test=(DTESTS, "linker_mode")),
    dict(id="i65-mode-noexec",
         what="linkerMode: no execute bit added for an executable",
         file="Driver/Build.lean",
         hunks=[("  if exec then (created ||| (0o111 &&& (0o777 - (umask &&& 0o777)))) &&& 0o777 else created &&& 0o777",
                 "  created &&& 0o777")],
         test=(DTESTS, "linker_mode")),
    dict(id="i65-publish-throw-left",
         what="Staging.publish: a tool that cannot be started skips the cleanup",
         file="Driver/Build.lean",
         hunks=[("    catch e => pure (.error (toString e))\n", "    catch e => throw e\n")],
         test=(DTESTS, "staging_publish")),
    dict(id="i65-dep-env-empty",
         what="depEnvSet: a dependency variable set empty does not count",
         file="Driver/Frontend.lean",
         hunks=[("    if (← getEnv v).isSome then return some v\n",
                 "    if ((← getEnv v).getD \"\") != \"\" then return some v\n")],
         test=(DTESTS, "dep_env_guard")),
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
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b | .switch _ b => sites inits blks scope n b",
                 "  | .while _ _ | .doWhile _ _ | .for _ _ _ | .switch _ _ => (n, [])")],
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
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b | .switch _ b => labelNames b",
                 "  | .while _ _ | .doWhile _ _ | .for _ _ _ | .switch _ _ => []")],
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
         hunks=[("  | load {e ty p fp m c al b off m' v} : e.ty.quals.volatile = false →",
                 "  | load {e ty p fp m c al b off m' v} : True →")],
         test=(VOL_TESTS, "vol_read_not_silent")),
    dict(id="m4v-read-addr",
         what="VolStep.load: the event has the block's address, not the accessed byte's",
         file=C_STEP,
         hunks=[("      VolStep (.op (.conv .lvalue e) ty [.loc p fp]) m (.vol false (base + off) av)",
                 "      VolStep (.op (.conv .lvalue e) ty [.loc p fp]) m (.vol false base av)")],
         test=(VOL_TESTS, "vol_read_stored_value")),
    dict(id="m4v-store-value",
         what="VolStep.store: the event's value is not tied to the stored value",
         file=C_STEP,
         hunks=[("      VolAbi L.target m₂ l.ty.ty v m₃ av →\n", "      (VolAbi L.target m₂ l.ty.ty v m₃ av ∨ m₃ = m₂) →\n")],
         test=(VOL_TESTS, "vol_store_value_is_event")),
    dict(id="m4v-store-clash",
         what="VolStep.store: a volatile store unsequenced with a side effect on its object is defined",
         file=C_STEP,
         hunks=[("      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false⟩ → m₁.Reveal b m₂ base →",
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
         hunks=[("  | .op (.conv .lvalue e) _ [.loc _ _] => e.ty.quals.volatile = true ∧ (accessOf T e.ty).isSome",
                 "  | .op (.conv .lvalue e) _ [.loc _ _] => False ∧ (accessOf T e.ty).isSome")],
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
         hunks=[("  | .expr _ _ (some e) => return .expr (← elabRValue e)",
                 "  | .expr _ _ (some e) => return .expr (← elabRaw e)")],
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

# PR #74, Codex round 1 (issue #75): the output classified on the pinned
# path; the time report checked against it; the cleanup's identity when
# stat cannot be run.
MUTATIONS += [
    dict(id="i75-classify-spelled",
         what="outputTarget: the output classified on its path as spelled, not as resolved",
         file="Driver/Build.lean",
         hunks=[("  return (r, target, ← publishMode target)\n", "  return (r, target, ← publishMode final)\n")],
         test=(DTESTS, "output_target_pinned")),
    dict(id="i75-report-ignored",
         what="timeReportAllowed: the time report written over the resolved output",
         file="Driver/Build.lean",
         hunks=[("  | some o => try pure !(← samePath f o) catch _ => pure false\n", "  | some _ => pure true\n")],
         test=(DTESTS, "time_report_aliases_resolved")),
    dict(id="i75-identity-fallback",
         what="Staging.publish: no in-process identity when stat cannot be run (the copy and its directory left)",
         file="Driver/Build.lean",
         hunks=[("    match ← (System.FilePath.symlinkMetadata pd).toBaseIO with\n    | .ok m => pure (some (m.type == .dir))\n    | .error _ => pure none\n",
                 "    pure none\n")],
         test=(DTESTS, "staging_publish")),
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
         hunks=[("  | .while _ b | .doWhile b _ | .for _ _ b | .switch _ b => hasJumps b\n",
                 "  | .while _ b | .doWhile b _ | .for _ _ b => hasJumps b\n  | .switch _ _ => false\n")],
         test=(INTAKE_TESTS, "hasJumps_found")),
    dict(id="i78-hasjumps-case",
         what="hasJumps: a label under a case or default label not found",
         file=SLICE,
         hunks=[("  | .case _ _ s | .default s => hasJumps s\n", "  | .case _ _ _ | .default _ => false\n")],
         test=(INTAKE_TESTS, "hasJumps_found")),
]

# #57, separate links: the unit records lean-cc's objects carry, and the
# link decision with records in a link's inputs.
UREC = "Driver/UnitRecord.lean"
MUTATIONS += [
    dict(id="urec-decode-count",
         what="UnitRecord.decode: a record whose argument count does not match is accepted",
         file=UREC,
         hunks=[("    if k != args.length then throw", "    if k != args.length && false then throw")],
         test=(DTESTS, "unit_records")),
    dict(id="urec-decode-version",
         what="UnitRecord.decode: a record of another format is accepted",
         file=UREC,
         hunks=[("    if v != version then throw", "    if false then throw")],
         test=(DTESTS, "unit_records")),
    dict(id="urec-decode-empty",
         what="UnitRecord.decode: a record with an empty tag is accepted",
         file=UREC,
         hunks=[("if path.isEmpty || canonical.isEmpty || cwd.isEmpty || tag.isEmpty then", "if path.isEmpty || canonical.isEmpty || cwd.isEmpty then")],
         test=(DTESTS, "unit_records")),
    dict(id="urec-encode-nowarn",
         what="UnitRecord.Record.encode: -w is not recorded (a replay would compile with warnings as errors otherwise decided)",
         file=UREC,
         hunks=[('r.std, if r.noWarnings then "w" else "",', 'r.std, "",')],
         test=(DTESTS, "unit_records")),
    dict(id="urec-asm-type",
         what="UnitRecord.notesOfAsm: the pre-scan of assembly does not find noteAsm's notes",
         file=UREC,
         hunks=[('if bytes.size == n && ls[i+4]? == some s!".long {noteType}" then', 'if bytes.size == n + 1 && ls[i+4]? == some s!".long {noteType}" then')],
         test=(DTESTS, "unit_records")),
    dict(id="build-records-refused",
         what="linkRefusal: a final link whose inputs carry unit records is refused under -fvcc-require-image-check",
         file="Driver/Build.lean",
         hunks=[("if o.requireImageCheck && uncheckedFinalLink o && !records then", "if o.requireImageCheck && uncheckedFinalLink o then")],
         test=(DTESTS, "unit_records")),
    dict(id="build-records-scope",
         what="linkRefusal: a final link of recorded units is not held to the check's scope (-static, a freestanding -pie)",
         file="Driver/Build.lean",
         hunks=[("!(o.inputs.any (·.lang == .c) || records)", "!(o.inputs.any (·.lang == .c))")],
         test=(DTESTS, "unit_records")),
    dict(id="urec-cwd-joined",
         what="CUnit.relativeIn: a relative joined -IDIR is not seen (the record would name no working directory)",
         file="Driver/CUnit.lean",
         hunks=[('then !(dropS a 2).startsWith "/" || relativeIn rest', 'then relativeIn rest')],
         test=(DTESTS, "unit_records")),
]

# PR 61, Codex round 1: the readers of unit records.
MUTATIONS += [
    dict(id="urec-elf-xnum",
         what="UnitRecord.notesOfElf: extended section numbering not read (e_shnum 0 taken for no sections)",
         file=UREC,
         hunks=[("  let shnum ← if shnum0 == 0 then", "  let shnum ← if false then")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-elf-xindex",
         what="UnitRecord.notesOfElf: an e_shstrndx of SHN_XINDEX not read from section header 0",
         file=UREC,
         hunks=[("  let shstrndx ← if shstrndx0 == 0xffff then", "  let shstrndx ← if false then")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-thin-nested",
         what="UnitRecord.members: a thin archive's /NAMEOFFSET:MEMBEROFFSET reference refused",
         file=UREC,
         hunks=[("            if thin then pure (longName k, some m)", "            if false then pure (longName k, some m)")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-map-section-name",
         what="UnitRecord.mapOwners: an input section line with its section name first is not read",
         file=UREC,
         hunks=[("  if !addressAt16 || cs[0]! != ' ' then return none",
                 "  if !addressAt16 || cs[0]! != ' ' || cs[1]! != ' ' then return none")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-map-spaces",
         what="UnitRecord.mapOwners: a file name with a space is cut at it",
         file=UREC,
         hunks=[("  let owner := String.ofList (cs.toList.drop (k + 1))",
                 "  let owner := ((String.ofList (cs.toList.drop (k + 1))).splitOn \" \").getLast?.getD \"\"")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-replay-env",
         what="CUnit.replayCppScript: the dependency-output variables are not cleared for the replay",
         file="Driver/CUnit.lean",
         hunks=[('  "#!/bin/sh\\n" ++ String.join (replayClearedEnv.map (s!"unset {·}\\n")) ++', '  "#!/bin/sh\\n" ++')],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-replay-cd",
         what="CUnit.replayCppScript: the replay's preprocessor does not run in the recorded directory",
         file="Driver/CUnit.lean",
         hunks=[('    s!"cd -- {shQuote cwd} || exit 1\\nexec {shQuote cc} \\"$@\\"\\n"', '    s!"exec {shQuote cc} \\"$@\\"\\n"')],
         test=(DTESTS, "unit_record_readers")),
]
# PR 61, Codex round 2
MUTATIONS += [
    dict(id="urec-elf-shnum-bound",
         what="UnitRecord.notesOfElf: an extended section count not bounded by the file before the headers are read",
         file=UREC,
         hunks=[("  if shoff + shnum * shentsize > b.size then throw", "  if false then throw")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-elf-shstrndx-range",
         what="UnitRecord.notesOfElf: the section name table's index not checked against the count",
         file=UREC,
         hunks=[("  if shstrndx ≥ shnum then throw", "  if false then throw")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-map-0x-owner",
         what="UnitRecord.mapRowOwner: an owner whose path starts with 0x dropped",
         file=UREC,
         hunks=[("  return if owner.isEmpty then none else some owner", "  return if owner.isEmpty || owner.startsWith \"0x\" then none else some owner")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-map-columns",
         what="UnitRecord.mapRowOwner: a size not in its column taken for a row",
         file=UREC,
         hunks=[("  unless (if j > 35 then k == 45 else k ≥ 45) do throw ()", "  unless true do throw ()")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-compat-machine",
         what="UnitRecord.elfForTarget: the ELF machine not read (an i386 library taken for x86-64)",
         file=UREC,
         hunks=[("b.get! 5 == 1 && readLE b 18 2 == some 62", "b.get! 5 == 1")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-compat-mixed",
         what="UnitRecord.archiveCompat: an archive of 32- and 64-bit members taken for one ld skips",
         file=UREC,
         hunks=[("else if flags.all (!·) then some false else none", "else some false")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-dup-members",
         what="UnitRecord.memberRecords: two members of one name in an archive with records not refused",
         file=UREC,
         hunks=[("  if ms.size > 1 && idx.any (!·.2.isEmpty) then", "  if false && idx.any (!·.2.isEmpty) then")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-cpath-relative",
         what="CUnit.relativeSearchPath: a relative include-path directory not seen (no working directory recorded)",
         file="Driver/CUnit.lean",
         hunks=[("  (CFrontend.ExternalCpp.splitSearchPath v).any (!·.startsWith \"/\")", "  (CFrontend.ExternalCpp.splitSearchPath v).any (fun _ => false)")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="cunit-checked-bytes",
         what="CUnit.hasCheckedBytes: a unit of labels alone taken for one with code or data",
         file="Driver/CUnit.lean",
         hunks=[("  us.any fun u => u.pieces.any fun p => p.dirs.any (·.size > 0)", "  us.any fun u => u.pieces.any fun p => !p.dirs.isEmpty")],
         test=(DTESTS, "unit_record_readers")),
]

# PR 61, Codex round 3 (docs/design/MUTATIONS.md): the include-path
# variables in the record, and a map owner's archive found by its member.
MUTATIONS += [
    dict(id="urec-record-cpath",
         what="UnitRecord.Record.encode: the compile's C_INCLUDE_PATH written as its CPATH (the replay searches other directories)",
         file=UREC,
         hunks=[("    r.cpath, r.cIncludePath, toString r.cppArgs.length]", "    r.cpath, r.cpath, toString r.cppArgs.length]")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-split-first",
         what="UnitRecord.pickSplit: of several archives with the owner's member, the first taken",
         file=UREC,
         hunks=[("  | _ => .error s!\"lean-cc: the link's map names {owner}, which reads as a member of more than one",
                 "  | _ => if true then .ok (hits.headD (\"\", [])).2 else .error s!\"lean-cc: the link's map names {owner}, which reads as a member of more than one")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-split-none",
         what="UnitRecord.pickSplit: an owner no archive has a member for taken to have no records, though the link has some",
         file=UREC,
         hunks=[("  | [] => if !records then .ok [] else .error", "  | [] => if true then .ok [] else .error")],
         test=(DTESTS, "unit_record_readers")),
]

# PR 61, Codex round 4 (docs/design/MUTATIONS.md): the files the map says
# the link loaded, and GCC's dependency escaping read back exactly.
MUTATIONS += [
    dict(id="urec-map-loads-absolute",
         what="UnitRecord.mapLoads: a LOAD row with a relative path not read (a linker script's DSO missed)",
         file=UREC,
         hunks=[('    if l.startsWith "LOAD " then some (dropS l 5) else none).toArray',
                 '    if l.startsWith "LOAD /" then some (dropS l 5) else none).toArray')],
         test=(DTESTS, "unit_record_readers")),
    dict(id="build-make-even-escape",
         what="makeWordsStep: an even run of backslashes before a space escapes it too",
         file="Driver/Build.lean",
         hunks=[("    else if k % 2 == 1 then { st with cur := st.cur ++ bs (k / 2) |>.push c, ne := true }",
                 "    else if k > 0 then { st with cur := st.cur ++ bs (k / 2) |>.push c, ne := true }")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="build-make-undoubled",
         what="makeWordsStep: the backslashes before an escaped space not halved (GCC's doubling not undone)",
         file="Driver/Build.lean",
         hunks=[("    else if k % 2 == 1 then { st with cur := st.cur ++ bs (k / 2) |>.push c, ne := true }",
                 "    else if k % 2 == 1 then { st with cur := st.cur ++ bs (k - 1) |>.push c, ne := true }")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="build-make-hash",
         what="makeWordsStep: the backslash before '#' kept",
         file="Driver/Build.lean",
         hunks=[("  else if c == '#' then { st with cur := st.cur ++ bs (k - 1) |>.push '#', ne := true }",
                 "  else if c == '#' then { st with cur := st.cur ++ bs k |>.push '#', ne := true }")],
         test=(DTESTS, "unit_record_readers")),
]

# PR 61, Codex round 5 (docs/design/MUTATIONS.md): GCC's LTO partition
# objects, which the map loads and gcc removes.
MUTATIONS += [
    dict(id="urec-ltrans-any-dir",
         what="UnitRecord.isLtransTemp: an ltrans name in any directory taken for gcc's temporary",
         file=UREC,
         hunks=[("  trim dir == trim tmp && tag.length == 8", "  tag.length == 8")],
         test=(DTESTS, "unit_record_readers")),
    dict(id="urec-ltrans-no-number",
         what="UnitRecord.isLtransTemp: an ltrans name without its partition number accepted",
         file=UREC,
         hunks=[("     !n.isEmpty && n.all Char.isDigit)", "     n.all Char.isDigit)")],
         test=(DTESTS, "unit_record_readers")),
]

# PR 61 rebased onto PR #43 (docs/design/MUTATIONS.md): the replay's
# frontend sees the dependency variables its preprocessor unsets.
MUTATIONS += [
    dict(id="cunit-replay-env-guard",
         what="CUnit.replayGetEnv: the dependency variables passed through (frontendSlice's guard refuses the replay)",
         file="Driver/CUnit.lean",
         hunks=[("  if replayClearedEnv.contains v then pure none else getEnv v", "  getEnv v")],
         test=(DTESTS, "replay_env")),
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
         hunks=[("      Red X (.op (.builtin b args) ty [.val (.int a) fp]) m (.val (.int r) fp.settle) m",
                 "      Red X (.op (.builtin b args) ty [.val (.int a) fp]) m (.val (.int a) fp.settle) m")],
         test=(C_TESTS, "popcount_step")),
    dict(id="m4-bi-builtin-settle",
         what="Red.builtin: the operand's accesses stay unsettled when the builtin returns (x = __builtin_popcount(x++) undefined)",
         file=C_EXPR,
         hunks=[("      Red X (.op (.builtin b args) ty [.val (.int a) fp]) m (.val (.int r) fp.settle) m",
                 "      Red X (.op (.builtin b args) ty [.val (.int a) fp]) m (.val (.int r) fp) m")],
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
         hunks=[("  | .builtin b _, _ => bitWidthOk b = true", "  | .builtin _ _, _ => True")],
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
         hunks=[("  | .builtin .unreachable _, _ => True\n", "")],
         test=(C_TESTS, "unreachable_inSlice")),
    dict(id="m4-bi-slice1-memcpy",
         what="Slice: __builtin_memcpy is not refused",
         file=SLICE,
         hunks=[("  | .builtin .memcpy _ => some \"__builtin_memcpy is outside the slice\"\n", "")],
         test=(INTAKE_TESTS, "other_builtins_rejected")),
    dict(id="m4-bi-slice1-args",
         what="Slice.checkNode: a builtin's operands are not checked",
         file=SLICE,
         hunks=[("  | .builtin _ args => checkArgs args\n", "  | .builtin _ _ => ok\n")],
         test=(INTAKE_TESTS, "bit_builtin_operand_checked")),
    dict(id="m4-bi-typed1-width",
         what="Typed.bitOperandOk: the operand may be of any width",
         file=TYPED,
         hunks=[("  | some (.int k) => k != .bool && !Target.x86_64_linux.isSigned k && Target.x86_64_linux.intWidth k == w",
                 "  | some (.int k) => k != .bool && !Target.x86_64_linux.isSigned k")],
         test=(LOWER_TESTS, "typed_bit_builtins")),
    dict(id="m4-bi-typed1-signed",
         what="Typed.bitOperandOk: the operand may be signed",
         file=TYPED,
         hunks=[("  | some (.int k) => k != .bool && !Target.x86_64_linux.isSigned k && Target.x86_64_linux.intWidth k == w",
                 "  | some (.int k) => k != .bool && Target.x86_64_linux.intWidth k == w")],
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
         hunks=[("  | .builtin _ args => scArgs B args\n", "")],
         test=(SCOPE_TESTS, "scN_builtin")),
    dict(id="m4-bi-lower-clz-le",
         what="BitOps.clzE: counts the k with x <= 2^k, not x < 2^k",
         file="VerifiedCC/Compile/BitOps.lean",
         hunks=[("(.conv (.cmp .lt x (c64 (2 ^ n))))", "(.conv (.cmp .le x (c64 (2 ^ n))))")],
         test=(LOWER_TESTS, "lower_bit_values")),
    dict(id="m4-bi-lower-ctz-mask",
         what="BitOps.ctzE: the mask of the j + 1 low bits is of j",
         file="VerifiedCC/Compile/BitOps.lean",
         hunks=[("(c64 (2 ^ (n + 1) - 1))", "(c64 (2 ^ n - 1))")],
         test=(LOWER_TESTS, "lower_bit_values")),
    dict(id="m4-bi-lower-bswap-shift",
         what="BitOps.bswapE: a byte shifted by n bits, not 8n",
         file="VerifiedCC/Compile/BitOps.lean",
         hunks=[("(c64 (8 * n))", "(c64 n)")],
         test=(LOWER_TESTS, "lower_bit_values")),
    dict(id="m4-bi-lower-popcount-bit",
         what="BitOps.bitAt: two bits at a position, not one",
         file="VerifiedCC/Compile/BitOps.lean",
         hunks=[("(.shift .shr x (c64 i)) (c64 1)", "(.shift .shr x (c64 i)) (c64 3)")],
         test=(LOWER_TESTS, "lower_bit_values")),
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
IMGFAST = "VerifiedCC/Target/ImageFast.lean"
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
    dict(id="i94-check-relayout",
         what="checkFast: the model's own symbol values (a layout for each lookup), not the label map's",
         file=IMGFAST,
         hunks=[("  let M := modelOfMap m\n  sectionErrors L R",
                 "  let M := L.model\n  sectionErrors L R")],
         test=(IMGTESTS, "check_fast")),
    dict(id="i94-decode-withaddrs",
         what="decodeErrorsFast: the directives numbered by the quadratic Piece.withAddrs, not addrsOf",
         file=IMGFAST,
         hunks=[("decodeErrorsWith R (ourInstrsWith L fun p => addrsOf p.base p.dirs)",
                 "decodeErrorsWith R (ourInstrsWith L Piece.withAddrs)")],
         test=(IMGTESTS, "check_fast")),
]

# Milestone 4, __builtin_trap (B-2, ids m4-trap-*): the trap state at every
# level (C, Lc, Cfg, flat, Mx, the open target), its lowering, its
# selection and emission (ud2), and the intake (Slice, Typed).
SEQ = "VerifiedCC/Backend/X64/Seq.lean"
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
    dict(id="m4-trap-lc",
         what="Lc Step.trap: the statement trap halts",
         file=LC_SEM,
         hunks=[("  | trap {k a stk m} : Step (.stmt .trap k a stk m) none .trapped",
                 "  | trap {k a stk m} : Step (.stmt .trap k a stk m) none .halted")],
         test=(LC_TESTS, "lc_trap")),
    dict(id="m4-trap-cfg",
         what="Cfg Step.trap: the terminator trap halts",
         file=CFG_SEM,
         hunks=[("  | trap {a stk m} : Step (.run [] .trap a stk m) none .trapped",
                 "  | trap {a stk m} : Step (.run [] .trap a stk m) none .halted")],
         test=(CFG_TESTS, "cfg_trap")),
    dict(id="m4-trap-flat",
         what="Flat FStep.trap: the terminator trap halts",
         file=FLAT_CFG,
         hunks=[("  | trap {a stk m} : FStep (.run a [] .trap stk m) none .trapped",
                 "  | trap {a stk m} : FStep (.run a [] .trap stk m) none .halted")],
         test=(FLAT_TESTS, "flat_trap")),
    dict(id="m4-trap-mx",
         what="Mx Step.trap: the terminator trap halts",
         file=MX_SEM,
         hunks=[("  | trap {a stk m} : Step (.run a [] .trap stk m) none .trapped",
                 "  | trap {a stk m} : Step (.run a [] .trap stk m) none .halted")],
         test=(MX_TESTS, "mx_trap")),
    dict(id="m4-trap-lin",
         what="Linearise.go: trap ends its block with a return",
         file=LIN,
         hunks=[("  | .trap, _, _, s => (([], .trap), s)", "  | .trap, _, _, s => (([], .ret none), s)")],
         test=(LIN_TESTS, "lin_trap")),
    dict(id="m4-trap-sel",
         what="Select.selTerm: trap is selected as a return",
         file=SEL,
         hunks=[("  | .trap => ([], .trap)", "  | .trap => ([], .ret none)")],
         test=(SEL_TESTS, "sel_trap")),
    dict(id="m4-trap-seq",
         what="SCtx.term: trap is emitted as hlt, not ud2",
         file=SEQ,
         hunks=[("  | .trap => ([i64 (w := .W64) .ud2], [])", "  | .trap => ([i64 (w := .W64) .hlt], [])")],
         test=(EMIT_TESTS, "term_trap_ud2")),
    dict(id="m4-trap-lower",
         what="Lower.rvalueNode: __builtin_trap() emits nothing",
         file=LOWER,
         hunks=[("    emit .trap\n", "")],
         test=(LOWER_TESTS, "lower_trap")),
    dict(id="m4-trap-typed1",
         what="Typed: __builtin_trap() is not typed",
         file=TYPED,
         hunks=[("(b == .unreachable || b == .trap) && isVoidTy ty", "b == .unreachable && isVoidTy ty")],
         test=(LOWER_TESTS, "typed_bit_builtins")),
    dict(id="m4-trap-slice1",
         what="Slice: __builtin_trap is refused",
         file=SLICE,
         hunks=[("  | .builtin .memcpy _ => some \"__builtin_memcpy is outside the slice\"\n",
                 "  | .builtin .memcpy _ => some \"__builtin_memcpy is outside the slice\"\n"
                 "  | .builtin .trap _ => some \"__builtin_trap is outside the slice\"\n")],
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
         hunks=[("then 0 else 1)) (f₁ ++ f₂ ++ f₃).settle) m'", "then 0 else 1)) (f₁ ++ f₂ ++ f₃)) m'")],
         test=(C_TESTS_OVF, "ovf_add_step")),
    dict(id="m4-ovf-store-in-footprint",
         what="Red.overflow: the store is in the value's footprint, unsettled",
         file=C_EXPR,
         hunks=[("then 0 else 1)) (f₁ ++ f₂ ++ f₃).settle) m'",
                 "then 0 else 1)) ((f₁ ++ f₂ ++ f₃).settle ++ [⟨true, b, off, c.size, false⟩])) m'")],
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

# Milestone 4, the overflow-checking builtins, lowered (B-3, add and sub):
# the two-word sets (Compile/Overflow), the intake (Slice, Typed).
OVF_LOWER = "VerifiedCC/Compile/Overflow.lean"
MUTATIONS += [
    dict(id="m4-ovf-lower-carry",
         what="Overflow.sets: the carry of an addition compares the operands the wrong way round",
         file=OVF_LOWER,
         hunks=[("(.conv (.cmp .lt (u (n + 4)) (u n)) : U64)", "(.conv (.cmp .lt (u n) (u (n + 4))) : U64)")],
         test=(LOWER_TESTS, "lower_ovf_values")),
    dict(id="m4-ovf-lower-borrow",
         what="Overflow.sets: a subtraction borrows when the low words are equal",
         file=OVF_LOWER,
         hunks=[("(.conv (.cmp .lt (u n) (u (n + 2))) : U64)", "(.conv (.cmp .le (u n) (u (n + 2))) : U64)")],
         test=(LOWER_TESTS, "lower_ovf_values")),
    dict(id="m4-ovf-lower-high",
         what="Overflow.highOf: zero has the high word of a negative operand",
         file=OVF_LOWER,
         hunks=[("(.conv (.cmp .lt e (.const 0)))", "(.conv (.cmp .le e (.const 0)))")],
         test=(LOWER_TESTS, "lower_ovf_values")),
    dict(id="m4-ovf-lower-fit-hi",
         what="Overflow.fit: only the low words are compared",
         file=OVF_LOWER,
         hunks=[("(.conv (.cmp .ne (u hi) (u (b + 2)))) : U64)", "(c64 0) : U64)")],
         test=(LOWER_TESTS, "lower_ovf_values")),
    dict(id="m4-ovf-lower-store-lo",
         what="Overflow.rkOff: the store is of the unconverted low word's temporary",
         file=OVF_LOWER,
         hunks=[("  | _ => 7\n", "  | _ => 4\n")],
         test=("VerifiedCC/Proof/Lower/ExprOverflow.lean", "ovf_tail")),
    dict(id="m4-ovf-slice-mul",
         what="Slice: __builtin_mul_overflow is accepted",
         file=SLICE,
         hunks=[("  | .builtin (.overflow .mul) _ => some \"__builtin_mul_overflow is outside the slice\"\n", "")],
         test=(INTAKE_TESTS, "overflow_builtins")),
    dict(id="m4-ovf-typed-mul",
         what="Typed: an overflow-checking multiplication is typed",
         file=TYPED,
         hunks=[("=> o != .mul && expr X a", "=> expr X a")],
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
    dict(id="i109-labels-relayout",
         what="labelMap: the labels of Linked.exe's withAddresses, which recurs for each directive",
         file=IMGFAST,
         hunks=[("ofFirst (labelsAt (addressed L))", "ofFirst (labelsAt L.exe.withAddresses)")],
         test=(IMGTESTS, "layout_tail")),
    dict(id="i109-calltarget-relayout",
         what="callTargetProblemsFast: the program laid out by Linked.exe's withAddresses",
         file=IMGCHECK,
         hunks=[("    let ws := addressed L\n", "    let ws := L.exe.withAddresses\n")],
         test=(IMGTESTS, "layout_tail")),
    dict(id="i109-sym-slow",
         what="checkFast: the symbols by LinkCheck.symErrors, a search and a layout for each symbol",
         file=IMGFAST,
         hunks=[("    symErrorsFast m L R\n", "    symErrors L R\n")],
         test=(IMGTESTS, "check_fast")),
    dict(id="i109-sym-find",
         what="symErrorsFast: the image's symbols searched for each symbol, not by symMap",
         file=IMGFAST,
         hunks=[("  let syms := symMap R\n", ""),
                ("symErrorsWith L (fun n => syms[n]?)", "symErrorsWith L (fun n => R.symbols.find? (·.name == n))")],
         test=(IMGTESTS, "check_fast")),
    dict(id="i109-readback-own-map",
         what="checkFile: the read-back builds its own labels' map, a second layout",
         file=IMGCHECK,
         hunks=[("++ readBackProblemsFast m L R listing ++", "++ readBackProblemsFast (labelMap L) L R listing ++")],
         test=(IMGTESTS, "check_fast")),
]

# --- Issue #79: a designator in the initialiser of an automatic object
# with a volatile part is refused (Driver/VolInit.lean;
# docs/design/MUTATIONS.md, *Issue 79*).
VOLINIT = "Driver/VolInit.lean"
MUTATIONS += [
    dict(id="i79-voldesig-any-type",
         what="VolInit.volDesignators: every automatic object is checked, so a designator in one with no volatile part is refused",
         file=VOLINIT,
         hunks=[("      if !VerifiedCC.Frontend.Slice.QualType.volatileHeld v.type then none else\n",
                 "      if false then none else\n")],
         test=("tests/lean/DriverTests.lean", "vol_designators")),
    dict(id="i79-voldesig-none",
         what="VolInit.volDesignators: an initialiser found is never refused",
         file=VOLINIT,
         hunks=[("        | some (some ts) => designatorAt ts (.punct .semi)", "        | some (some _) => none")],
         test=("tests/lean/DriverTests.lean", "vol_designators")),
    dict(id="i79-voldesig-after-comma",
         what="VolInit.designatorAt: only a designator right after a '{' is found, not one after a ','",
         file=VOLINIT,
         hunks=[("    let start := prev == .punct .lbrace || prev == .punct .comma\n",
                 "    let start := prev == .punct .lbrace\n")],
         test=("tests/lean/DriverTests.lean", "vol_designators")),
    dict(id="i79-voldesig-compound",
         what="VolInit.volDesignators: a compound literal's initialiser is looked for after an '='",
         file=VOLINIT,
         hunks=[("initTokens toks i v.source.isEmpty", "initTokens toks i false")],
         test=("tests/lean/DriverTests.lean", "vol_designators")),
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

def module_of(path):
    if path.startswith(TESTS_SRC):
        path = path[len(TESTS_SRC):]
    return path[:-len(".lean")].replace("/", ".")


def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return p.returncode, p.stdout


class CopyError(Exception):
    pass


def copy_private(src, dst):
    """Copy the tree SRC to DST so that nothing in DST is shared with
    another tree: every symlink under SRC (or SRC itself, e.g. a
    symlinked `.lake` or `.lake/build`, which a cache setup may point at a
    shared directory) is copied through, as the real files and directories
    it points to. Otherwise a mutant's `lake build` would write its
    outputs (.olean, .ilean, traces) through the symlink into the shared
    target, corrupting the baseline, the other mutants and the working
    tree's build. A dangling or cyclic symlink is refused (CopyError), and
    DST is checked to contain no symlink at all."""
    try:
        shutil.copytree(src, dst, symlinks=False)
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
        shutil.copy2(os.path.join(ROOT, rel), os.path.join(dest, rel))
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


def main(argv):
    jobs, keep, full, ids = 4, False, False, []
    it = iter(argv)
    for a in it:
        if a == "-j":
            jobs = int(next(it))
        elif a == "--full":
            full = True
        elif a == "--keep":
            keep = True
        elif a == "--list":
            for m in MUTATIONS:
                print(f"{m['id']:20} {m['file']:30} {m['test'][1]:28} {m['what']}")
            return 0
        else:
            ids.append(a)
    muts = [m for m in MUTATIONS if not ids or m["id"] in ids]
    unknown = set(ids) - {m["id"] for m in MUTATIONS}
    if unknown:
        sys.exit("mutation-check: unknown mutation " + ", ".join(sorted(unknown)))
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
         hunks=[("    !CType.boolHeld m.type.ty &&\n", "")],
         test=(STRUCTS_TESTS, "comp_bool_member")),
    dict(id="m4s-rb53-bool-member-array",
         what="Slice.CType.boolHeld: an array of _Bool is not seen",
         file=SLICE,
         hunks=[("  | .array (.mk t _ _) _ => CType.boolHeld t\n", "")],
         test=(STRUCTS_TESTS, "comp_bool_member")),
    dict(id="m4s-rb53-comp-init",
         what="BoolInit.boolInitPtrs: a structure or union object's initialiser is not scanned",
         file="Driver/BoolInit.lean",
         hunks=[("    if g.init.isSome && (cHasInt g.type.ty || cHasComp g.type.ty) then",
                 "    if g.init.isSome && cHasInt g.type.ty then")],
         test=("tests/lean/DriverTests.lean", "bool_init_comp")),
    dict(id="m4s-rb53-comp-typedef",
         what="BoolInit.compInitBad: a typedef name of _Bool is not refused",
         file="Driver/BoolInit.lean",
         hunks=[("    | .ident n => bt.contains n\n    | _ => false).map (·.pos)", "    | _ => false).map (·.pos)")],
         test=("tests/lean/DriverTests.lean", "bool_init_comp")),
    dict(id="m4s-rb53-comp-typeof",
         what="BoolInit.compInitBad: typeof is not refused",
         file="Driver/BoolInit.lean",
         hunks=[("    | .kw .bool | .kw .typeof | .kw .typeofUnqual => true\n    | .ident n => bt.contains n",
                 "    | .kw .bool => true\n    | .ident n => bt.contains n")],
         test=("tests/lean/DriverTests.lean", "bool_init_comp")),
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
    dict(id="m4s-r4-align-brace",
         what="Driver.alignGroupEnd: a brace in an attribute's arguments (a structure defined there) is not refused",
         file="Driver/Frontend.lean",
         hunks=[("      | .punct .lbrace => alignGroupEnd toks fuel (i + 1) depth a true",
                 "      | .punct .lbrace => alignGroupEnd toks fuel (i + 1) depth a br")],
         test=("tests/lean/DriverTests.lean", "aligned_member_at")),
    dict(id="m4s-r4-align-allow-user",
         what="Driver.alignedMemberAt: max_align_t's shape is admitted from any file, not only a system header",
         file="Driver/Frontend.lean",
         hunks=[("if sys pos.file && alignedAllowed.contains text then none", "if alignedAllowed.contains text then none")],
         test=("tests/lean/DriverTests.lean", "aligned_member_at")),
    dict(id="m4s-r4-member-nested-array",
         what="Slice.memberAlign: only one level of arrays (an array of arrays has no alignment checked)",
         file=SLICE,
         hunks=[("  | .array (.mk t _ _) _ => memberAlign cs t\n", "  | .array (.mk t _ _) _ => VerifiedCC.C.elemAlign Target.x86_64_linux cs t\n")],
         test=(STRUCTS_TESTS, "comp_member_nested_array")),
    dict(id="m4s-r4-enum-unused",
         what="Slice.checkEnumReach: an unused declaration's type is checked (the unit is refused, not left to the link check)",
         file=SLICE,
         hunks=[("  let gs := p.globals.toList.filter fun g => g.status != .declaration || used g.symbol\n",
                 "  let gs := p.globals.toList\n")],
         test=(STRUCTS_TESTS, "enum_reach_unit")),
    dict(id="m4s-r4-enum-link",
         what="CLinkCheck.wfCheck: the declarations of a linked symbol are not checked for enumerated members",
         file="Driver/CLinkCheck.lean",
         hunks=[("  core && enumUnitsOK L\n", "  core && true\n")],
         test=("tests/lean/DriverTests.lean", "link_enum_unused")),
    dict(id="m4s-r4-enum-link-fun",
         what="CLinkCheck.enumUnitsOK: a function's declarations are not checked for enumerated members",
         file="Driver/CLinkCheck.lean",
         hunks=[("        (P.functions.toList.filter fun f => decide (symOf u f.symbol f.linkage ∈ syms)).flatMap",
                 "        (([] : List FunctionDecl).filter fun f => decide (symOf u f.symbol f.linkage ∈ syms)).flatMap")],
         test=("tests/lean/DriverTests.lean", "link_enum_unused")),
    dict(id="m4s-r4-enum-link-obj",
         what="CLinkCheck.enumUnitsOK: an object's declarations are not checked for enumerated members",
         file="Driver/CLinkCheck.lean",
         hunks=[("      (P.globals.toList.filter fun g => decide (symOf u g.symbol g.linkage ∈ syms)).flatMap",
                 "      (([] : List GlobalVar).filter fun g => decide (symOf u g.symbol g.linkage ∈ syms)).flatMap")],
         test=("tests/lean/DriverTests.lean", "link_enum_unused")),
    dict(id="m4s-r4-decl-used",
         what="CLinkCheck.declUsedB: every declaration counts as used (an unused incomplete one must have a size)",
         file="Driver/CLinkCheck.lean",
         hunks=[("  d.2.status != .declaration ||\n    match L.units[d.1]? with", "  true ||\n    match L.units[d.1]? with")],
         test=("tests/lean/DriverTests.lean", "link_incomplete_unused")),
    dict(id="m4s-r4-enum-unused-fun",
         what="Slice.checkEnumReach: an unused function declaration's type is checked (the unit is refused, not left to the link check)",
         file=SLICE,
         hunks=[("  let fs := p.functions.toList.filter fun f => f.body.isSome || f.definition != .none || used f.symbol\n",
                 "  let fs := p.functions.toList\n")],
         test=("tests/lean/DriverTests.lean", "enum_reach_unused_fun")),
    dict(id="m4s-r4-enum-used-fun",
         what="Slice.checkEnumReach: a function the unit declares and calls is left to the link check",
         file=SLICE,
         hunks=[("f.definition != .none || used f.symbol\n", "f.definition != .none\n")],
         test=("tests/lean/DriverTests.lean", "enum_reach_unused_fun")),
]


# Issue #91 (Codex rounds on PR #90 and PR #102): wfCheck is the whole
# link check (C.Linked.WF and the enumerated-type guard), the guard walks
# each unit's table once, and the member-alignment scan names a brace.
MUTATIONS += [
    dict(id="i91-wfcheck-ast",
         what="CLinkCheck.wfCheck: units whose structures hold different enumerated types at one index pass the link check an AST caller runs",
         file="Driver/CLinkCheck.lean",
         hunks=[("def wfCheckWith (core : Bool) (L : Linked) : Bool :=\n  core && enumUnitsOK L\n",
                 "def wfCheckWith (core : Bool) (L : Linked) : Bool :=\n  core && (enumUnitsOK L || true)\n")],
         test=(DTESTS, "link_check_ast")),
    dict(id="i91-enum-per-decl",
         what="CLinkCheck.enumWalks: one walk per root (declaration type), not one per unit",
         file="Driver/CLinkCheck.lean",
         hunks=[("  L.units.zipIdx.map fun (P, u) =>\n    (P.composites,\n",
                 "  L.units.zipIdx.flatMap fun (P, u) => List.map (fun r => (P.composites, [r])) <|\n    (\n")],
         test=(DTESTS, "enum_units_once")),
    dict(id="i91-align-brace-reason",
         what="Driver.alignGroupHit: a brace in an attribute's arguments is reported as a member's alignment specifier",
         file="Driver/Frontend.lean",
         hunks=[("  if br then some .brace else if inBody && a then some .member else rest ()",
                 "  if br then some .member else if inBody && a then some .member else rest ()")],
         test=(DTESTS, "aligned_brace_reason")),
    dict(id="i91-align-brace-std",
         what="Driver.alignedScan: a brace in a standard attribute's arguments ([[...]]) is not refused",
         file="Driver/Frontend.lean",
         hunks=[("          let (j, a, br) := alignGroupEnd toks (toks.size + 1) i 0 false false\n          alignGroupHit inBody a br",
                 "          let (j, a, br) := alignGroupEnd toks (toks.size + 1) i 0 false false\n          alignGroupHit inBody a false")],
         test=(DTESTS, "aligned_brace_reason")),
]

# Issue #111 (Codex round 2 on PR #102): problem runs wfCore once, and the
# walks counted are the guard's own.
MUTATIONS += [
    dict(id="i111-problem-core-twice",
         what="CLinkCheck.problem: when wfCore passes and the enumerated-type guard fails, symOK is searched over every symbol again",
         file="Driver/CLinkCheck.lean",
         hunks=[("  else if core then some (enumProblem L)\n",
                 "  else if core then (match L.syms.find? (!symOK L ·) with\n"
                 "      | some s => some s!\"the declarations of '{s.name}' do not agree (C11 6.9p5, 6.2.7p2: C.Linked.WF)\"\n"
                 "      | none => some (enumProblem L))\n")],
         test=(DTESTS, "problem_core_once")),
    dict(id="i111-walks-bypass",
         what="CLinkCheck.enumUnitsOK: walks enumWalks itself, not through enumUnitsOKBy, so the counted walks are not the guard's",
         file="Driver/CLinkCheck.lean",
         hunks=[("  Id.run (enumUnitsOKBy (fun cs roots => pure (enumWalk cs roots)) L)",
                 "  (enumWalks L).all fun (cs, roots) => enumWalk cs roots")],
         test=(DTESTS, "enumUnitsOK_eq")),
]


# Issue #121 (Codex round 1 on PR #120): coreProblem names the link's
# target, and the enumerated-type guard walks every unit, not the first.
MUTATIONS += [
    dict(id="i121-core-target-fixed",
         what="CLinkCheck.coreProblem: names x86_64-linux whatever the link's target",
         file="Driver/CLinkCheck.lean",
         hunks=[('    some s!"a unit was not elaborated for {L.target.name}"\n',
                 '    some "a unit was not elaborated for x86_64-linux"\n')],
         test=(DTESTS, "core_problem_target")),
    dict(id="i121-walk-first-unit",
         what="CLinkCheck.enumWalks: only the first unit is walked",
         file="Driver/CLinkCheck.lean",
         hunks=[("  L.units.zipIdx.map fun (P, u) =>\n",
                 "  (L.units.zipIdx.take 1).map fun (P, u) =>\n")],
         test=(DTESTS, "enum_second_unit")),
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

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
