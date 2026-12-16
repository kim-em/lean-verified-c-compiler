/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Compiled by lean-cc and run (tests/regalloc-corpus.sh; SSA.md section
   10): only the selected arm of a conditional is evaluated (C17
   6.5.15p4). pick(0) takes the second arm, 210 / 5 = 42, and pick(5)
   the first, 100 / 5 = 20. Both runs are defined, and in each the arm
   not selected divides by zero, so evaluating it (moving its
   computation into the branch's edge arguments, say) traps. The
   driver, host/cond-main.c, prints the results. */
int pick(int d) { return d ? 100 / d : 210 / (5 - d); }
