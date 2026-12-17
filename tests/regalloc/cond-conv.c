/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Compiled by lean-cc and run (tests/regalloc-corpus.sh): the operands
   of `d ? -1 : 4294967299UL` have the usual arithmetic conversions
   applied (C17
   6.5.15p5), so the result is an unsigned long, and SSA construction
   passes it to the join as an unsigned long block parameter. conv(1) is
   -1 converted to unsigned long, ULONG_MAX (C17 6.3.1.3p2), and conv(0)
   is 4294967299, 2^32 + 3, whose upper bits a copy that truncated to 32
   bits and sign-extended would lose (ULONG_MAX would survive it). Strict C17; the driver, host/condconv-main.c, prints both. */
unsigned long conv(int d) { return d ? -1 : 4294967299UL; }
