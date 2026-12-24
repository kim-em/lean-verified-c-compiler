/* SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Lean FRO, LLC.

   scripts/tracker/packages/nauty/rngstub.c: an aborting stand-in for nauty
   2.9.3's naurng.c in the tracker's nauty-canon16 and nauty-canonio rows
   (programs.toml). naurng.c's licence is unverified (tests/MANIFEST), so
   this repository does not commit it or its parse tree. Written for this
   repository; no code was copied from nauty.

   Of naurng.c's functions, these rows' units refer to one: ran_nextran,
   through naurng.h's KRAN, in schreier.c's random Schreier-Sims, which
   densenauty runs only with options.schreier set. Both rows' drivers keep
   nauty's default, schreier off, so no run calls it. Here it calls abort,
   so the rows' theorems cover nauty with the random-number generator
   unreachable: abort is not one of the rows' library functions (their
   worlds list putchar and malloc, and canonio's getchar and free), so an
   execution that called it would break Common.CallsOK (every external call
   an execution makes is to a function of the world's), which both
   statements require, whatever the environment then did. Natively, a run
   that reached it would abort. tests/tracker_test.py checks that both
   drivers give the same output with this file and with the release's
   naurng.c. naurng.h is included so that this definition is checked
   against the declaration schreier.c sees (C17 6.7p4, and 6.2.7p2 across
   the units). */

#include <stdlib.h>
#include "naurng.h"

unsigned long long ran_nextran(void)
{
    abort();
}
