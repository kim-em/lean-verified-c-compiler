/* SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Lean FRO, LLC.

   scripts/tracker/packages/nauty/lvccrng.c: the random numbers of the
   tracker's nauty-canon16 and nauty-canonio rows (programs.toml), linked in
   place of nauty 2.9.3's naurng.c, whose licence tests/MANIFEST records as
   unverified. Written for this repository; no code was copied from nauty.
   It provides the functions of naurng.c these units need, with naurng.h's
   signatures:
   ran_nextran (NEXTRAN, KRAN and GETKRAN in naurng.h, which schreier.c
   uses), ran_init and ran_init_2. ran_init_time, which reads the clock, is
   left out: none of the units of these rows calls it.

   The generator is SplitMix64 (Steele, Lea and Flood, "Fast splittable
   pseudorandom number generators", OOPSLA 2014), from a fixed initial
   state, so every run draws the same sequence. Only schreier.c's random
   Schreier-Sims draws numbers, and only when densenauty runs it
   (options.schreier); both rows' drivers keep nauty's default, schreier
   off, so they never call ran_nextran, and their outputs cannot depend on
   which generator is linked. tests/tracker_test.py checks that they are
   the same with this file and with naurng.c. */

static unsigned long long state = 0x9E3779B97F4A7C15ULL;

void ran_init(unsigned long long seed)
{
    state = seed;
}

void ran_init_2(unsigned long long seed1, unsigned long long seed2)
{
    state = seed1 ^ (seed2 * 0xD1B54A32D192ED03ULL);
}

unsigned long long ran_nextran(void)
{
    unsigned long long z;

    state += 0x9E3779B97F4A7C15ULL;
    z = state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
