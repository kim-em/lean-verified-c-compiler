/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/quake/chase-unit.c: WinQuake's chase.c, as the
 * tracker's Quake row compiles it. chase.c calls SV_RecursiveHullCheck
 * (defined in world.c) with no declaration in scope, which C17 does not
 * allow (6.5.2.2: no implicit declarations; Clang 16 and later reject it
 * in GNU C17 mode), and passes integer constants for its float
 * parameters. Here the call is renamed, by a macro, to
 * tracker_hull_check, declared before chase.c with a prototype of
 * compatible parameter types, and defined in glue.c, which calls
 * SV_RecursiveHullCheck through its real prototype; so the arguments are
 * converted as the definition expects. Written from world.c's prototype
 * alone; no code was copied from Quake.
 */
int tracker_hull_check(void *hull, int num, float p1f, float p2f, float *p1, float *p2, void *trace);
#define SV_RecursiveHullCheck(hull, num, p1f, p2f, p1, p2, trace) \
    tracker_hull_check((hull), (num), (p1f), (p2f), (p1), (p2), (trace))
#include "chase.c"
