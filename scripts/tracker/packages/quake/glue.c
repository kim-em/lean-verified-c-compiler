/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/quake/glue.c: the definitions the tracker's
 * Quake row (WinQuake with its null drivers, the [quake] record) needs
 * to link that no compiled WinQuake unit provides. quakedef.h declares
 * `extern qboolean isDedicated;`, and only the platform drivers left out
 * of the null build define it. And chase-unit.c's tracker_hull_check,
 * which calls SV_RecursiveHullCheck through world.c's prototype. Written
 * from those declarations alone; no code was copied from Quake.
 */
#include "quakedef.h"

/* Not a dedicated server. */
qboolean isDedicated;

qboolean SV_RecursiveHullCheck (hull_t *hull, int num, float p1f, float p2f, vec3_t p1, vec3_t p2, trace_t *trace);

/* chase.c's call, with its arguments converted as the definition expects. */
int tracker_hull_check(void *hull, int num, float p1f, float p2f, float *p1, float *p2, void *trace)
{
    return SV_RecursiveHullCheck(hull, num, p1f, p2f, p1, p2, trace);
}
