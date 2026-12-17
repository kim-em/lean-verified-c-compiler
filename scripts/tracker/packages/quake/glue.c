/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/quake/glue.c: the one definition the tracker's
 * Quake row (WinQuake with its null drivers, the [quake] record) needs
 * to link that no compiled WinQuake unit provides. quakedef.h declares
 * `extern qboolean isDedicated;`, and only the platform drivers left out
 * of the null build define it. Written from that declaration alone; no
 * code was copied from Quake.
 */
#include "quakedef.h"

/* Not a dedicated server. */
qboolean isDedicated;
