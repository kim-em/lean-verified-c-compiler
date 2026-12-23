/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/quake/view-unit.c: WinQuake's view.c, as the
 * tracker's Quake row compiles it. view.c declares
 * `extern int in_forward, in_forward2, in_back;`, while cl_input.c
 * defines in_forward and in_back as kbutton_t, a structure: two
 * declarations of one object with incompatible types, which C17 6.2.7p2
 * leaves undefined, and which lean-cc's linked-image check refuses.
 * view.c never uses the three names (in_forward2 is defined nowhere), so
 * here they are renamed, by macros, to names nothing else declares,
 * which leaves view.c's declarations unreferenced and its code
 * unchanged. Written from view.c's declaration alone; no code was copied
 * from Quake.
 */
#define in_forward tracker_view_in_forward
#define in_forward2 tracker_view_in_forward2
#define in_back tracker_view_in_back
#include "view.c"
