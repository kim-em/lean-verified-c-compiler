/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/glibc-libm/include/libm-alias-double.h: the
 * tracker's stand-in for glibc's internal header of that name (see
 * math_private.h here: written from the interface only, nothing copied
 * from glibc). libm_alias_double (__f, f) gives the function __f its
 * public names; here it gives none, and the driver calls __f itself.
 */
#ifndef LVCC_STUB_LIBM_ALIAS_DOUBLE_H
#define LVCC_STUB_LIBM_ALIAS_DOUBLE_H

#define libm_alias_double(from, to)

#endif
