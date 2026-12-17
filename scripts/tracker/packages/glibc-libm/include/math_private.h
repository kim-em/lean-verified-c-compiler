/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/glibc-libm/include/math_private.h: the
 * tracker's stand-in for glibc's internal header of that name, for
 * compiling the libm files of the [glibc-libm] record outside glibc's
 * build (docs/TRACKER.md). It is written from the interface those files
 * use (the macro names and what they mean), not from glibc's header: no
 * code was copied from glibc, and glibc's implementation was not read to
 * write it (the clean-room rule of docs/TRACKER.md).
 */
#ifndef LVCC_STUB_MATH_PRIVATE_H
#define LVCC_STUB_MATH_PRIVATE_H

#include <stdint.h>
#include <string.h>

/* I, a 64-bit integer object, gets the bits of the double D. */
#define EXTRACT_WORDS64(i, d)                                   \
	do {                                                    \
		double lvcc_stub_d_ = (d);                      \
		uint64_t lvcc_stub_u_;                          \
		memcpy(&lvcc_stub_u_, &lvcc_stub_d_, 8);        \
		memcpy(&(i), &lvcc_stub_u_, 8);                 \
	} while (0)

/* D, a double object, gets the 64 bits of the integer I. */
#define INSERT_WORDS64(d, i)                                    \
	do {                                                    \
		uint64_t lvcc_stub_u_ = (uint64_t)(i);          \
		memcpy(&(d), &lvcc_stub_u_, 8);                 \
	} while (0)

/* Whether floor, ceil, trunc, round and rint are the compiler's builtin
 * rather than the file's own code: not, so that those five files' own
 * implementations are compiled. (s_fabs.c and s_copysign.c call their
 * builtins whatever these say.) */
#define USE_FLOOR_BUILTIN 0
#define USE_CEIL_BUILTIN 0
#define USE_TRUNC_BUILTIN 0
#define USE_ROUND_BUILTIN 0
#define USE_RINT_BUILTIN 0

/* A branch hint. glibc's own headers, included above, normally define
 * __glibc_likely (as __builtin_expect), and that definition is kept; this
 * plain condition is supplied only when it is absent. */
#ifndef __glibc_likely
#define __glibc_likely(cond) (cond)
#endif

#endif
