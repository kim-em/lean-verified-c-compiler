/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/compiler.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. Branch hints and function attributes, as plain C.
 */
#ifndef LVCC_SHIM_LINUX_COMPILER_H
#define LVCC_SHIM_LINUX_COMPILER_H

/* The C library's own definitions of two of the names below first (its
 * <sys/cdefs.h>, through <stdint.h>), so that these replace them rather
 * than being replaced by them when a C library header comes later. */
#include <stdint.h>

/* Hints with no effect on the meaning: the condition itself. */
#define likely(x) (x)
#define unlikely(x) (x)
/* Attributes that do not change the meaning of a correct program (the C
 * library's headers may have defined the first two already). */
#undef __always_inline
#define __always_inline inline
#undef __attribute_const__
#define __attribute_const__
#define __pure
#define __force
/* A weak definition: an ordinary one here (the program has no other). */
#define __weak
/* Another name for a function defined in the unit: here the declaration
 * alone (the driver calls the functions by their own names). */
#define __alias(sym)
/* The end of a switch case that falls through to the next: a statement
 * that does nothing. */
#define fallthrough do {} while (0)
/* Cache-line alignment of a table: layout only. */
#define ____cacheline_aligned

#endif
