/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/errno.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. The error numbers.
 */
#ifndef LVCC_SHIM_LINUX_ERRNO_H
#define LVCC_SHIM_LINUX_ERRNO_H

/* The error numbers, from the system's own <asm/errno.h> (the C
 * library's <errno.h> includes <linux/errno.h>, which this header
 * stands in for, to get them). */
#include <asm/errno.h>

#endif
