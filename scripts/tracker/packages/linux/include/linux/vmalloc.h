/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/vmalloc.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. Virtually contiguous allocation, as the C library's.
 */
#ifndef LVCC_SHIM_LINUX_VMALLOC_H
#define LVCC_SHIM_LINUX_VMALLOC_H

#include <stdlib.h>

#define vmalloc(size) malloc(size)
#define vfree(p) free(p)

#endif
