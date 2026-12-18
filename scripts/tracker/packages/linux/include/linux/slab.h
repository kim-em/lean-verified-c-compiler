/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/slab.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. Kernel allocation, as the C library's.
 */
#ifndef LVCC_SHIM_LINUX_SLAB_H
#define LVCC_SHIM_LINUX_SLAB_H

#include <stdlib.h>

/* Allocation flags: none apply outside the kernel. */
#define GFP_KERNEL 0
/* SIZE bytes, or a null pointer; FLAGS has no effect here. */
#define kmalloc(size, flags) malloc(size)
#define kfree(p) free(p)

#endif
