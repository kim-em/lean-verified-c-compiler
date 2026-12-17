/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/kernel.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. The types, hints and the configuration tests the files make.
 */
#ifndef LVCC_SHIM_LINUX_KERNEL_H
#define LVCC_SHIM_LINUX_KERNEL_H

#include <linux/compiler.h>
#include <linux/types.h>

/* No PAGE_SIZE or PTR_ALIGN: inflate.c uses them only under
 * CONFIG_ZLIB_DFLTCC, which this configuration leaves unset. */

/* IS_ENABLED(CONFIG_X): 1 when the configuration has X, else 0, for the
 * options the files test. This configuration: a 64-bit kernel without
 * efficient unaligned access. */
#define IS_ENABLED(option) LVCC_SHIM_ENABLED_##option
#define LVCC_SHIM_ENABLED_CONFIG_64BIT 1
#define LVCC_SHIM_ENABLED_CONFIG_HAVE_EFFICIENT_UNALIGNED_ACCESS 0

#endif
