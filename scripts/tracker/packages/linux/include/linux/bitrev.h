/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/bitrev.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. Nothing: the files use no bit reversal (only an unused macro of linux/crc32.h names one).
 */
#ifndef LVCC_SHIM_LINUX_BITREV_H
#define LVCC_SHIM_LINUX_BITREV_H

#endif
