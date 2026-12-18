/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/export.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. Module symbol exports: nothing outside the kernel.
 */
#ifndef LVCC_SHIM_LINUX_EXPORT_H
#define LVCC_SHIM_LINUX_EXPORT_H

/* Each use ends in `;`: a harmless declaration takes it, so that no
 * empty declaration (outside ISO C) is left at file scope. */
#define EXPORT_SYMBOL(sym) extern int lvcc_shim_export_
#define EXPORT_SYMBOL_GPL(sym) extern int lvcc_shim_export_

#endif
