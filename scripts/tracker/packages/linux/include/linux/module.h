/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/module.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. Module metadata and exports: nothing outside the kernel.
 */
#ifndef LVCC_SHIM_LINUX_MODULE_H
#define LVCC_SHIM_LINUX_MODULE_H

#include <linux/export.h>

/* As EXPORT_SYMBOL: a harmless declaration takes each use's `;`. */
#define MODULE_AUTHOR(s) extern int lvcc_shim_module_info_
#define MODULE_DESCRIPTION(s) extern int lvcc_shim_module_info_
#define MODULE_LICENSE(s) extern int lvcc_shim_module_info_

#endif
