/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/include/linux/types.h: the tracker's stand-in for
 * the kernel header of that name, for compiling the Linux lib/ files of
 * the [linux-lib] record outside the kernel (docs/TRACKER.md). It is
 * written from the interface those files use (the names, types and
 * meanings they rely on), not from the kernel's header: no code was
 * copied from the kernel. The fixed-width types, the list node and sort's callback types.
 */
#ifndef LVCC_SHIM_LINUX_TYPES_H
#define LVCC_SHIM_LINUX_TYPES_H

/* The kernel makes its attributes available everywhere; so do these. */
#include <linux/compiler.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int8_t s8;
typedef int16_t s16;
typedef int32_t s32;
typedef int64_t s64;
/* Byte-order-annotated integers: plain integers here. */
typedef u32 __le32;
typedef u32 __be32;

/* This target's byte order (x86-64): little-endian. The conversions
 * between it and a given byte order: the identity for little-endian, a
 * reversal of the four bytes for big-endian. */
#define __LITTLE_ENDIAN 1234
#define lvcc_shim_swab32(x) ((u32)((((u32)(x) & 0xffU) << 24) | (((u32)(x) & 0xff00U) << 8) | \
                                  (((u32)(x) >> 8) & 0xff00U) | ((u32)(x) >> 24)))
#define __cpu_to_le32(x) ((u32)(x))
#define __le32_to_cpu(x) ((u32)(x))
#define __cpu_to_be32(x) lvcc_shim_swab32(x)
#define __be32_to_cpu(x) lvcc_shim_swab32(x)
#define cpu_to_le32(x) __cpu_to_le32(x)
#define le32_to_cpu(x) __le32_to_cpu(x)
#define cpu_to_be32(x) __cpu_to_be32(x)
#define be32_to_cpu(x) __be32_to_cpu(x)

/* A node of a doubly linked, circular list (list_sort's argument). */
struct list_head {
	struct list_head *next;
	struct list_head *prev;
};

/* sort() and sort_r()'s callbacks: a comparison (negative, zero or
 * positive) and a swap of two elements of the given size. */
typedef int (*cmp_func_t)(const void *a, const void *b);
typedef void (*swap_func_t)(void *a, void *b, int size);
typedef int (*cmp_r_func_t)(const void *a, const void *b, const void *priv);
typedef void (*swap_r_func_t)(void *a, void *b, int size, const void *priv);

#endif
