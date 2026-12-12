/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) the lean-verified-c-compiler contributors
 *
 * bench/embench/support.h: this repository's own harness interface for the
 * selected Embench-IoT workloads (see tests/MANIFEST, record embench-iot).
 * It declares the entry points each workload defines and the small
 * array-backed heap and random-number functions the workloads call. It is
 * written against the call interface only; Embench's own (GPL) support
 * files are not used.
 */
#ifndef LVCC_EMBENCH_SUPPORT_H
#define LVCC_EMBENCH_SUPPORT_H

#include <stddef.h>

#ifndef GLOBAL_SCALE_FACTOR
#error "compile with -DGLOBAL_SCALE_FACTOR=<n> (bench/run.py does this)"
#endif

/* Defined by each workload. */
void initialise_benchmark(void);
void warm_caches(int heat);
int benchmark(void) __attribute__((noinline));
int verify_benchmark(int result);

/* Defined by bench/embench/harness.c. */
void init_heap_beebs(void *heap, size_t heap_size);
void *malloc_beebs(size_t size);
void *calloc_beebs(size_t nmemb, size_t size);
void free_beebs(void *ptr);
int rand_beebs(void);
void srand_beebs(unsigned int seed);

#endif
