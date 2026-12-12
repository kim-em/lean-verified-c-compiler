/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) the lean-verified-c-compiler contributors
 *
 * bench/embench/harness.c: a hosted main program and support functions for
 * the selected Embench-IoT workloads. Original work; see support.h.
 *
 * The program initialises the workload, warms it up once, runs
 * benchmark() (whose amount of work is LOCAL_SCALE_FACTOR, fixed by the
 * workload, times GLOBAL_SCALE_FACTOR, fixed by bench/run.py), checks the
 * result with the workload's own verify_benchmark(), prints one line and
 * exits with status 0 only if the result verified.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "support.h"

/* A bump allocator over the array the workload hands to init_heap_beebs.
 * free_beebs releases nothing; each workload re-initialises its heap at the
 * start of every iteration. Running out of heap is a harness failure. */
static unsigned char *heap_base;
static size_t heap_size, heap_used;

void init_heap_beebs(void *heap, size_t size)
{
  heap_base = heap;
  heap_size = size;
  heap_used = 0;
}

void *malloc_beebs(size_t size)
{
  const size_t align = sizeof(void *);
  size_t start = (heap_used + align - 1) / align * align;
  if (heap_base == NULL || start > heap_size || size > heap_size - start) {
    fprintf(stderr, "embench harness: heap exhausted\n");
    exit(2);
  }
  heap_used = start + size;
  return heap_base + start;
}

void *calloc_beebs(size_t nmemb, size_t size)
{
  if (size != 0 && nmemb > SIZE_MAX / size) {
    fprintf(stderr, "embench harness: calloc overflow\n");
    exit(2);
  }
  void *p = malloc_beebs(nmemb * size);
  memset(p, 0, nmemb * size);
  return p;
}

void free_beebs(void *ptr)
{
  (void)ptr;
}

/* A 32-bit linear congruential generator (Numerical Recipes constants),
 * returning 15 bits like a small rand(). */
static uint32_t rand_state = 1;

void srand_beebs(unsigned int seed)
{
  rand_state = seed;
}

int rand_beebs(void)
{
  rand_state = rand_state * 1664525u + 1013904223u;
  return (int)((rand_state >> 16) & 0x7fff);
}

#ifndef WARMUP_HEAT
#define WARMUP_HEAT 1
#endif

int main(void)
{
  initialise_benchmark();
  warm_caches(WARMUP_HEAT);
  int result = benchmark();
  int ok = verify_benchmark(result);
  printf("embench: %s (scale %d)\n", ok ? "verified" : "FAILED VERIFICATION",
         (int)GLOBAL_SCALE_FACTOR);
  return ok ? 0 : 1;
}
