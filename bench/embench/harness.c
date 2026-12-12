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
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "support.h"

/* A bump allocator. The workloads hand init_heap_beebs a declared array
 * (e.g. `static char heap[HEAP_SIZE]`) and then access the storage it
 * returns through other types (md5sum through uint32_t *, tarfind through
 * a struct). Doing that inside a declared char array violates C's
 * effective-type rules (C11 6.5p6-7), so the harness never hands out the
 * workload's array: it allocates its own arena with malloc, which has no
 * declared type, and uses only the requested size. Each object returned
 * then takes the effective type of what the workload stores into it.
 * free_beebs releases nothing; each workload re-initialises its heap at the
 * start of every iteration, which reuses the arena. Running out of heap is
 * a harness failure. */
static unsigned char *arena;
static size_t arena_cap, heap_size, heap_used;

void init_heap_beebs(void *heap, size_t size)
{
  (void)heap;
  if (size > arena_cap) {
    free(arena);
    arena = malloc(size);
    if (arena == NULL) {
      fprintf(stderr, "embench harness: cannot allocate a %zu-byte heap\n", size);
      exit(2);
    }
    arena_cap = size;
  }
  heap_size = size;
  heap_used = 0;
}

void *malloc_beebs(size_t size)
{
  /* malloc's result is suitably aligned for any object type; keep every
   * object at that alignment. */
  const size_t align = _Alignof(max_align_t);
  size_t start = (heap_used + align - 1) / align * align;
  if (arena == NULL || start > heap_size || size > heap_size - start) {
    fprintf(stderr, "embench harness: heap exhausted\n");
    exit(2);
  }
  heap_used = start + size;
  return arena + start;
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
