/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/abi_rt.c: the driver of the generated ABI tests
   (tests/abi/gen_abi.py). Always compiled by gcc. main runs the caller
   unit's abi_run, then the probes (probe.c), and reports every failed
   check site and every misaligned call seen by abi_align
   (tests/abi/abi_asm.S). Exit status 0 iff nothing failed. */
#include <stdio.h>

int abi_failures;
int abi_align_bad;
int abi_align_site = -1;
int abi_probe_bad;

void abi_fail(int site) {
  abi_failures++;
  if (abi_failures <= 50) printf("FAIL site %d\n", site);
}

int abi_run(void);
void abi_probes(void);

int main(void) {
  /* Unbuffered, so the failures printed before a crash survive it. */
  setvbuf(stdout, NULL, _IONBF, 0);
  abi_run();
  abi_probes();
  if (abi_align_bad) {
    printf("FAIL misaligned stack in %d calls; last at site %d\n", abi_align_bad, abi_align_site);
  }
  printf("abi: %d failures\n", abi_failures + abi_align_bad);
  return abi_failures || abi_align_bad ? 1 : 0;
}
