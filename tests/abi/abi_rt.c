/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/abi_rt.c: the driver of the generated ABI tests
   (tests/abi/gen_abi.py). Always compiled by gcc. main runs the caller
   unit's abi_run through the register-preservation probe
   (abi_run_probed, probe.c), then the probes of every callee and
   callback (abi_probes, probe.c), and reports every failed check site and
   every misaligned call seen by abi_align (tests/abi/abi_asm.S). Exit
   status 0 iff nothing failed.

   abi_val(i) supplies the caller unit's live values. They are computed
   from a salt read at run time, so no compiler can know them, and the
   caller's checks that they survive a call cannot be folded away.

   With ABI_SKIP_PROBES set in the environment, abi_probes is skipped
   (abi_run is still probed); the self-tests use this to show that the
   caller-side checks catch a violation on their own. */
#include <stdio.h>
#include <stdlib.h>

int abi_failures;
int abi_align_bad;
int abi_align_site = -1;
int abi_probe_bad;

static unsigned abi_salt;

void abi_fail(int site) {
  abi_failures++;
  if (abi_failures <= 50) printf("FAIL site %d\n", site);
}

int abi_val(int i) {
  unsigned x = (unsigned)i * 2654435761u + abi_salt;
  x ^= x >> 15;
  x *= 2246822519u;
  x ^= x >> 13;
  return (int)x;
}

void abi_run_probed(void);
void abi_probes(void);

int main(void) {
  /* Unbuffered, so the failures printed before a crash survive it. */
  setvbuf(stdout, NULL, _IONBF, 0);
  const char *salt = getenv("ABI_SALT");
  abi_salt = salt ? (unsigned)strtoul(salt, NULL, 0) : 0x9e3779b9u;
  abi_run_probed();
  if (!getenv("ABI_SKIP_PROBES")) abi_probes();
  if (abi_align_bad) {
    printf("FAIL misaligned stack in %d calls; last at site %d\n", abi_align_bad, abi_align_site);
  }
  printf("abi: %d failures\n", abi_failures + abi_align_bad);
  return abi_failures || abi_align_bad ? 1 : 0;
}
