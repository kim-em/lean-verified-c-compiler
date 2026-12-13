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

   The call sequence of abi_run. While abi_run runs (abi_recording),
   abi_ev and abi_evp record every event the two units report: each callee
   and callback entered, with the arguments it received, and the caller's
   view after each call (results, writes through pointers, live values).
   After abi_run returns, abi_check_events compares the recording with the
   generator's plan (probe.c's abi_exp_* tables): every expected event, in
   order, with its expected value, and nothing else. So a caller that makes
   none of its calls, skips one, or never looks at their results fails,
   whatever the standalone probes then find. Only this file decides. The
   hand-written abi_clobber reports its own entry (abi_clobber_entered),
   so a caller that does not call it fails too.

   With ABI_SKIP_PROBES set in the environment, abi_probes is skipped
   (abi_run is still probed); only `abi.py one --skip-probes` sets it (the
   self-tests use this to show that the caller-side checks catch a
   violation on their own), and `abi.py run` removes it. */
#include <stdio.h>
#include <stdlib.h>

int abi_failures;
int abi_align_bad;
int abi_align_site = -1;
int abi_probe_bad;
int abi_clobber_misaligned; /* set by abi_clobber (abi_asm.S) */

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

#define ABI_MAX_EVENTS 4096
int abi_recording;
static int abi_nev;
static int abi_ev_tag[ABI_MAX_EVENTS];
static long abi_ev_val[ABI_MAX_EVENTS];

static void abi_record(int tag, long v) {
  if (!abi_recording) return;
  if (abi_nev < ABI_MAX_EVENTS) { abi_ev_tag[abi_nev] = tag; abi_ev_val[abi_nev] = v; }
  abi_nev++;
}

void abi_ev(int tag, int v) { abi_record(tag, v); }
void abi_evp(int tag, int *p) { abi_record(tag, (long)p); }

/* Called by abi_clobber (abi_asm.S) on entry: the helper reports its own
   execution, with its argument, as event abi_clobber_ev of the plan. */
extern const int abi_clobber_ev;
void abi_clobber_entered(int v) { abi_record(abi_clobber_ev, v); }

extern const int abi_exp_n;
extern const int abi_exp_kind[];
extern const int abi_exp_int[];
extern int *const abi_exp_ptr[];
extern const int abi_exp_site[];
extern const int abi_exp_extra_site;

static void abi_check_events(void) {
  int i;
  for (i = 0; i < abi_exp_n; i++) {
    long want = abi_exp_kind[i] == 0 ? (long)abi_exp_int[i]
              : abi_exp_kind[i] == 1 ? (long)abi_val(abi_exp_int[i]) : (long)abi_exp_ptr[i];
    if (i >= abi_nev || abi_ev_tag[i] != i || abi_ev_val[i] != want) {
      abi_fail(abi_exp_site[i]);
      /* After a missing or reordered event, later ones are not reported
         one by one. */
      if (i >= abi_nev || abi_ev_tag[i] != i) return;
    }
  }
  if (abi_nev > abi_exp_n) abi_fail(abi_exp_extra_site);
}

void abi_run_probed(void);
void abi_probes(void);

int main(void) {
  /* Unbuffered, so the failures printed before a crash survive it. */
  setvbuf(stdout, NULL, _IONBF, 0);
  const char *salt = getenv("ABI_SALT");
  abi_salt = salt ? (unsigned)strtoul(salt, NULL, 0) : 0x9e3779b9u;
  abi_run_probed();
  abi_check_events();
  if (!getenv("ABI_SKIP_PROBES")) abi_probes();
  if (abi_align_bad) {
    printf("FAIL misaligned stack in %d calls; last at site %d\n", abi_align_bad, abi_align_site);
  }
  if (abi_clobber_misaligned) {
    printf("FAIL abi_clobber: stack misaligned on entry in %d calls\n", abi_clobber_misaligned);
  }
  printf("abi: %d failures\n", abi_failures + abi_align_bad + abi_clobber_misaligned);
  return abi_failures || abi_align_bad || abi_clobber_misaligned ? 1 : 0;
}
