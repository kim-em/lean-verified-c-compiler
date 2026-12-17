/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* A declaration of `g` as `AI`, an aligned typedef of `int` (aligned to
   8), used: against the definition `int g;`, aligned to 4 only
   (DriverTests `link_compat_c17`). */
typedef int AI __attribute__((aligned(8)));
extern AI g;
int main(void) { return g; }
