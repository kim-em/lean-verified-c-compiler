/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* A declaration of `g` as `int` (aligned to 4), used: against the
   definition `AI g;` of an aligned typedef `AI` of `int` (DriverTests
   `link_compat_c17`). */
extern int g;
int main(void) { return g; }
