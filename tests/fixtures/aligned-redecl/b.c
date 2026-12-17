/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Aligned-redeclaration fixture, unit B: the definition of `g`, a plain
   `int`. Compiled by lean-cc through the verified pipeline
   (tests/run.sh). */
int g = 5;

int get(void) { return g; }
