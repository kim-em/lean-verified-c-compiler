/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Flexible-array fixture, unit B: `struct S` ending in `char data[1]`
   where A's ends in `char data[]`. Compiled by lean-cc through the
   verified pipeline (tests/run.sh). */
struct S { long n; char tag; char data[1]; };

static struct S s;

struct S *get(void) {
  s.tag = 7;
  return &s;
}

int tag_of(struct S *p) { return p->tag; }
