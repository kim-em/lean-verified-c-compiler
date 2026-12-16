/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Union-order fixture, unit B: `union U` with A's members reversed.
   Compiled by lean-cc through the verified pipeline (tests/run.sh). */
union U {
  struct { int z; };
  struct { long y; };
  struct { short lo; short hi; } s;
  int i;
};

int read_i(union U *p) { return p->i; }
int read_hi(union U *p) { return p->s.hi; }
long read_y(union U *p) { return p->y; }
int read_z(union U *p) { return p->z; }
