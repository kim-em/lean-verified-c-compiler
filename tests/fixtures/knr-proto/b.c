/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Old-style definitions fixture, unit B: external definitions without a
   prototype (C17 6.9.1p6, p7), a K&R one and one with an empty list,
   which unit A calls through prototypes. Compiled by lean-cc through
   the verified pipeline (tests/run.sh). */
unsigned long scale(v, k)
  unsigned long v;
  int *k;
{
  return v * (unsigned long)*k;
}

long diff(a, b)
  long a;
  long b;
{
  return a - b;
}

double half(x)
  double x;
{
  return x / 2.0;
}

int zero() { return 0; }
