/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Flexible-array fixture, unit A. The two units declare `struct S`, this
   one ending in a flexible array member `char data[]`, unit B's in
   `char data[1]`: compatible types (C17 6.2.7p1, 6.7.6.2p6), of one
   layout (size 16, alignment 8), so the program links
   (docs/C-SEMANTICS.md, *Type compatibility*). This unit only passes the
   pointer B returns back to B and compares it; the intake refuses member
   accesses of a structure with a flexible array member. Compiled by
   lean-cc through the verified pipeline (tests/run.sh). */
struct S { long n; char tag; char data[]; };

struct S *get(void);
int tag_of(struct S *p);

int main(void) {
  struct S *p = get();
  if (p != get()) {
    return 1;
  }
  return tag_of(p);
}
