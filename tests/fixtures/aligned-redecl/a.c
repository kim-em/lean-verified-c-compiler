/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Aligned-redeclaration fixture, unit A: an unused `extern AI g;`, with
   `AI` an aligned typedef of `int`, against B's `int g`. The alignment of
   an aligned typedef is no qualifier (GCC), so the declarations declare
   one object of type `int` (C17 6.2.7p2; `Linked.WF.sameObjType`
   compares `Quals.cvr`), and B's definition is as aligned as this
   declaration (`alignDef`). Compiled by lean-cc through the verified
   pipeline (tests/run.sh). */
typedef int AI __attribute__((aligned(4)));
extern AI g;

int get(void);

int main(void) { return get(); }
