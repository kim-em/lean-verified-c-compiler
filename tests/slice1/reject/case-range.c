/* Outside the first slice (original work, Apache-2.0). A GNU case range:
   the pinned lean-c-frontend tests it for emptiness on its endpoints as
   written, before converting them to the controlling type, and drops it
   from the elaborated program. Here 4294967296UL ... 1 is 0 ... 1 after
   the conversion to unsigned int, so gcc takes the case and returns 1,
   where the elaborated program would return 2 (PR #69, Codex round 1;
   kim-em/lean-c-frontend#92). Every range is refused until the frontend
   converts first.
   expect: slice1.case-range */
int pick(unsigned int u) {
  switch (u) {
  case 4294967296UL ... 1: return 1;
  default: return 2;
  }
}
int main(void) { return pick(0); }
