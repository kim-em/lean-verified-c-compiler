/* Outside the slice (original work, Apache-2.0): a call through a
   pointer to a function type without a prototype with 23 pointer
   arguments, one more than a call passes (6 in registers, up to 16 on the
   stack; also bounds.params). The tracker counts it unclassified, as the
   bounds.* limits, not fn-ptr's (tests/tracker_test.py).
   expect: slice.call */
static void f(void) { }
int main(void) { void (*p)() = (void (*)())f; if (p == 0) p((void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0, (void *)0); return 0; }
