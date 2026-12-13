/* A compiled unit with a 4-aligned .data section (the object g): its
   assembly asks the alignment (.p2align), so linked after a foreign byte
   of .data (odd.s) it is still placed at a multiple of 4, and the check,
   which compares the compiled section's alignment with its placement,
   passes (tests/link-image.sh; PR 21's first review). */
int g = 7;
int main(void) { return g; }
