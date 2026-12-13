/* One past the end of a 1-byte object compared with the start of another
   (in both orders; neither address otherwise observed). Spike: defined
   and always 0: blocks are 8-aligned and 1 is not 0 mod 8
   (not_mayAlias_one_byte, ptrEq_one_byte). C11 6.5.9p6 allows 1 if the
   objects are adjacent. */
// spike-verdict: none
// spike-cite: Examples.not_mayAlias_one_byte, Examples.ptrEq_one_byte (value 0)
int main(void) {
  char x = 0, y = 0;
  return (&x + 1 == &y) || (&y + 1 == &x);
}
