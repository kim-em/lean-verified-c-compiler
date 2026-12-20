/* In the first slice (original work, Apache-2.0). A GNU range designator
   of one element gets the ordinary initialiser's steps: one store of the
   value, here a postfix increment, evaluated once (C17 6.5.2.4p2: the
   value is n's before the increment). With n = 4 the store is 4 and n
   ends as 5, so f returns 45 and the program exits 0; a store of n alone
   (44), of ++n (55) or a lost increment would not. */
int f(int n) {
  int a[1] = {[0 ... 0] = n++};
  return a[0] * 10 + n;
}
int main(void) { return f(4) - 45; }
