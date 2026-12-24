/* In the slice (original work, Apache-2.0): the array case of #1404
   (docs/C-SEMANTICS.md c17-1356-1). A first, direct call of the external
   `ping` through its declaration `void ping(int (*)[2]);` passes an
   `int (*)[2]`; a later one, through a pointer converted to
   `void (*)(int (*)[3])`, passes an `int (*)[3]`. The foreign `ping`
   (accept-env/ext-bind-array-size.c) takes an `int (*)[]`, compatible
   with both (C17 6.7.6.2p6), so both calls are defined; the semantics
   checks each call, and every earlier one, against one definition
   (`C.ExtDefAgrees`), which `void ping(int (*)[])` is. */
int putchar(int);
void ping(int (*)[2]);
void (*getping(void))(int (*)[2]);
int main(void) {
  int a[2] = {0, 0}, b[3] = {0, 0, 0};
  ping(&a);
  ((void (*)(int (*)[3]))getping())(&b);
  putchar('0' + a[0] + b[0]);
  putchar('\n');
  return 0;
}
