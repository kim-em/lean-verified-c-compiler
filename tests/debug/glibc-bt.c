/* A backtrace by glibc's backtrace() (tests/debug/run.sh): bt's caller
   chain from tests/unwind/chain.c's h to main, as return addresses, one
   per line in hex, which run.sh names from the image's symbol table.
   Compiled by gcc; chain.c by lean-cc -g. */
#include <execinfo.h>
#include <stdio.h>
int top(int);
int bt(void) {
  void *a[16];
  int n = backtrace(a, 16);
  for (int i = 1; i < n; i++) printf("%lx\n", (unsigned long)a[i]);
  return n;
}
int main(void) { return top(1) == 0 ? 0 : 1; }
