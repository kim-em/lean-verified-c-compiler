/* In the slice since the noreturn slice (original work, Apache-2.0),
   linked with the C library only (tests/run.sh, accept-libc): functions
   that shall not return (C17 6.7.4p8). The C library's exit and abort,
   declared __attribute__((__noreturn__)) by glibc's <stdlib.h> (exit is
   _Noreturn in C17 7.22.4.4p1, abort in 7.22.4.1p1); finish, declared
   _Noreturn and then defined without the specifier (the frontend merges
   the declarations' noreturn), ending the program by exit (status 0,
   which flushes stdout, 7.22.4.4p4); and a static helper with GNU's
   noreturn attribute, which calls abort on a path not taken. The calls
   line names the wrapped puts call sites the harness checks (it counts
   them in its run; the run also calls exit, which, like abort, the
   harness does not wrap); a run that went past
   finish would exit with status 1, not 0.
   calls (one name per call site): puts puts */
#include <stdio.h>
#include <stdlib.h>

_Noreturn void finish(int code);

static __attribute__((noreturn)) void fail(void) {
  abort();
}

void finish(int code) {
  puts("finishing");
  exit(code);
}

static int sum(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += i;
  return s;
}

int main(void) {
  int s = sum(5);
  if (s != 10) fail();
  puts("before finish");
  finish(s - 10);
  return 1;
}
