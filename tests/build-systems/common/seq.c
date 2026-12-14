/* The toy library, its second translation unit (original work,
   Apache-2.0). */
#include "config.h"
#include "mini.h"

static int last;

int mini_fib(int n) {
  int a = 0, b = 1;
  mini_calls++;
  while (n > 0) {
    int t = a + b;
    a = b;
    b = t;
    n--;
  }
  last = a;
  return a;
}

int mini_sum(int *a, int n) {
  int s = 0;
  mini_calls++;
  while (n > 0) {
    s += *a;
    a++;
    n--;
  }
  return s + last * 0;
}
