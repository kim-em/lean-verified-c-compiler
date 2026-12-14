/* The toy library of the build-system projects (original work,
   Apache-2.0; tests/build-systems/run.sh). In the first slice: ints,
   pointers, functions, while loops and globals. */
#ifndef MINI_H
#define MINI_H
int mini_gcd(int a, int b);
int mini_pow(int base, int exp);
int mini_fib(int n);
int mini_sum(int *a, int n);
extern int mini_calls;
#endif
