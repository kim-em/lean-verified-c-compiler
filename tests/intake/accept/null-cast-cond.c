/* Original work, Apache-2.0; lvcc #1121, lean-c-frontend#494. A cast of a
   null pointer constant is not one (C17 6.3.2.3p3): (void *)(void *)0 is
   a null pointer of type void *, so a conditional with it and an int *
   has type void * (6.5.15p6), as in GCC 14. The frontend took it as a
   null pointer constant, typing the conditional int *, until #494,
   pinned here. Each check is GCC's value; the program exits 0. */
int x;
int main(void) {
  int r = 0;
  if (_Generic(1 ? &x : (void *)(void *)0, int *: 1, void *: 0) != 0) r |= 1;
  if (_Generic(1 ? (void *)(void *)0 : &x, int *: 1, void *: 0) != 0) r |= 2;
  if (sizeof(*(1 ? &x : (void *)(void *)0)) != 1) r |= 4;
  /* A null pointer constant still is one. */
  if (_Generic(1 ? &x : (void *)0, int *: 1, void *: 0) != 1) r |= 8;
  return r;
}
