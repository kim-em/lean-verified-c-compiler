/* A unit compiled with -fvisibility=hidden, linked with mixb.c compiled
   without it (issue #245): `a_obj` is hidden, mixb.c's `b_obj` default. */
int a_obj = 1;
