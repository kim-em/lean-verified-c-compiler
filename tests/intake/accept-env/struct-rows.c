/* The foreign component of accept/struct-rows.c (original work,
   Apache-2.0): a two-dimensional array of structures, whose rows the
   unit reaches through the pointer to its first row (C17 6.3.2.1p3). */
struct P { int x; long y; char c; };
struct P env_rows_store[2][3];
struct P (*env_rows(void))[3] { return env_rows_store; }
