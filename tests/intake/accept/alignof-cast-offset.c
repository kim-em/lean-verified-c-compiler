/* Original work, Apache-2.0; issue #899, lean-c-frontend#462. GNU
   __alignof__ of an indirection through a pointer cast of a cast pointer
   offset: GCC 11 and 14 give the alignment of the inner cast's target
   (8), which the frontend gave as the outer cast's (1, or 2 through a
   short *) until lean-c-frontend#481, pinned here; the driver refused
   such operands until then (driver.alignof-expr). The forms of issue
   #899: + 8, - 8, &((char *)p)[8], a subscript, an outer short * cast,
   and one through a macro. The program exits 0 when each query has
   GCC's value. */
long x[4];
long *p = x + 1;
#define P ((char *)(long *)((char *)p + 8))
int main(void) {
  return (__alignof__(*(char *)(long *)((char *)p + 8)) != 8)
    | (__alignof__(*(char *)(long *)((char *)p - 8)) != 8) << 1
    | (__alignof__(*(char *)(long *)&((char *)p)[8]) != 8) << 2
    | (__alignof__(((char *)(long *)((char *)p + 8))[0]) != 8) << 3
    | (__alignof__(*(short *)(long *)((char *)p + 8)) != 8) << 4
    | (__alignof__(*P) != 8) << 5;
}
