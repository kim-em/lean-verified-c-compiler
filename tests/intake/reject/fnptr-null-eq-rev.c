/* Outside the slice until lean-c-frontend#327 (original work, Apache-2.0): the
   null pointer constant '(void *)0' compared with a function pointer,
   the constant first (C17 6.3.2.3p3, 6.5.9p2). The frontend converts the
   function pointer to 'void *' (no C17 conversion of a non-null value), not the constant as
   a null pointer constant; a pin bump takes the frontend's fix.
   expect: slice.conv */
typedef int (*F)(int);
F p;
int main(void) { return (void *)0 == p ? 0 : 1; }
