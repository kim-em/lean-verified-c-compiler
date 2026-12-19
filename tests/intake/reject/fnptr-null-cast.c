/* Outside the slice until lean-c-frontend#327 (original work, Apache-2.0): the
   null pointer constant '(void *)0' cast to a function pointer type
   (C17 6.3.2.3p3, 6.5.4). The frontend converts it by a
   pointer-to-pointer conversion, not as a null pointer constant; a pin
   bump takes the frontend's fix.
   expect: slice.conv */
typedef int (*F)(int);
int main(void) { F q = (F)(void *)0; return q != 0; }
