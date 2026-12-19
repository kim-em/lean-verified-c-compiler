/* Outside the slice until lean-c-frontend#327 (original work, Apache-2.0): a
   function pointer compared with the null pointer constant '(void *)0'
   (C17 6.3.2.3p3, 6.5.9p2). The frontend converts the constant to the
   function pointer's type by a pointer-to-pointer conversion, not as a
   null pointer constant; a pin bump takes the frontend's fix.
   expect: slice.conv */
typedef int (*F)(int);
F p;
int main(void) { return p == (void *)0 ? 0 : 1; }
