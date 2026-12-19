/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): the
   null pointer constant '(void *)0' cast to a function pointer type
   (C17 6.3.2.3p3, 6.5.4). The frontend converts it by a
   pointer-to-pointer conversion, not as a null pointer constant; F3b
   takes the frontend's fix.
   expect: slice.conv */
typedef int (*F)(int);
int main(void) { F q = (F)(void *)0; return q != 0; }
