/* Outside the slice (original work, Apache-2.0): an object given a GNU
   builtin's reserved name (C17 7.1.3p1). GCC warns that the builtin is
   declared as a non-function (fn-ptr F3a's twenty-fourth review: every
   file-scope path for such a name is refused).
   expect: slice.builtin */
int __builtin_abs = 7;
int main(void) { return __builtin_abs != 7; }
