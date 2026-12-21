/* Outside the slice (original work, Apache-2.0): an object declared in
   an unevaluated operand, named as a GNU builtin. The frontend moves it
   out of the elaborated program (TypedSource.SourceOnly), so only the
   driver's check of the syntax tree sees it (fn-ptr F3a's twenty-fourth
   review).
   Refused by the driver's check of the syntax tree alone
   (Driver.BuiltinNames).
   expect: slice.builtin */
int main(void) {
  return _Generic(0, default: 0,
                  double: ({ extern int __builtin_xyz; 1; }));
}
