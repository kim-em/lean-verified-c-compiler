/* Outside the slice (original work, Apache-2.0): a variadic main.
   Variadic definitions are in the slice (varargs-defs PR 1a), but
   main's form here is one C17 5.1.2.2.1p1 leaves to the implementation,
   which the closed semantics does not boot (C.MainDef), so the intake
   refuses it (Slice.checkFunction).
   expect: slice.function */
int main(int argc, ...) {
  return argc - 1;
}
