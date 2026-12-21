/* Outside the slice (original work, Apache-2.0): an external definition with an empty identifier list, 'int f() { ... }', which gives no prototype (C17 6.9.1p7; the frontend's body has knr = false): only static definitions without a prototype are in, whatever the form.
   expect: slice.function */
int f() { return 0; }
int main(void) { return 0; }
