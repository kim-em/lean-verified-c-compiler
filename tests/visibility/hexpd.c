/* An explicit default attribute on an object (issue #245): `dvar`
   keeps the default under -fvisibility=hidden, beside `pvar` and
   `main`, which the flag hides. */
__attribute__((visibility("default"))) int dvar = 4;
int pvar = 5;
int main(void) { return dvar + pvar; }
