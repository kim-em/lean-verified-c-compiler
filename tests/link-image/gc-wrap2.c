/* --gc-sections fixture (issue #244; original work, Apache-2.0),
   compiled by gcc: a wrapper for --wrap=main that never calls the
   checked main, so the link collects it. */
int used(int x);
int __wrap_main(void) { return used(2); }
