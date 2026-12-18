/* --gc-sections fixture (issue #244; original work, Apache-2.0),
   compiled by gcc: the wrapper a link with --wrap=main makes the startup
   call instead of the checked main. */
int __real_main(void);
int __wrap_main(void) { return __real_main() + 1; }
