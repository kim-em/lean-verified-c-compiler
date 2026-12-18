/* lld fixture (issue #244; original work, Apache-2.0), compiled by gcc
   with -ffunction-sections: a function nothing calls, in its own
   section, which --gc-sections collects. */
int lld_gc_unused(int x) { return x + 1; }
