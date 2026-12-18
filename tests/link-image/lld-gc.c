/* lld fixture (issue #244; original work, Apache-2.0), compiled by gcc
   with -ffunction-sections: a function nothing calls, in its own
   section, which --gc-sections collects, and a retained object
   (SHF_GNU_RETAIN), which it keeps, so the object is in the link. */
int lld_gc_unused(int x) { return x + 1; }
__attribute__((used, retain)) const int lld_gc_kept = 7;
