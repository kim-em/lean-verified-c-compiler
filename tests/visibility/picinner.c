/* A unit that calls a function it defines (round 10 of PR #469): under
   -fpic or -fPIC with -fvisibility=hidden, gcc calls inner through
   R_X86_64_PLT32 (GNU ld then localises it in a PIE), lean-cc through
   inner's local alias: GNU ld keeps it GLOBAL HIDDEN in a PIE linked
   without --export-dynamic (which makes it local). */
int inner(int x) { return x + 23; }
int main(void) { return inner(0); }
