/* --gc-sections fixture (issue #244; original work, Apache-2.0): two
   compiles of this file, with and without -DLIVE, define other functions
   under one tag, so the image check cannot tell their anchors apart. */
#ifdef LIVE
int live(void) { return 6; }
#else
int dead_counter = 3;
int dead(void) { return dead_counter; }
#endif
