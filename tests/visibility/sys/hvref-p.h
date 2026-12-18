/* As hvref-c.h, with a plain declaration of h (round 11 of PR #469). */
extern int h(void);
static int unused(void) { return h(); }
