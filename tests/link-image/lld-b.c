/* lld fixture (issue #244; original work, Apache-2.0): a unit with its
   own read-only data, called from lld-a.c. */
static const char digits[4] = {1, 2, 3, 0};
int sum(void) { return digits[0] + digits[1] + digits[2]; }
