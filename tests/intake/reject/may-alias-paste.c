/* Outside the slice: GCC's may_alias spelled through a macro that pastes
   its name and in a nested __typeof__ group (original work, Apache-2.0;
   decision 72, Driver.MayAliasAttr): the driver scans the preprocessed
   tokens, so the spelling the macro produces is the one it sees.
   expect: slice.may-alias */
#define CAT(a, b) a##b
#define MA __attribute__((CAT(may_, alias)))
typedef double D MA;
typedef __typeof__(*(double __attribute__((__may_alias__)) *)0) E;
int main(void) { return 0; }
