/* Compiled by gcc -fcommon: g is a .comm symbol (SHN_COMMON), which the
   link model does not merge with a lean-cc common (Link.LinkError.commonForeign). */
int g;
int bump(void) { g += 2; return g; }
