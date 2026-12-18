/* A PIE GNU ld keeps hidden definitions global in (issue #245): `hv`
   is referred to RIP-relatively and `hf` not at all, so neither is
   called through the PLT, and under -fvisibility=hidden the image keeps
   them, and `main`, GLOBAL HIDDEN. */
int hv = 6;
int hf(void) { return 1; }
int main(void) { return hv + 1; }
