/* The foreign component of accept/string-init.c (original work,
   Apache-2.0), compiled by gcc. */
int ext_sum(char *s, int n) {
  int t = 0;
  for (int i = 0; i < n; i++) t = (t * 31 + s[i]) % 1000003;
  return t;
}

int ext_ok(unsigned char *s) { return s[0] == 255 && s[1] == 128 && s[2] == 127 && s[3] == 0; }

/* A write through the pointer, to a copied byte and a zero-filled one. */
void ext_poke(char *s) { s[0] = 'Q'; s[7] = 'R'; }
