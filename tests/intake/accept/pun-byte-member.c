/* In the slice (original work, Apache-2.0); #599 C2 (ledger 182:a). A
   byte member access through a type-changing conversion written inline,
   as expat's SB_BYTE_TYPE spells it,
   ((const struct normal_encoding *)(enc))->type[...]: the semantics
   recognises its member path (C.addrPath) and clears the representation
   flag where the block's declared layout holds the path (C.MemberRepr),
   so the intake admits it (Slice.memberPun). The cast back to an
   enclosing union from a member's address, ((union u *)(void *)&g.i)->c,
   beside an unsequenced store stays out by slice.union-unseq
   (reject/voidptr-backcast.c). */
int putchar(int c);

struct enc { int kind; };
struct normal_encoding { struct enc e; unsigned char type[256]; };

static struct normal_encoding latin1 = { { 1 }, { 0 } };

int byte_type(const struct enc *enc, const char *p) {
  return ((const struct normal_encoding *)(enc))->type[(unsigned char)*p];
}

int main(void) {
  latin1.type['a'] = 7;
  putchar('0' + byte_type(&latin1.e, "a"));
  putchar('\n');
  return 0;
}
