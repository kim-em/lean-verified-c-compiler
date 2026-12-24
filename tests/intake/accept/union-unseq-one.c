/* Original work, Apache-2.0. Full expressions whose union member
   accesses all select one member, with a write not at the root and a
   dereference, but no access of character type through a union member
   or a pointer (decision 72; docs/C-SEMANTICS.md, slice.union-unseq;
   Slice.fullChecks): the shapes of WjCryptLib's SHA-1 `blk`, zlib's
   `tree[n].Dad = tree[m].Dad = (ush)node` (trees.c) and SQLite's
   `pLoop->u.btree.nEq = pLoop->nLTerm = nKeyCol` and `pOut->u.i =
   p->apCsr[pOp->p1]->seqCount++`. In the execution from `main` (valid
   indices, distinct entries to `dads`), every unsequenced pair of
   accesses with a write is to distinct objects, so each is defined
   (C17 6.5p2). */
typedef union { unsigned char c[64]; unsigned l[16]; } block64;
typedef struct {
  union { unsigned short freq; unsigned short code; } fc;
  union { unsigned short dad; unsigned short len; } dl;
} ct_data;
struct loop { union { struct { unsigned short nEq; } btree; int x; } u; unsigned short nLTerm; };
struct mem { union { long i; double r; } u; };
struct cursor { long seqCount; };
struct vdbe { struct cursor **apCsr; };
struct op { int p1; };

static unsigned blk(block64 *block, unsigned z, unsigned v, int i) {
  z += v + (block->l[i & 15] = ((block->l[(i + 13) & 15] ^ block->l[i & 15]) << 1));
  return z;
}
static void dads(ct_data *tree, int n, int m, int node) {
  tree[n].dl.dad = tree[m].dl.dad = (unsigned short)node;
}
static void neq(struct loop *pLoop, unsigned short nKeyCol) {
  pLoop->u.btree.nEq = pLoop->nLTerm = nKeyCol;
}
static void seq(struct mem *pOut, struct vdbe *p, struct op *pOp) {
  pOut->u.i = p->apCsr[pOp->p1]->seqCount++;
}
int main(void) {
  block64 b = { { 0 } };
  ct_data tree[3] = { { { 0 }, { 0 } } };
  struct loop lp = { { { 0 } }, 0 };
  struct mem out = { { 0 } };
  struct cursor c0 = { 7 }, c1 = { 40 };
  struct cursor *cs[2] = { &c0, &c1 };
  struct vdbe v = { cs };
  struct op o = { 1 };
  b.l[3] = 5u;
  b.l[0] = 3u;
  if (blk(&b, 1u, 2u, 3) != 1u + 2u + ((3u ^ 5u) << 1) || b.l[3] != ((3u ^ 5u) << 1))
    return 1;
  dads(tree, 0, 2, 9);
  if (tree[0].dl.dad != 9 || tree[2].dl.dad != 9 || tree[1].dl.dad != 0)
    return 2;
  neq(&lp, 4);
  if (lp.u.btree.nEq != 4 || lp.nLTerm != 4)
    return 3;
  seq(&out, &v, &o);
  return out.u.i == 40 && c1.seqCount == 41 && c0.seqCount == 7 ? 0 : 4;
}
