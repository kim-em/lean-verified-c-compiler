/* PR 21's third review: a/io.c and b/io.c have one basename, so their
   unit tags must still differ (CUnit.tagOf hashes the path), or their
   static k and their section anchors would get one label. */
static int k(void) { return 3; }
int fa(void) { return k(); }
