/* Outside the slice: a used declaration of a structure with a volatile
   member, defined by another unit or the environment (original work,
   Apache-2.0). Its startup block may have the declaration's type
   (C.InitBlock.objEnv); the slice refuses the volatile member
   (Slice.checkComps, compOk, memberOk), and every declaration of the
   object has a compatible type (C.Linked.WF.sameObjType), so no
   accepted program has its volatile bit outside the listed ranges.
   expect: slice.type */
struct s { volatile int v; int x; };
extern struct s g;
int f(void) { return g.x; }
