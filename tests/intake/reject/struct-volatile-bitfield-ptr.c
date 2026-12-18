/* Outside the slice: a bit-field beside a volatile bit-field in the same
   byte, read through a pointer (original work, Apache-2.0). The C
   semantics judges a bit-field access through a pointer by the bytes
   (BFTouch falls back to the block's volatile bytes), which it would find
   volatile here, though C17 defines the read of p->f; the slice keeps
   every volatile member out (Slice.memberOk), so no accepted program
   reaches it.
   expect: slice.type */
struct s { unsigned f : 3; volatile unsigned v : 3; };
int f(void) { struct s x = {0}; struct s *p = &x; return (int)p->f; }
