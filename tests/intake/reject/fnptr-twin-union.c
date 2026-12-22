/* Outside the slice (original work, Apache-2.0; decision 72): a union of
   two pointers to functions whose parameters point to twin structures
   (Slice.compTwin) carries a pointer from one function type to the other
   without a cast. The union's type names neither entry directly, so it
   is not refused itself: each member access is, by its type: the
   initialiser at line 14, the store at line 15 and the call's callee at
   line 16 (slice.fnptr-twin).
   expect: slice.fnptr-twin */
typedef struct { int a; } A;
typedef struct { int a; } B;
int get(A *p);
union U { int (*fa)(A *); int (*fb)(B *); };
int use(B *b) {
  union U u = {0};
  u.fa = get;
  return u.fb(b);
}
