/* Outside the slice (original work, Apache-2.0; decision 72): two
   untagged structures of one layout and member names are twins
   (Slice.compTwin): a third unit's untagged structure with those members
   is compatible with both (C17 6.2.7p1), so a call through a pointer
   converted from one to the other may be defined, where the semantics,
   comparing the two as distinct entries, makes it undefined. The
   converted pointer's type is refused (slice.fnptr-twin).
   expect: slice.fnptr-twin */
typedef struct { int a; } A;
typedef struct { int a; } B;
int get(A *p);
int use(B *b) { int (*g)(B *) = (int (*)(B *))get; return g(b); }
