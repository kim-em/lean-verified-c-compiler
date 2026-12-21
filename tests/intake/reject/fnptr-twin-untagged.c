/* Outside the slice (original work, Apache-2.0; decision 72): two
   untagged structures of one layout and member names are twins
   (Slice.compTwin): a third unit's untagged structure with those members
   is compatible with both (C17 6.2.7p1), so a call through a pointer
   converted to a function type naming one, to a function whose type names
   the other, may be defined, where the semantics, comparing the two as
   distinct entries, may make it undefined. The
   converted pointer's type is refused at the conversion (line 15), the
   pointer it converts naming no structure (slice.fnptr-twin).
   expect: slice.fnptr-twin */
typedef struct { int a; } A;
typedef struct { int a; } B;
int (*getp(void))(void);
int use(B *b) {
  return ((int (*)(B *))getp())(b);
}
