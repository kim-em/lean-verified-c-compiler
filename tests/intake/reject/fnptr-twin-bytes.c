/* Outside the slice (original work, Apache-2.0; decision 72): a byte
   copy carries a pointer to a function taking `A *` into an object of a
   pointer to a function taking `B *`, A and B twins (Slice.compTwin).
   The objects' types are refused (slice.fnptr-twin).
   expect: slice.fnptr-twin */
typedef struct { int a; } A;
typedef struct { int a; } B;
int get(A *p);
int use(B *b) {
  int (*fa)(A *) = get;
  int (*fb)(B *);
  __builtin_memcpy(&fb, &fa, sizeof fa);
  return fb(b);
}
