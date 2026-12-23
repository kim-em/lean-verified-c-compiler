/* Outside the slice (original work, Apache-2.0; decision 72; #1404): an
   untagged structure and its `__attribute__((packed))` copy are twins.
   GNU layout attributes move `i` from offset 4 to offset 1 without
   changing the member names and types C17 6.2.7p1 compares, so another
   unit's untagged `{ char c; int i; }` may be compatible with both;
   Slice.compTwin compares untagged entries by member names and bit-field
   widths, not offsets (docs/C-SEMANTICS.md, the home of an external
   definition). The converted pointer's type is refused at line 15.
   expect: slice.fnptr-twin */
typedef struct { char c; int i; } A;
typedef struct __attribute__((packed)) { char c; int i; } B;
int (*getp(void))(void);
int use(A *a) {
  (void)a;
  return ((int (*)(B *))getp())(0);
}
