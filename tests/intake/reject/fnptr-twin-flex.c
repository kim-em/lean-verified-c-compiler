/* Outside the slice (original work, Apache-2.0; decision 72): untagged
   structures of the same member data, one ending in a flexible array
   member (size 4), the other in `char d[8]` (size 12), are compatible
   (C17 6.2.7p1, 6.7.6.2p6) but not under C.CompMatch, which asks for one
   size; they are twins (Slice.compTwin compares no sizes). A call through
   a pointer converted between function types naming them is defined in
   C17 and undefined in the semantics, to a function the unit defines
   (line 15) or only declares (line 16). Refused (slice.fnptr-twin).
   expect: slice.fnptr-twin */
typedef struct { int n; char d[]; } A;
typedef struct { int n; char d[8]; } B;
static int in(A *p) { (void)p; return 1; }
int out(A *p);
int (*conv(int k))(void) { return k ? (int (*)(void))in : (int (*)(void))out; }
int use_in(B *b) { return ((int (*)(B *))conv(1))(b); }
int use_out(B *b) { return ((int (*)(B *))conv(0))(b); }
