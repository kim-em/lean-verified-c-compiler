/* Outside the slice: a structure with a volatile member of an enumerated
   type (original work, Apache-2.0). The C semantics gives such a member
   the bytes up to the next member, its padding included, as volatile;
   the slice keeps volatile and enumerated members out (Slice.memberOk),
   so no accepted program reaches that padding (bytes 4 to 7 here,
   read through unsigned char).
   expect: slice.type */
enum e { A };
struct s { volatile enum e x; long b; };
int f(void) { struct s l = {0}; return ((unsigned char *)&l)[5]; }
