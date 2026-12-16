/* Outside the slice: a structure with a volatile member of an enumerated
   type (original work, Apache-2.0). The C semantics gives such a member
   the bytes up to the next member, its padding included, as volatile;
   the slice keeps volatile and enumerated members out (Slice.memberOk),
   so no accepted program reaches that padding.
   expect: slice.type */
enum e { A };
struct s { char a; volatile enum e x; char b; };
int f(void) { struct s l = {0}; l.a = 0; return l.a; }
