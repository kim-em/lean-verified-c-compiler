/* In the slice since fn-ptr F3a (original work, Apache-2.0): a
   function-pointer member of a structure or union reached through an
   object pointer, with no member access: the pointer to the aggregate
   converted to a pointer to its first member (C17 6.7.2.1p15, p16), or a
   character pointer to it advanced by a later member's offset and
   converted (6.3.2.3p7, 7.19p3). Loads and stores through it are
   ordinary function-pointer object accesses. The objects are the
   foreign component's (accept-env/fnptr-member-cast.c), which reads the
   stored members back as members (and calls the union's), and the tag
   beside one. The first-member conversion may also be used inline, on a
   pointer a call returns (`(*(F *)get_s())(41)`, `Slice.goodPun`); the
   offset form is held in an `F *` first (inline, it is `slice.pun`). F3a
   refused a member access (`s->cb`), aggregate assignment and
   definitions of these types, hence the object pointer; F3b-i admits
   them for an admitted member type, and a structure copy under
   `Slice.copyOk` (accept/fnptr-member-access.c, accept/fnptr-sig.c). */
typedef int (*F)(int);
struct S;
union U;
struct T;
struct S *get_s(void);
union U *get_u(void);
struct T *get_t(void);
int set_s(void);
int set_t(void);
long tag_t(void);
int call_u(int x);
extern F held;
extern F late;
void set_late(void);
int unit_twice(int x) { return 2 * x; }

static int inc(int x) { return x + 1; }
static int dbl(int x) { return 2 * x; }

int main(void) {
  F *ps = (F *)get_s();
  if (*ps) return 1;
  *ps = inc;
  if ((*ps)(41) != 42 || !set_s()) return 2;
  if ((*(F *)get_s())(1) != 2) return 6;
  F *pu = (F *)get_u();
  *pu = dbl;
  if ((*pu)(21) != 42 || call_u(4) != 8 || (*(F *)get_u())(3) != 6) return 3;
  unsigned char *bytes = (unsigned char *)get_t();
  F *pt = (F *)(bytes + 8); /* struct T { long tag; F cb; }: cb's offset */
  if (*pt || set_t()) return 4;
  *pt = dbl;
  if ((*pt)(5) != 10 || !set_t() || tag_t() != 7) return 5;
  if (held != unit_twice || held(21) != 42 || (*held)(4) != 8) return 7;
  if (late) return 8;
  set_late();
  if (late != unit_twice || late(9) != 18) return 9;
  return 0;
}
