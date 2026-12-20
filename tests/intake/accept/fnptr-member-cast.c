/* In the slice since fn-ptr F3a (original work, Apache-2.0): a
   function-pointer member reached through a pointer to its structure or
   union converted to a pointer to the member's type (C17 6.7.2.1p15,
   p16), with no member access. The load is an ordinary function-pointer
   object load. Member access (`s->cb`), member assignment and objects of
   these types stay refused until fn-ptr F3b. The structure and union
   pointers here come from a pointer to an `F` object, converted and back
   (6.3.2.3p7), and the object is only ever accessed as an `F`. */
typedef int (*F)(int);
struct S { F cb; };
union U { F cb; long n; };

static int inc(int x) { return x + 1; }

static int run(struct S *s) {
  F *p = (F *)s;
  return (*p)(41);
}

static int runu(union U *u) { return (*(F *)u)(1); }

int main(void) {
  F f = inc;
  F *fp = &f;
  if (run((struct S *)fp) != 42) return 1;
  if (runu((union U *)fp) != 2) return 2;
  return 0;
}
