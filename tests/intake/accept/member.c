/* In the slice "structures and unions": a linked list of structures
   through pointers, `->` on a chain of pointers, pointers to members,
   and an array member indexed through a pointer (original work,
   Apache-2.0). */
int putchar(int c);

struct node { int v; struct node *next; int tag[3]; };

struct node n3 = { 3, 0, { 7, 8, 9 } };
struct node n2 = { 2, &n3 };
struct node n1 = { 1, &n2, { 4 } };

static int total(struct node *p) {
  int s = 0;
  while (p) { s += p->v * 10 + p->tag[0]; p = p->next; }
  return s;
}

int main(void) {
  struct node local = { 5, &n1 };
  int *pv = &local.next->next->v;
  int *pt = n3.tag;
  *pv += 40;
  pt[2] = 1;
  local.tag[1] = local.next->next->next->tag[2];
  putchar('0' + total(&local) % 10);
  putchar('0' + n2.v % 10);
  putchar('0' + local.tag[1]);
  putchar('\n');
  return total(&local) & 63;
}
