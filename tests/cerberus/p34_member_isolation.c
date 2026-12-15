// overlap: outside (Spike/Lang.lean has no structures or unions; the structures and unions slice is the subject, milestone 4)
// c11-expectation: none
// c11-cite: C17 6.7.2.1p15 (members at increasing addresses), 6.5.2.3p3, p4 (`.` and `->` designate the member); C/SemTestsStructs member_offset
/* Member isolation: stores to members through `.` and `->` leave the
   other members' values as they were. (The padding is not observed: its
   bytes are unspecified, C17 6.2.6.1p6; C/SemTestsStructs
   member_store_keeps_padding covers the semantics' choice.) */
struct s { char c; int x; long y; };
int main(void) {
  struct s v = { 1, 2, 3 };
  struct s *p = &v;
  p->x += 3;
  v.y = 7;
  return p->x == 5 && v.c == 1 && p->y == 7;
}
