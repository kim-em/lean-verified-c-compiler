// overlap: outside (Spike/Lang.lean has no structures or unions; the structures and unions slice is the subject, milestone 4)
// c11-expectation: none
// c11-cite: C17 6.2.5p20 and 6.5.2.1p2 (array elements, here structures, are contiguous), 6.7.9p17-p20 (designated initialisers); C/SemTestsStructs struct_subobject
/* An array of structures with a designated initialiser; a pointer
   walks its elements. */
struct pt { int x; long y; };
struct pt a[3] = { [2] = { 5, 6 }, [0].y = 4 };
int main(void) {
  struct pt *p = &a[0];
  long s = 0;
  int i = 0;
  while (i < 3) { s += p->x + p->y; p++; i++; }
  return s == 15 && a[1].x == 0;
}
