/* Outside the first slice (original work, Apache-2.0).
   A C99 inline-only definition that main calls, with no external
   definition in the unit: the external one is foreign. The semantics
   refuses it (ResolveOK.inlineExt, a model restriction), so the intake
   must refuse every such unit.
   expect: slice.function */
inline int sq(int x) { return x * x; }
int main(void) { return sq(2); }
