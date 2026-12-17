/* Outside the slice: a placement attribute the frontend drops (original
   work, Apache-2.0). GCC puts an initialised object declared persistent
   in .persistent; the pinned lean-c-frontend ignores the attribute with
   only a warning, so lean-cc would put it in .data.
   expect: slice.placement-attribute */
int calibration __attribute__((__persistent__)) = 7;
int main(void) { return calibration - 7; }
