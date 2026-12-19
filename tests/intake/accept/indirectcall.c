/* In the slice since fn-ptr F3a (original work, Apache-2.0): a call
   through the dereferenced function designator, which decays to a
   pointer to the function, then is dereferenced to the designator, which
   decays again (C17 6.5.3.2p4, 6.3.2.1p4). */
static int g(int x) { return x + 1; }
static int f(int x) { return (*g)(x); }

int main(void) { return f(41) == 42 ? 0 : 1; }
