struct s { int x; };
_Alignas(8) extern struct s g;
int main(void) { return g.x; }
