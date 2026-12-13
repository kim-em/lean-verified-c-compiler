/* PR 21's third review: a compiled main calling the foreign get(void)
   (get.c, compiled by gcc). Checked with --foreign=get:0, the arity of the
   prototype; --foreign=get:1 disagrees with it and is refused. Linked with
   ld -Ttext=0, the startup code's .text lies at address 0, which the
   loader never maps: refused too. */
int get(void);
int main(void) { return get(); }
