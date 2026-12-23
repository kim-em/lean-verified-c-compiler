/* Original work, Apache-2.0; issue #1437, witness 3. As one.c, the
   pointer's type without a prototype (fn-ptr F3e, #1356): the call
   through it passes one argument, which the definition env-one.c gives
   `ping` takes, a defined call (C17 6.5.2.2p6, 6.7.6.3p15). */
typedef void (*F)();
void ping();
F get(void);
int main(void) { int x = 0; if (x) ping(); get()(&x); return x != 5; }
