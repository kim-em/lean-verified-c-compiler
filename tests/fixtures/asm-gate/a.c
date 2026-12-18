/* Integration fixture proposed by lean-verified-asm (issue #2), unit A
   (original work, Apache-2.0). */
int g = 42;
int f(int);
int main(void) { return f(g) - 43; }
