/* In the slice (original work, Apache-2.0): functions declared without a
   prototype and defined by the foreign component, called with no
   arguments (C17 6.5.2.2p6: defined, the definitions having no
   parameters), of void, int and double results. */
int putchar(int c);
void ping();
int get();
double half();
int main(void) {
  ping();
  putchar('0' + get());
  putchar(half() == 0.5 ? 'y' : 'n');
  putchar('\n');
  return 0;
}
