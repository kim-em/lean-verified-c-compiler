/* In the slice (original work, Apache-2.0): functions declared without a
   prototype and defined by the foreign component, called with no
   arguments (C17 6.5.2.2p6: defined, the definitions having no
   parameters and compatible types, 6.7.6.3p15), of void, int, long long
   (a value above UINT32_MAX), signed char (-1, promoted by the caller),
   float and double results. */
int putchar(int c);
void ping();
int get();
long long wide();
signed char minus();
float third();
double half();
int main(void) {
  ping();
  putchar('0' + get());
  putchar(wide() == 0x123456789LL ? 'w' : 'n');
  putchar(minus() + 1 == 0 ? 'm' : 'n');
  putchar(third() == 0.25f ? 'f' : 'n');
  putchar(half() == 0.5 ? 'y' : 'n');
  putchar('\n');
  return 0;
}
