/* Under -fcommon, the nocommon attribute keeps the tentative definition
   of h an ordinary definition (GCC's Common Variable Attributes). */
int h __attribute__((nocommon));
int g;
int main(void) { return g + h; }
