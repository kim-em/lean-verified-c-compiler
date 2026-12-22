/* In the slice since c-2c (original work, Apache-2.0): nauty's kill
   flag (nauty.h's `extern volatile int nauty_kill_request`, defined in
   nautil.c, which accept-env/volatile-kill.c stands in for, compiled by
   gcc). This unit reads it in a loop and stores to it with plain loads
   and stores, each a volatile access (the profile's choice of what an access is, C17
   6.7.3p8, N1570's p7; observable by 5.1.2.3p6); the
   foreign unit sets and reads it between them. Its output is fixed
   (volatile-kill.stdout, exit 0). */
int putchar(int c);
extern volatile int nauty_kill_request;
void request_kill(void);
int kill_seen(void);

static int work(int n) {
  int i, s = 0;
  for (i = 0; i < n; i++) {
    if (nauty_kill_request) return -1;
    s += i;
  }
  return s;
}

int main(void) {
  if (work(10) != 45) return 1;
  request_kill();
  if (work(10) != -1) return 2;
  nauty_kill_request = 0;
  if (kill_seen()) return 3;
  if (work(4) != 6) return 4;
  nauty_kill_request = 5;
  if (kill_seen() != 5) return 5;
  putchar('k');
  putchar('\n');
  return 0;
}
