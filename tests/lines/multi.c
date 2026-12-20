int g(int);
int h(int, int); int k(int);

int
sum(int n)
{
  int s = 0;
  for (int i = 0;
       i < n;
       i++)
    s += g(i);
  while (s > 100)
    s = s - h(s,
              1);
  switch (n) {
  case 1:
    s = k(s);
    break;
  default:
    s = 0;
  }
  return s;
}

static int
twice(int x)
{
  return 2 * x;
}

int
use(int x)
{
  do {
    x = twice(x);
  } while (x < 10);
  return x;
}
