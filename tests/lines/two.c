int g(int);
int
f(int x)
{
  int y = g(x);
  if (y)
    return
      y + 1;
  return 0;
}

int h(void) { return 3; }
