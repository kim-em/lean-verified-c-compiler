enum e { A };
struct in { enum e k; };
struct out { struct in *p; };
extern struct out *gp;
int main(void) { return 0; }
