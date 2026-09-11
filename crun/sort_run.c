#include <stdio.h>
void *sort_main(void);

/* Default backend: everything is a boxed block [tag, field0, ...].
   Tags: Bool/False=0 Bool/True=1 Char/MkChar=2 List/Nil=3 List/Cons=4.
   A Char is [2, b0, ..., b7] with each bi a boxed Bool, b0 the low bit. */
static unsigned long long unchar(void **c) {
  unsigned long long v = 0;
  for (int i = 0; i < 8; i++) {
    void **b = (void **)c[1 + i];
    if ((unsigned long long)b[0] == 1) v |= 1ULL << i;
  }
  return v;
}

int main(void) {
  void **l = (void **)sort_main();
  printf("sorted:");
  while ((unsigned long long)l[0] == 4) {
    printf(" %llu", unchar((void **)l[1]));
    l = (void **)l[2];
  }
  printf("\n");
  return 0;
}
