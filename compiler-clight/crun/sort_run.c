#include <stdio.h>
void *sort_main(void);

/* Default backend */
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
