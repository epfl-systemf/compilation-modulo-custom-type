#include <stdio.h>
void *sort_main(void);

/* Array backend */
int main(void) {
  void **p = (void **)sort_main();
  printf("sorted:");
  while ((unsigned long long)p[1] != 0) {
    printf(" %llu", (unsigned long long)p[0]);
    p += 2;
  }
  printf("\n");
  return 0;
}
