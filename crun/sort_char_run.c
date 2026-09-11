#include <stdio.h>
void *sort_main(void);

/* Char backend */
int main(void) {
  void **l = (void **)sort_main();
  printf("sorted:");
  while ((unsigned long long)l[0] == 4) {
    printf(" %llu", (unsigned long long)l[1]);
    l = (void **)l[2];
  }
  printf("\n");
  return 0;
}
