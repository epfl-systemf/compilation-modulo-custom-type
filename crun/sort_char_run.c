#include <stdio.h>
void *sort_main(void);

/* Char backend: List is still boxed [tag, head, tail], but a Char is
   unboxed - the slot holds the packed byte directly. */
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
