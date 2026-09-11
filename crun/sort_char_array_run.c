#include <stdio.h>
void *sort_main(void);

/* Array backend: a list is a pointer into an array of interleaved pairs
   (element, remaining-length).  Element k sits at byte 16*k, its counter
   at 16*k+8; the counter reaching 0 marks the end. */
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
