#include <stdio.h>

void *pool_main(void);
extern void *pool_data[];
extern void *pool;

static const char *bool_name(unsigned long long t) {
  return t == 0 ? "False" : t == 1 ? "True" : "?";
}

/* pool_main() builds Cons(not True, Nil). We then inspect it structurally,
 * and we also look at where the elements live in memory.  */
int main(void) {
  void **v = (void **)pool_main();
  unsigned long long tag = (unsigned long long)v[0];
  printf("head tag      = %llu (%s)\n", tag, tag == 3 ? "Cons" : tag == 2 ? "Nil" : "?");
  if (tag == 3) {
    void **hd = (void **)v[1];
    void **tl = (void **)v[2];
    printf("  car         = %llu (%s)\n", (unsigned long long)hd[0],
           bool_name((unsigned long long)hd[0]));
    printf("  cdr tag     = %llu (%s)\n", (unsigned long long)tl[0],
           (unsigned long long)tl[0] == 2 ? "Nil" : "?");
  }
  printf("result offset = %ld words into pool_data\n", (long)(v - (void **)pool_data));
  printf("bump          = %llu\n", (unsigned long long)pool_data[0]);
  printf("pool moved    = %s\n", pool == (void *)pool_data ? "no (still static chunk)" : "yes");
  return 0;
}
