#include <stdio.h>


void* char_le(void* c1, void* c2) {
    return ((void*) (unsigned long) ((unsigned long) c1 <= (unsigned long) c2));
}


void* print_char(void* c) {

    printf("%lu", (unsigned long) c);

    return c;
}


void* print(void* l) {

    unsigned long tag = (unsigned long) *((void**)l);
    void* hd;
    void* tl = l;
    
    while (tag == 4) {
      hd = *((void**)tl + 1);
      tl = *((void**)tl + 2);
      print_char(hd);
      tag = (unsigned long) *((void**)tl);
    }

    return l;
}
