#include <stdio.h>

void* print_char(void* c) {

    unsigned long tag = (unsigned long) *((void**)c);

    if (tag == 2) {
        unsigned char byte = 0;
        for (unsigned char i = 0; i < 8; i++) {
            // pointer to the bool
            void* b = *((void**)c + 1 + i);
            // tag of the bool
            unsigned char t = (char) *((char*)b);

            byte += t << i;
        }
        printf("%d", byte);
    }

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
