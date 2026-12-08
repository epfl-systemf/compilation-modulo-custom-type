#include <stdio.h>

void* char_le(void* c1, void* c2) {
    return ((void*) (unsigned long) ((unsigned long) c1 <= (unsigned long) c2));
}

void* print_char(void* c) {

    printf("%lu", (unsigned long) c);
    return c;
}


void* print(void* l) {

    unsigned long* content = l;

    for(int i = 0; content[i+1]; i += 2) {
        print_char((void*) content[i]);
    }

    return l;
}
