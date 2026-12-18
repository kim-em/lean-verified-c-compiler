/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/listsort.c: a linked list built with malloc,
 * sorted by merge sort and freed (software tracker, docs/TRACKER.md).
 *
 * Its void * uses are at malloc and free only (malloc's result, free's
 * parameter, and the conversions to and from void * there), which
 * lean-cc's intake now takes; it was the void-ptr demo until then. No string literal is used
 * and no variadic function is called.
 *
 * It prints the ten smallest keys, then the count, a checksum of the
 * sorted keys and whether they are in order (y or n).
 */
#include <stdio.h>
#include <stdlib.h>

#define COUNT 20000

struct node {
  unsigned long key;
  struct node *next;
};

/* A linear congruential generator (the constants of Numerical Recipes)
   with a 32-bit state: unsigned long has at least 32 bits (C17
   5.2.4.2.1) and its arithmetic wraps modulo a power of two at least 2^32
   (6.2.5p9), so the mask leaves the state modulo 2^32. A key is the
   state's top 24 bits. */
static unsigned long seed = 12345;
static unsigned long next_key(void) {
  seed = (seed * 1664525ul + 1013904223ul) & 0xfffffffful;
  return seed >> 8;
}

static struct node *merge(struct node *a, struct node *b) {
  struct node head = {0}, *tail = &head;
  while (a && b) {
    if (a->key <= b->key) {
      tail->next = a;
      a = a->next;
    } else {
      tail->next = b;
      b = b->next;
    }
    tail = tail->next;
  }
  tail->next = a ? a : b;
  return head.next;
}

static struct node *sort(struct node *list) {
  struct node *slow, *fast, *back;
  if (!list || !list->next)
    return list;
  slow = list;
  fast = list->next;
  while (fast && fast->next) {
    slow = slow->next;
    fast = fast->next->next;
  }
  back = slow->next;
  slow->next = 0;
  return merge(sort(list), sort(back));
}

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

static void free_list(struct node *list) {
  struct node *n;
  while (list) {
    n = list->next;
    free(list);
    list = n;
  }
}

int main(void) {
  struct node *list = 0, *n;
  unsigned long sum = 0, count = 0;
  int i, sorted = 1;
  for (i = 0; i < COUNT; i++) {
    n = malloc(sizeof *n);
    if (!n) {
      free_list(list);
      return 1;
    }
    n->key = next_key();
    n->next = list;
    list = n;
  }
  list = sort(list);
  for (n = list; n; n = n->next, count++) {
    if (n->next && n->key > n->next->key)
      sorted = 0;
    sum = (sum * 31ul + n->key) & 0xfffffffful;
    if (count < 10) {
      print_ulong(n->key);
      putchar('\n');
    }
  }
  print_ulong(count);
  putchar(' ');
  print_ulong(sum);
  putchar(' ');
  putchar(sorted ? 'y' : 'n');
  putchar('\n');
  free_list(list);
  return sorted ? 0 : 1;
}
