/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/listsort.c: a linked list built with malloc,
 * sorted by merge sort and freed (software tracker, docs/TRACKER.md).
 *
 * The void-ptr demo: its only constructs outside lean-cc's intake are the
 * conversions to and from void * at malloc and free. No string literal
 * is used and no variadic function is called.
 */
#include <stdio.h>
#include <stdlib.h>

#define COUNT 20000

struct node {
  unsigned key;
  struct node *next;
};

/* A linear congruential generator (the constants of Numerical Recipes),
   modulo 2^32 as unsigned arithmetic is (C17 6.2.5p9). */
static unsigned long seed = 12345;
static unsigned next_key(void) {
  seed = (seed * 1664525ul + 1013904223ul) & 0xfffffffful;
  return (unsigned)(seed >> 8);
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

static void print_uint(unsigned v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  struct node *list = 0, *n;
  unsigned long sum = 0;
  int i, sorted = 1;
  for (i = 0; i < COUNT; i++) {
    n = malloc(sizeof *n);
    if (!n)
      return 1;
    n->key = next_key();
    n->next = list;
    list = n;
  }
  list = sort(list);
  for (i = 0, n = list; n; n = n->next, i++) {
    if (n->next && n->key > n->next->key)
      sorted = 0;
    sum = (sum * 31ul + n->key) & 0xfffffffful;
    if (i < 10) {
      print_uint(n->key);
      putchar('\n');
    }
  }
  print_uint((unsigned)i);
  putchar(' ');
  print_uint((unsigned)sum);
  putchar(' ');
  putchar(sorted ? 'y' : 'n');
  putchar('\n');
  while (list) {
    n = list->next;
    free(list);
    list = n;
  }
  return sorted ? 0 : 1;
}
