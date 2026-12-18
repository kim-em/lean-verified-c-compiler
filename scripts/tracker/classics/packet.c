/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/packet.c: a message header embedded in a
 * frame, the header ending in a flexible array member for its payload
 * (software tracker, docs/TRACKER.md).
 *
 * The flexible-init demo: the frame is a static object whose header is
 * a structure with a flexible array member, initialised with an empty
 * payload, which GCC accepts as an extension (C17 6.7.2.1p3 does not
 * allow such a structure as a member; GNU C does). lean-c-frontend
 * refuses that initialiser, the first stage that refuses this program;
 * what the intake would say about the structure type is hidden behind it
 * (docs/TRACKER.md, Unblockers). It prints with putchar.
 */
#include <stdio.h>

struct header {
  int kind;
  int length;
  unsigned char payload[];
};

struct frame {
  struct header h;
};

static struct frame idle = {{7, 0, {}}};

int main(void) {
  putchar('0' + idle.h.kind);
  putchar('0' + idle.h.length);
  putchar('\n');
  return 0;
}
