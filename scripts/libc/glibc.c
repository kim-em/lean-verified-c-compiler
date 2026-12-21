/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/libc/glibc.c: the header-only unit of the glibc contract
 * library (VerifiedCCSpec/C/Libc/Glibc.lean; #238). Its elaboration's
 * composite and enumeration tables are the library's type table, and its
 * function declarations are what each contract's type is checked against
 * (Libc.Library.check). scripts/libc/headers.py writes the elaboration to
 * VerifiedCCSpec/C/Libc/Glibc/Headers.lean, and checks it (--check).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
