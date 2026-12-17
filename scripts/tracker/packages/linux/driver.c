/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/linux/driver.c: the tracker's driver for the
 * Linux lib/ files of the [linux-lib] record (lib/sort.c,
 * lib/list_sort.c, lib/crc32.c and lib/zlib_inflate/), compiled
 * freestanding of the kernel with the stand-in headers of include/
 * (docs/TRACKER.md). It is written from those files' interfaces (the
 * prototypes of include/linux/sort.h, list_sort.h, crc32.h and zlib.h,
 * and what they document), not from their code: nothing was copied from
 * the kernel. It prints what each computes, so that every compiler's
 * build is checked against gcc -O1's output.
 */
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include <linux/crc32.h>
#include <linux/list_sort.h>
#include <linux/sort.h>
#include <linux/types.h>
#include <linux/zlib.h>

#include "inflate-data.h"

/* A linear congruential generator, for reproducible inputs. */
static unsigned long lcg_state = 1;
static unsigned long lcg(void)
{
	lcg_state = (lcg_state * 1103515245UL + 12345UL) % 2147483648UL;
	return lcg_state;
}

/* Set when a self-check fails or a test cannot run: the exit status is
 * then 1, so a run that did not complete its checks is no reference. */
static int failed;

/* A running checksum of what was printed less verbosely. */
static unsigned long mix(unsigned long h, unsigned long v)
{
	return (h * 31UL + v) % 4294967291UL;
}

/* --- sort and sort_r ---------------------------------------------- */

static int cmp_int(const void *a, const void *b)
{
	int x = *(const int *)a, y = *(const int *)b;
	return (x > y) - (x < y);
}

/* lib/sort.c picks its swap by the element size (and, without
 * CONFIG_HAVE_EFFICIENT_UNALIGNED_ACCESS, the base's alignment): 8-byte
 * multiples swap 64-bit words, other 4-byte multiples 32-bit words (the
 * ints and this 12-byte record), anything else bytes (the 5-byte key). */
struct rec {
	int key;
	int seq;
	int pad;
};

/* u64 keys, the type lib/sort.c's 64-bit swap reads them through. */
static int cmp_u64(const void *a, const void *b)
{
	u64 x = *(const u64 *)a, y = *(const u64 *)b;
	return (x > y) - (x < y);
}

struct key5 {
	unsigned char b[5];
};

static int cmp_key5(const void *a, const void *b)
{
	return memcmp(((const struct key5 *)a)->b, ((const struct key5 *)b)->b, 5);
}

static int cmp_rec_r(const void *a, const void *b, const void *priv)
{
	const struct rec *x = a, *y = b;
	int dir = *(const int *)priv;
	if (x->key != y->key)
		return dir * ((x->key > y->key) - (x->key < y->key));
	return (x->seq > y->seq) - (x->seq < y->seq);
}

/* The same order through the C library's qsort, on a copy of the
 * input: an independent oracle (C17 7.22.5.2). Each comparison below
 * orders its elements uniquely (equal elements are equal in every byte,
 * and the records' seq breaks ties), so both results must be identical. */
static int cmp_rec_desc(const void *a, const void *b)
{
	int dir = -1;
	return cmp_rec_r(a, b, &dir);
}

static void test_sort(void)
{
	enum { N = 2000, M = 700 };
	static int a[N];
	static struct rec r[M];
	static u64 w[M];
	static struct key5 k5[M];
	static int a0[N];
	static struct rec r0[M];
	static u64 w0[M];
	static struct key5 k50[M];
	unsigned long h = 0;
	int i, ok = 1, dir = -1;

	for (i = 0; i < N; i++)
		a[i] = (int)(lcg() % 1000) - 500;
	memcpy(a0, a, sizeof a);
	qsort(a0, N, sizeof a0[0], cmp_int);
	sort(a, N, sizeof a[0], cmp_int, NULL);
	ok = memcmp(a, a0, sizeof a) == 0;
	for (i = 0; i < N; i++) {
		if (i > 0 && a[i - 1] > a[i])
			ok = 0;
		/* Converted, not offset: a corrupted value near INT_MAX must
		 * not overflow (C17 6.5p5). */
		h = mix(h, (unsigned long)(unsigned)a[i]);
	}
	printf("sort: %d ints, ordered and same as qsort %d, min %d, max %d, checksum %lu\n", N, ok, a[0], a[N - 1], h);
	if (!ok)
		failed = 1;

	for (i = 0; i < M; i++) {
		r[i].key = (int)(lcg() % 50);
		r[i].seq = i;
		r[i].pad = i * 7 + 3; /* tied to the record, so a dropped third word shows */
	}
	memcpy(r0, r, sizeof r);
	qsort(r0, M, sizeof r0[0], cmp_rec_desc);
	sort_r(r, M, sizeof r[0], cmp_rec_r, NULL, &dir);
	h = 0;
	ok = memcmp(r, r0, sizeof r) == 0;
	for (i = 0; i < M; i++) {
		if (i > 0 && (r[i - 1].key < r[i].key ||
			      (r[i - 1].key == r[i].key && r[i - 1].seq > r[i].seq)))
			ok = 0;
		/* The range first, so that a corrupted seq cannot overflow
		 * seq * 7 + 3 (C17 6.5p5). */
		if (r[i].seq < 0 || r[i].seq >= M || r[i].pad != r[i].seq * 7 + 3)
			ok = 0;
		h = mix(h, (unsigned long)r[i].key * 1000UL + (unsigned long)r[i].seq);
	}
	printf("sort_r: %d 12-byte records, descending, ordered and same as qsort %d, first (%d, %d), checksum %lu\n",
	       M, ok, r[0].key, r[0].seq, h);
	if (!ok)
		failed = 1;

	/* 8-byte elements: the 64-bit word swap. */
	for (i = 0; i < M; i++) {
		/* Two draws, in separate statements: the order of two calls in
		 * one expression is unspecified (C17 6.5.2.2p10). */
		u64 hi = (u64)lcg();
		u64 lo = (u64)lcg();
		w[i] = (hi << 33) ^ lo;
	}
	memcpy(w0, w, sizeof w);
	qsort(w0, M, sizeof w0[0], cmp_u64);
	sort(w, M, sizeof w[0], cmp_u64, NULL);
	h = 0;
	ok = memcmp(w, w0, sizeof w) == 0;
	for (i = 0; i < M; i++) {
		if (i > 0 && w[i - 1] > w[i])
			ok = 0;
		/* A fingerprint, with the order check: most corruptions
		 * change it, not every one. */
		h = mix(h, (unsigned long)(w[i] % 4294967291u));
	}
	printf("sort: %d 8-byte keys, ordered and same as qsort %d, checksum %lu\n", M, ok, h);
	if (!ok)
		failed = 1;

	/* 5-byte elements (sizeof struct key5 is 5, its alignment 1): the
	 * byte swap. */
	for (i = 0; i < M; i++) {
		int j;
		for (j = 0; j < 5; j++)
			k5[i].b[j] = (unsigned char)(lcg() >> 20);
	}
	memcpy(k50, k5, sizeof k5);
	qsort(k50, M, sizeof k50[0], cmp_key5);
	sort(k5, M, sizeof k5[0], cmp_key5, NULL);
	h = 0;
	ok = sizeof k5[0] == 5 && memcmp(k5, k50, sizeof k5) == 0;
	for (i = 0; i < M; i++) {
		int j;
		if (i > 0 && memcmp(k5[i - 1].b, k5[i].b, 5) > 0)
			ok = 0;
		/* Every byte goes into the fingerprint, so most corruptions
		 * of any byte change it (not every one: it is a checksum). */
		for (j = 0; j < 5; j++)
			h = mix(h, (unsigned long)k5[i].b[j]);
	}
	printf("sort: %d 5-byte keys, ordered and same as qsort %d, checksum %lu\n", M, ok, h);
	if (!ok)
		failed = 1;
}

/* --- list_sort ------------------------------------------------------ */

/* NODE is the first member, so a pointer to it converts to a pointer to
 * its item (C17 6.7.2.1p15), with no container-of arithmetic. */
struct item {
	struct list_head node;
	int key;
	int seq;
};

#define ITEM_OF(p) ((struct item *)(void *)(p))

static int cmp_item(void *priv, const struct list_head *a, const struct list_head *b)
{
	(void)priv;
	/* Positive when A goes after B; equal keys keep their order (the
	 * sort is stable). */
	return ITEM_OF(a)->key > ITEM_OF(b)->key;
}

/* The index of the original node P is, or -1: found by comparing P with
 * each original's address for equality (C17 6.5.9p6), so that a link to
 * anything else is never followed. */
static int node_index(const struct item *items, int n, const struct list_head *p)
{
	int k;
	for (k = 0; k < n; k++)
		if (p == &items[k].node)
			return k;
	return -1;
}

static void test_list_sort(void)
{
	enum { N = 1500 };
	static struct item items[N];
	static int key0[N];
	static unsigned char seen[N];
	struct list_head head, *p;
	unsigned long h = 0;
	int i, n = 0, ok = 1, prev_key = -1, prev_k = -1, back = 1, closed;

	head.next = head.prev = &head;
	for (i = 0; i < N; i++) {
		items[i].key = (int)(lcg() % 97);
		key0[i] = items[i].key;
		items[i].seq = i;
		/* Append at the tail. */
		items[i].node.prev = head.prev;
		items[i].node.next = &head;
		head.prev->next = &items[i].node;
		head.prev = &items[i].node;
	}
	list_sort(NULL, &head, cmp_item);
	/* Each link is checked to be HEAD or one of the original nodes
	 * before it is followed (C17 6.5.3.2p4); anything else ends the walk
	 * as a failure. A node's identity is its address, not its (mutable)
	 * fields: its key and seq are then checked against the original's.
	 * Only the original objects are dereferenced, through their own
	 * pointers (&items[k].node or &head), never through a link value.
	 * The first node's prev link (to HEAD) is checked here, the others'
	 * and HEAD's through the next node's prev below. */
	p = head.next;
	if (p == NULL || (p != &head && node_index(items, N, p) < 0)) {
		back = ok = 0;
		p = NULL;
	} else if ((p == &head ? head.prev : items[node_index(items, N, p)].node.prev) != &head)
		back = 0;
	/* At most N nodes, so a chain that cycles without returning to HEAD
	 * ends the walk; the N-th node's next must then be HEAD. */
	while (p != NULL && p != &head && n < N) {
		int k = node_index(items, N, p);
		struct list_head *next = items[k].node.next;
		/* Each node once, with its own key and seq; equal keys in
		 * their original order (the sort is stable). */
		if (seen[k] || items[k].key != key0[k] || items[k].seq != k)
			ok = 0;
		seen[k] = 1;
		if (key0[k] < prev_key || (key0[k] == prev_key && k < prev_k))
			ok = 0;
		prev_key = key0[k];
		prev_k = k;
		h = mix(h, (unsigned long)k);
		n++;
		if (next == NULL || (next != &head && node_index(items, N, next) < 0)) {
			back = ok = 0;
			p = NULL;
			break;
		}
		if ((next == &head ? head.prev : items[node_index(items, N, next)].node.prev) != &items[k].node)
			back = 0;
		p = next == &head ? &head : &items[node_index(items, N, next)].node;
	}
	closed = p == &head;
	printf("list_sort: %d of %d nodes, back to the head %d, stable order %d, prev links %d, checksum %lu\n",
	       n, N, closed, ok, back, h);
	if (!(n == N && closed && ok && back))
		failed = 1;
}

/* --- crc32 ---------------------------------------------------------- */

/* lib/crc32.c steps a u32 pointer through its input and forms one a word
 * before its first aligned word (`--b` before `*++b`). So that this
 * arithmetic stays inside an array of u32 (C17 6.5.6p8), every buffer
 * passed to it is a byte view of a whole u32 array (its address, `&a`,
 * not its first element's, so the byte offsets stay within the object,
 * C17 6.3.2.3p7), starting GUARD bytes (two words) in. */
enum { GUARD = 8 };
#define WORDS(bytes) ((GUARD + (bytes) + 3) / 4)

static void test_crc32(void)
{
	enum { LEN = 10007 };
	static u32 buf_words[WORDS(LEN)];
	static u32 check_words[WORDS(9)];
	unsigned char *buf = (unsigned char *)(void *)&buf_words + GUARD;
	unsigned char *check = (unsigned char *)(void *)&check_words + GUARD;
	u32 le, c, be;
	size_t i;

	memcpy(check, "123456789", 9);
	for (i = 0; i < LEN; i++)
		buf[i] = (unsigned char)(lcg() >> 16);
	/* The standard check values over "123456789": CRC-32 0xcbf43926,
	 * CRC-32C 0xe3069283, CRC-32/BZIP2 0xfc891918. */
	le = crc32_le(~0u, check, 9) ^ ~0u;
	c = __crc32c_le(~0u, check, 9) ^ ~0u;
	be = crc32_be(~0u, check, 9) ^ ~0u;
	printf("crc32_le check: %08lx\n", (unsigned long)le);
	printf("crc32c_le check: %08lx\n", (unsigned long)c);
	printf("crc32_be check: %08lx\n", (unsigned long)be);
	if (le != 0xcbf43926u || c != 0xe3069283u || be != 0xfc891918u)
		failed = 1;
	/* Every starting offset modulo 8, and lengths that are not multiples
	 * of the table width. */
	for (i = 0; i < 8; i++)
		printf("crc32 at %lu: le %08lx be %08lx c %08lx\n", (unsigned long)i,
		       (unsigned long)crc32_le(0u, buf + i, LEN - 2 * i),
		       (unsigned long)crc32_be(0u, buf + i, LEN - 2 * i),
		       (unsigned long)__crc32c_le(~0u, buf + i, LEN - 3 * i));
	/* At the aligned start, every tail length after the eight-byte
	 * steps, 0 to 7 (LEN is 7 modulo 8). */
	for (i = 0; i < 8; i++)
		printf("crc32 of %lu bytes: le %08lx be %08lx c %08lx\n", (unsigned long)(LEN - i),
		       (unsigned long)crc32_le(0u, buf, LEN - i), (unsigned long)crc32_be(0u, buf, LEN - i),
		       (unsigned long)__crc32c_le(~0u, buf, LEN - i));
}

/* --- zlib_inflate --------------------------------------------------- */

static void test_inflate(void)
{
	enum { OUT_LEN = INFLATED_LEN + 16 };
	static u32 out_words[WORDS(OUT_LEN)]; /* OUT goes to crc32_le */
	unsigned char *out = (unsigned char *)(void *)&out_words + GUARD;
	static unsigned char chunked[INFLATED_LEN + 64];
	z_stream strm;
	size_t got = 0, used = 0;
	int n, rc, calls = 0, same, cursors = 1;
	unsigned long crc;

	n = zlib_inflate_blob(out, OUT_LEN, raw_deflate, sizeof raw_deflate);
	/* The length is checked before the buffer is read. */
	crc = n > 0 && n <= OUT_LEN ? (unsigned long)(crc32_le(~0u, out, (size_t)n) ^ ~0u) : 0UL;
	printf("zlib_inflate_blob: %d bytes (expected %d), crc32 %08lx (expected %08lx)\n", n, INFLATED_LEN,
	       crc, (unsigned long)INFLATED_CRC32);
	if (n != INFLATED_LEN || crc != (unsigned long)INFLATED_CRC32)
		failed = 1;
	if (n > 20 && n <= INFLATED_LEN) {
		/* Only the bytes produced are searched. */
		const unsigned char *nl = memchr(out, '\n', (size_t)n);
		if (nl != NULL)
			printf("first line: %.*s", (int)(nl - out + 1), (char *)out);
		else
			printf("first line: no newline in %d bytes\n", n);
	}

	/* The zlib-wrapped stream, a little input and output at a time. */
	memset(&strm, 0, sizeof strm);
	strm.workspace = malloc((size_t)zlib_inflate_workspacesize());
	if (strm.workspace == NULL || zlib_inflateInit2(&strm, MAX_WBITS) != Z_OK) {
		printf("zlib_inflateInit2 failed\n");
		free(strm.workspace);
		failed = 1;
		return;
	}
	/* The offsets come from the lengths offered and left, and the
	 * returned cursors are compared with the addresses they give, not
	 * subtracted (C17 6.5.6p9 needs both in one array). */
	do {
		size_t left = sizeof zlib_stream - used, room = sizeof chunked - got;
		/* At most 37 bytes in and 61 out, never past either end. */
		unsigned in_n = left < 37 ? (unsigned)left : 37u, out_n = room < 61 ? (unsigned)room : 61u;
		strm.next_in = zlib_stream + used;
		strm.avail_in = in_n;
		strm.next_out = chunked + got;
		strm.avail_out = out_n;
		rc = zlib_inflate(&strm, Z_SYNC_FLUSH);
		calls++;
		if (strm.avail_in > in_n || strm.avail_out > out_n) {
			cursors = 0;
			break;
		}
		used += in_n - strm.avail_in;
		got += out_n - strm.avail_out;
		if (strm.next_in != zlib_stream + used || strm.next_out != chunked + got) {
			cursors = 0;
			break;
		}
	} while (rc == Z_OK && got < sizeof chunked && calls < 1000);
	same = n > 0 && n <= OUT_LEN && got == (size_t)n && memcmp(out, chunked, got) == 0;
	printf("zlib_inflate in chunks: status %d after %d calls, %lu bytes, same as the blob %d, total_out %lu, "
	       "total_in %lu, input consumed %d, cursors %d\n", rc, calls, (unsigned long)got, same,
	       (unsigned long)strm.total_out, (unsigned long)strm.total_in, used == sizeof zlib_stream, cursors);
	/* The whole stream is consumed: an early end with input left over
	 * is a failure even when the output matches. */
	if (rc != Z_STREAM_END || !same || strm.total_out != got || strm.total_in != used ||
	    used != sizeof zlib_stream || !cursors)
		failed = 1;
	rc = zlib_inflateEnd(&strm);
	printf("zlib_inflateEnd: status %d\n", rc);
	if (rc != Z_OK)
		failed = 1;
	free(strm.workspace);
}

int main(void)
{
	test_sort();
	test_list_sort();
	test_crc32();
	test_inflate();
	return failed;
}
