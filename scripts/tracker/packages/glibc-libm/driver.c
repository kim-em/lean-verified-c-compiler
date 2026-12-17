/* SPDX-License-Identifier: Apache-2.0 */
/* Copyright (c) 2026 Lean FRO, LLC. */
/*
 * scripts/tracker/packages/glibc-libm/driver.c: the tracker's driver for
 * the glibc libm files of the [glibc-libm] record (the double-precision
 * floor, ceil, trunc, round, rint, fabs and copysign of
 * sysdeps/ieee754/dbl-64), compiled outside glibc's build with the
 * stand-in headers of include/ (docs/TRACKER.md). Written from the C
 * standard's specification of those functions (C17 7.12.9, 7.12.7.2,
 * 7.12.11.1) and the names glibc's <math.h> declares them under (__floor
 * and so on), not from glibc's code: nothing was copied from glibc. It
 * prints every result's bits, so that every compiler's build is checked
 * against gcc -O1's output.
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static unsigned long long bits(double x)
{
	uint64_t u;
	memcpy(&u, &x, sizeof u);
	return (unsigned long long)u;
}

static double from_bits(unsigned long long b)
{
	uint64_t u = (uint64_t)b;
	double x;
	memcpy(&x, &u, sizeof x);
	return x;
}

int main(void)
{
	/* Zeros, halves and near-halves, the edges of the 2^52 range where
	 * every double is an integer, the smallest subnormal, the largest
	 * finite value, the infinities and a quiet NaN, each with both
	 * signs. rint is checked in the default floating-point environment
	 * (round to nearest): the driver never changes the rounding mode. */
	static const unsigned long long special[] = {
		0x0000000000000000ULL, /* +0 */
		0x0000000000000001ULL, /* smallest subnormal */
		0x3fdfffffffffffffULL, /* just below 0.5 */
		0x3fe0000000000000ULL, /* 0.5 */
		0x3fe0000000000001ULL, /* just above 0.5 */
		0x3ff0000000000000ULL, /* 1 */
		0x3ff8000000000000ULL, /* 1.5 */
		0x4004000000000000ULL, /* 2.5 */
		0x432fffffffffffffULL, /* 2^52 - 0.5 */
		0x4330000000000000ULL, /* 2^52 */
		0x4330000000000001ULL, /* 2^52 + 1 */
		0x7fefffffffffffffULL, /* largest finite */
		0x7ff0000000000000ULL, /* infinity */
		0x7ff8000000000000ULL, /* a quiet NaN */
	};
	static const double plain[] = { 0.1, 0.7, 2.25, 3.5, 7.75, 1e10 + 0.5, 123456.789, 4503599627370495.5 };
	const size_t ns = sizeof special / sizeof special[0], np = sizeof plain / sizeof plain[0];
	size_t i;
	int sign;

	for (sign = 0; sign < 2; sign++) {
		for (i = 0; i < ns + np; i++) {
			double x = i < ns ? from_bits(special[i]) : plain[i - ns];
			if (sign)
				x = -x;
			printf("%016llx floor %016llx ceil %016llx trunc %016llx round %016llx rint %016llx "
			       "fabs %016llx\n",
			       bits(x), bits(__floor(x)), bits(__ceil(x)), bits(__trunc(x)), bits(__round(x)),
			       bits(__rint(x)), bits(__fabs(x)));
		}
	}
	/* copysign: the magnitude of the first, the sign of the second
	 * (C17 7.12.11.1p2), for every first operand above, of either sign
	 * (zeros, subnormals, infinities and the NaN too), with the donors
	 * +0, -0, +1 and -1: a zero and a nonzero donor of each sign, so a
	 * result that ignored the donor, or read more of it than its sign,
	 * would differ. */
	static const double donor[] = { 0.0, -0.0, 1.0, -1.0 };
	for (sign = 0; sign < 2; sign++) {
		for (i = 0; i < ns + np; i++) {
			double x = i < ns ? from_bits(special[i]) : plain[i - ns];
			size_t d;
			if (sign)
				x = -x;
			printf("copysign %016llx:", bits(x));
			for (d = 0; d < sizeof donor / sizeof donor[0]; d++)
				printf(" %016llx", bits(__copysign(x, donor[d])));
			printf("\n");
		}
	}
	return 0;
}
