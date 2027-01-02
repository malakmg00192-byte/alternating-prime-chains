/*
 * alt_chain_sieve.c
 * Faster search for chains of L consecutive primes with alternating gaps A, B.
 * Same tests as alt_chain_search.c; only the pre-filter differs.
 * Murtadha A. Sultan, 2026. ORCID 0009-0007-0350-4684.
 *
 * Build:  gcc -O3 -march=native alt_chain_sieve.c -o alt_chain_sieve
 * Usage:  ./alt_chain_sieve L ORDER A B LO HI
 *         (arguments as in alt_chain_search.c; LO must be at least 10^6)
 *
 * Method:
 *  1. n is written as n = r + k W, W = 2*3*5*7*11*13*17*19*23, where r runs
 *     over the residues for which no n + h_j is divisible by a prime <= 23.
 *  2. For each r, the values of k are sieved as a bit array: for every prime
 *     p from 29 to PSIEVE, the k with some n + h_j divisible by p lie in at
 *     most L residue classes modulo p, which are removed by OR-ing
 *     precomputed 64-bit patterns.
 *  3. Survivors are checked against the primes from PSIEVE to about 2000 by
 *     table look-up, then with a base-2 Fermat test, and finally every
 *     n + h_j is tested with Miller-Rabin to the first 12 prime bases
 *     (deterministic below 3.18e23) and every odd number strictly between
 *     consecutive members must be composite.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef uint64_t u64;

static u64 mulm(u64 a, u64 b, u64 m) { return (u128)a * b % m; }
static u64 powm(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) { if (e & 1) r = mulm(r, a, m); a = mulm(a, a, m); e >>= 1; }
    return r;
}
static int is_prime(u64 n) {
    static const u64 base[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    if (n < 2) return 0;
    for (int i = 0; i < 12; i++) if (n % base[i] == 0) return n == base[i];
    u64 d = n - 1; int s = 0;
    while (!(d & 1)) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        u64 x = powm(base[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int r = 1; r < s; r++) { x = mulm(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
static int fermat2(u64 n) { return powm(2, n - 1, n) == 1; }

#define PSIEVE 211      /* primes 29..PSIEVE are sieved with bit patterns */
#define PCHECK 2000     /* primes above PSIEVE up to here are checked by look-up */
#define CH 2048         /* words per sieve chunk */

static long inv_mod(long a, long m) {          /* m prime, a not 0 mod m */
    long t = 0, nt = 1, r = m, nr = a % m;
    while (nr) { long q = r / nr, x; x = t - q * nt; t = nt; nt = x; x = r - q * nr; r = nr; nr = x; }
    return t < 0 ? t + m : t;
}

int main(int argc, char **argv) {
    if (argc != 7) { fprintf(stderr, "usage: %s L ORDER A B LO HI\n", argv[0]); return 1; }
    int L = atoi(argv[1]), order = atoi(argv[2]), A = atoi(argv[3]), B = atoi(argv[4]);
    u64 lo = strtoull(argv[5], 0, 10), hi = strtoull(argv[6], 0, 10);
    if (L < 2 || L > 60) { fprintf(stderr, "L must be 2..60\n"); return 1; }
    if (lo < 1000000) { fprintf(stderr, "LO must be at least 10^6\n"); return 1; }

    u64 off[64]; off[0] = 0;
    for (int i = 1; i < L; i++) {
        int first_gap = ((i - 1) % 2 == 0);
        off[i] = off[i - 1] + ((first_gap == (order == 0)) ? A : B);
    }

    const int wp[] = {2,3,5,7,11,13,17,19,23};
    u64 W = 1; for (int i = 0; i < 9; i++) W *= wp[i];

    /* primes 29..PCHECK */
    int pr[400], np = 0;
    for (int q = 29; q <= PCHECK; q += 2) {
        int ok = 1; for (int d = 3; d * d <= q; d += 2) if (q % d == 0) { ok = 0; break; }
        if (ok) pr[np++] = q;
    }
    int ns = 0; while (ns < np && pr[ns] <= PSIEVE) ns++;   /* pr[0..ns) sieved */

    /* bit patterns for sieved primes: T[p][s] bit i set iff (s+i) mod p in C0 */
    u64 *T[64]; int step[64], winv[64];
    for (int a = 0; a < ns; a++) {
        int p = pr[a];
        winv[a] = (int)inv_mod((long)(W % p), p);
        char c0[256] = {0};
        for (int j = 0; j < L; j++) c0[(int)((p - (long)(off[j] % p) * winv[a] % p) % p)] = 1;
        T[a] = malloc(sizeof(u64) * p);
        for (int s = 0; s < p; s++) {
            u64 w = 0;
            for (int i = 0; i < 64; i++) if (c0[(s + i) % p]) w |= 1ULL << i;
            T[a][s] = w;
        }
        step[a] = 64 % p;
    }
    /* look-up tables for the checked primes: bad[n mod q] */
    static unsigned char bad[400][PCHECK + 1];
    for (int a = ns; a < np; a++)
        for (int j = 0; j < L; j++) bad[a][(pr[a] - (int)(off[j] % pr[a])) % pr[a]] = 1;

    /* admissible residues mod W */
    uint32_t *res = malloc(sizeof(uint32_t) * 30000000); u64 nr = 0;
    for (u64 r = 1; r < W; r += 2) {
        int good = 1;
        for (int i = 1; i < 9 && good; i++)
            for (int j = 0; j < L; j++) if ((r + off[j]) % wp[i] == 0) { good = 0; break; }
        if (good) res[nr++] = (uint32_t)r;
    }
    fprintf(stderr, "L=%d span=%llu residues=%llu sieve<=%d check<=%d\n", L,
            (unsigned long long)off[L - 1], (unsigned long long)nr, PSIEVE, PCHECK);

    static u64 acc[CH];
    u64 found = 0;
    for (u64 ri = 0; ri < nr; ri++) {
        u64 r = res[ri];
        u64 kmin = (lo <= r) ? 0 : (lo - r + W - 1) / W;
        u64 kmax = (hi <= r) ? 0 : (hi - r + W - 1) / W;      /* n = r + kW < hi */
        if (kmin >= kmax) continue;
        int d[64];
        for (int a = 0; a < ns; a++) { int p = pr[a]; d[a] = (int)((p - (long)(r % p) * winv[a] % p) % p); }
        for (u64 kc = kmin; kc < kmax; kc += (u64)CH * 64) {
            u64 left = kmax - kc;
            int nw = left >= (u64)CH * 64 ? CH : (int)((left + 63) / 64);
            memset(acc, 0, sizeof(u64) * nw);
            for (int a = 0; a < ns; a++) {
                int p = pr[a], st = step[a];
                int s = (int)((kc % p + p - d[a]) % p);
                const u64 *t = T[a];
                for (int w = 0; w < nw; w++) { acc[w] |= t[s]; s += st; if (s >= p) s -= p; }
            }
            for (int w = 0; w < nw; w++) {
                u64 m = ~acc[w];
                u64 kb = kc + 64ULL * w;
                if (kb + 64 > kmax) { u64 nb = kmax - kb; m &= (nb >= 64) ? ~0ULL : ((1ULL << nb) - 1); }
                while (m) {
                    int i = __builtin_ctzll(m); m &= m - 1;
                    u64 n = r + (kb + i) * W;
                    int good = 1;
                    for (int a = ns; a < np; a++) if (bad[a][n % pr[a]]) { good = 0; break; }
                    if (!good) continue;
                    for (int j = 0; j < L && good; j++) if (!fermat2(n + off[j])) good = 0;
                    if (!good) continue;
                    for (int j = 0; j < L && good; j++) if (!is_prime(n + off[j])) good = 0;
                    if (!good) continue;
                    for (int j = 0; j + 1 < L && good; j++)
                        for (u64 q = n + off[j] + 2; q < n + off[j + 1]; q += 2)
                            if (is_prime(q)) { good = 0; break; }
                    if (!good) continue;
                    printf("FOUND start %llu\n", (unsigned long long)n); fflush(stdout); found++;
                }
            }
        }
    }
    fprintf(stderr, "done found=%llu\n", (unsigned long long)found);
    return 0;
}
