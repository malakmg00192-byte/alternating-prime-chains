/*
 * alt_chain_search.c
 * Search for chains of L consecutive primes whose gaps alternate A, B, A, B, ...
 * Murtadha A. Sultan, 2026. ORCID 0009-0007-0350-4684.
 *
 * Build:  gcc -O3 -march=native alt_chain_search.c -o alt_chain_search
 * Usage:  ./alt_chain_search L ORDER A B LO HI
 *           L      chain length (number of primes)
 *           ORDER  0 = first gap is A, 1 = first gap is B
 *           A, B   the two even gaps
 *           LO,HI  search first primes n with LO <= n < HI
 * Output: one line "FOUND start n" per n such that n + h_0, ..., n + h_{L-1}
 *         are consecutive primes with the alternating gaps. A longer chain
 *         produces several overlapping hits; extend each hit to its full length
 *         with verify_chains.py.
 *
 * Method:
 *  1. n is restricted to residues mod W = 2*3*5*7*11*13*17*19*23 for which no
 *     n + h_j is divisible by a prime <= 23.
 *  2. Candidates with some n + h_j divisible by one of the next 300 primes are
 *     rejected through lookup tables.
 *  3. Every n + h_j is tested with Miller-Rabin using the first 12 primes as
 *     bases (deterministic for n < 3.18e23, so for every 64-bit n).
 *  4. Every odd number strictly between consecutive members must be composite.
 * Valid for n above about 2000 (smaller n are covered by full_sieve_scan.c).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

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

int main(int argc, char **argv) {
    if (argc != 7) { fprintf(stderr, "usage: %s L ORDER A B LO HI\n", argv[0]); return 1; }
    int L = atoi(argv[1]), order = atoi(argv[2]), A = atoi(argv[3]), B = atoi(argv[4]);
    u64 lo = strtoull(argv[5], 0, 10), hi = strtoull(argv[6], 0, 10);
    if (L < 2 || L > 60) { fprintf(stderr, "L must be 2..60\n"); return 1; }

    /* offsets of the chain members */
    u64 off[64]; off[0] = 0;
    for (int i = 1; i < L; i++) {
        int first_gap = ((i - 1) % 2 == 0);          /* gaps 1,3,5,... are the first gap */
        off[i] = off[i - 1] + ((first_gap == (order == 0)) ? A : B);
    }

    /* wheel of primes up to 23 */
    const int wp[] = {2,3,5,7,11,13,17,19,23};
    u64 W = 1; for (int i = 0; i < 9; i++) W *= wp[i];

    /* next 300 primes, and for each the residues of n that make some member divisible */
    int sp[300], ns = 0;
    for (int q = 29; ns < 300; q += 2) {
        int pr = 1; for (int d = 3; d * d <= q; d += 2) if (q % d == 0) { pr = 0; break; }
        if (pr) sp[ns++] = q;
    }
    static unsigned char bad[300][2100];
    for (int i = 0; i < ns; i++)
        for (int j = 0; j < L; j++) bad[i][(sp[i] - (int)(off[j] % sp[i])) % sp[i]] = 1;

    /* admissible residues mod W */
    uint32_t *res = malloc(sizeof(uint32_t) * 30000000); u64 nr = 0;
    for (u64 r = 1; r < W; r += 2) {
        int good = 1;
        for (int i = 1; i < 9 && good; i++)
            for (int j = 0; j < L; j++) if ((r + off[j]) % wp[i] == 0) { good = 0; break; }
        if (good) res[nr++] = (uint32_t)r;
    }
    fprintf(stderr, "L=%d span=%llu residues=%llu\n", L, (unsigned long long)off[L - 1], (unsigned long long)nr);

    u64 found = 0;
    for (u64 base = lo / W * W; base < hi; base += W) {
        for (u64 k = 0; k < nr; k++) {
            u64 n = base + res[k];
            if (n < lo || n >= hi) continue;
            int good = 1;
            for (int i = 0; i < ns; i++) {
                if (n <= (u64)sp[i] + off[L - 1]) break;
                if (bad[i][n % sp[i]]) { good = 0; break; }
            }
            if (!good) continue;
            for (int j = 0; j < L && good; j++) if (!is_prime(n + off[j])) good = 0;
            if (!good) continue;
            for (int j = 0; j + 1 < L && good; j++)
                for (u64 m = n + off[j] + 2; m < n + off[j + 1]; m += 2)
                    if (is_prime(m)) { good = 0; break; }
            if (!good) continue;
            printf("FOUND start %llu\n", (unsigned long long)n); fflush(stdout); found++;
        }
    }
    fprintf(stderr, "done found=%llu\n", (unsigned long long)found);
    return 0;
}
