"""
verify_chains.py - independent check of alternating-gap prime chains.
Murtadha A. Sultan, 2026. ORCID 0009-0007-0350-4684.

Usage:  python3 verify_chains.py A B n1 [n2 ...]
For each start n (any member of a chain with gaps A and B) the script
  * walks back and forward prime by prime to the full (maximal) chain,
  * proves each member prime with GMP's Baillie-PSW test (exact below 2^64),
  * gives a prime factor of every odd number between consecutive members,
  * prints the gaps before and after the chain.
Requires: pip install gmpy2 sympy
"""
import sys
import gmpy2
from sympy import factorint


def smallest_factor(m):
    for p in range(3, 10**4, 2):
        if m % p == 0:
            return p
    return min(factorint(m))


def full_chain(n, a, b):
    n = gmpy2.mpz(n)
    while True:                          # walk back to the first member
        prv = gmpy2.prev_prime(n)
        g_in, g_out = int(n - prv), int(gmpy2.next_prime(n) - n)
        if g_in in (a, b) and g_out in (a, b) and g_in != g_out:
            n = prv
        else:
            break
    chain = [n]
    while True:                          # walk forward to the last member
        nxt = gmpy2.next_prime(chain[-1])
        g = int(nxt - chain[-1])
        prev_g = int(chain[-1] - chain[-2]) if len(chain) > 1 else None
        if g in (a, b) and g != prev_g:
            chain.append(nxt)
        else:
            break
    return chain


def main():
    a, b = int(sys.argv[1]), int(sys.argv[2])
    print("first_prime,length,first_gap,gap_before,gap_after,members_prime,interior_composites")
    for s in sys.argv[3:]:
        c = full_chain(int(s), a, b)
        assert c[-1] < 2**64
        members_prime = all(gmpy2.is_prime(x) for x in c)
        interior = 0
        for x, y in zip(c, c[1:]):
            for m in range(int(x) + 2, int(y), 2):
                f = smallest_factor(m)
                assert 1 < f < m and m % f == 0
                interior += 1
        before = int(c[0] - gmpy2.prev_prime(c[0]))
        after = int(gmpy2.next_prime(c[-1]) - c[-1])
        print(f"{int(c[0])},{len(c)},{int(c[1]-c[0])},{before},{after},{members_prime},{interior}")


if __name__ == "__main__":
    main()
