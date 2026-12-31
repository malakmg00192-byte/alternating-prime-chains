"""
hl_estimate.py - Hardy-Littlewood estimate for alternating-gap prime chains.
Murtadha A. Sultan, 2026. ORCID 0009-0007-0350-4684.

Usage:  python3 hl_estimate.py FIRST_GAP OTHER_GAP L [X]
Prints the expected number of chains starting below X (default 1e14) and the
point where the expected count first reaches 1.

Model: density S(H) / (ln t)^L * prod_{m in M} (1 - S(H u {m}) / (S(H) ln t)),
H = offsets of the members, M = offsets of the odd numbers between them,
S = singular series over the primes below 40,000.
Requires: pip install numpy sympy
"""
import sys
import numpy as np
from sympy import primerange

P = np.array(list(primerange(3, 40000)), dtype=np.int64)


def chain_offsets(first, other, L):
    off, gaps = [0], (first, other)
    for i in range(L - 1):
        off.append(off[-1] + gaps[i % 2])
    return off


def model(off):
    H = np.array(off, dtype=np.int64)
    k = len(H)
    M = np.array([m for a, b in zip(off, off[1:]) for m in range(a + 2, b, 2)], dtype=np.int64)
    nu = np.empty(len(P))
    add = np.empty((len(M), len(P)))
    for j, p in enumerate(P):
        hr = np.unique(H % p)
        nu[j] = len(hr)
        add[:, j] = ~np.isin(M % p, hr)
    if np.any(nu >= P):
        raise SystemExit("pattern is not admissible")
    log_s = (k - 1) * np.log(2) + np.sum(np.log(1 - nu / P) - k * np.log(1 - 1 / P))
    nu2 = nu[None, :] + add
    blocked = np.any(nu2 >= P[None, :], axis=1)
    log_r = np.log(2) + np.sum(np.log(np.clip(1 - nu2 / P, 1e-300, None))
                               - np.log(1 - nu / P) - np.log(1 - 1 / P), axis=1)
    ratio = np.where(blocked, 0.0, np.exp(log_r))
    return k, log_s, ratio


def cumulative(mod, x_max, x_min=1e6, n=20000):
    k, log_s, ratio = mod
    u = np.linspace(np.log(x_min), np.log(x_max), n)          # u = ln t, dt = e^u du
    f = np.exp(log_s + u - k * np.log(u)
               + np.sum(np.log(np.clip(1 - ratio[:, None] / u[None, :], 1e-300, None)), axis=0))
    c = np.concatenate([[0.0], np.cumsum((f[1:] + f[:-1]) / 2 * np.diff(u))])
    return u, c


def main():
    first, other, L = map(int, sys.argv[1:4])
    X = float(sys.argv[4]) if len(sys.argv) > 4 else 1e14
    mod = model(chain_offsets(first, other, L))
    u, c = cumulative(mod, X)
    print(f"expected chains below {X:.3g}: {c[-1]:.3f}")
    u, c = cumulative(mod, 1e80)
    i = np.searchsorted(c, 1.0)
    print(f"expected first occurrence near {np.exp(u[i]):.3g}" if i < len(u) else "beyond 1e80")


if __name__ == "__main__":
    main()
