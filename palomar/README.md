# Consecutive primes with two alternating gaps: a Lean 4 formalization

An *(a,b)-chain* is a run of consecutive primes whose successive differences are `a, b, a, b, ...`,
beginning with `a`, where `a` and `b` are different. This directory is a Lean 4 project (core library
only, no Mathlib) that proves how long such a chain can be for three pairs of gaps.

Source: M. A. Sultan, *Twelve consecutive primes with alternating gaps 14 and 16*,
[hexagon:2701.01179v1](https://hexagonmath.org/2701.01179v1),
[doi:10.5281/zenodo.25886473](https://doi.org/10.5281/zenodo.25886473).

## What is proved

| Lean name | Statement |
| --- | --- |
| `AltChain.length_le` | If a prime `q` does not divide `a+b`, a chain whose terms all exceed `q` has at most `2q-2` terms. |
| `AltChain.gap_sum_dvd_210` | If a chain has at least 13 terms, all greater than 7, then 210 divides `a+b`. |
| `AltChain.longest_14_16` | A (14,16)-chain of twelve primes begins at 23580457015733, and no (14,16)-chain is longer. |
| `AltChain.longest_28_2` | A (28,2)-chain of twelve primes begins at 454018012006561, and no (28,2)-chain is longer. |
| `AltChain.longest_28_32` | A (28,32)-chain of twelve primes begins at 56956518432275263, and no (28,32)-chain is longer. |

In the last three statements the upper bound holds for every chain, wherever it begins.

**Not proved here.** The paper also says, from exhaustive computer searches, that these chains are the
first of their kind in certain ranges. That is not formalized, and no statement here says that a chain
is the smallest one.

## Why it may be of interest

Runs of consecutive primes with a prescribed pattern of gaps are studied in computational number
theory. The best known case is a single repeated gap, that is, consecutive primes in arithmetic
progression, where Dubner, Forbes, Lygeros, Mizony, Nelson and Zimmermann found ten. Two alternating
gaps are the next simplest pattern. Here the elementary upper bound given by residues modulo 7 is
attained, so the greatest length is known exactly for these three pairs. The existence half needs
twelve large primes in a row and a proof that nothing between them is prime.

The congruence argument is a standard one. Padrino used an argument of the same kind for chains of nine
primes, and Holt for one repeated gap.

## How the proof works

1. `AltChain/Bound.lean`: the terms in odd positions are `p, p+(a+b), p+2(a+b), ...`. If `q` does not
   divide `a+b`, the first `q` of them cover all residues modulo `q`, so one is a multiple of `q`. For
   `a >= 10` a chain cannot begin at 7 or below, because it would jump over the prime 11; so the size
   hypothesis can be dropped.
2. `AltChain/Pratt.lean`: the Lucas primality test. If `a` has order `n-1` modulo `n`, its powers are
   `n-1` different invertible residues, and a proper divisor of `n` would be one residue too many. A
   Boolean function checks a complete certificate.
3. `AltChain/Certificates.lean` (generated): certificates for the thirty-six terms and, recursively, for
   the primes dividing `n-1`; and a proper divisor of every other number inside the chains.
4. `AltChain/Build.lean`: assembles these facts into a chain.

The certificates are evaluated in the kernel (`decide +kernel`). `native_decide` is not used. The proofs
use only the axioms `propext`, `Quot.sound` and `Classical.choice`.

## Files and checking

`Challenge.lean` states the results, `Solution.lean` proves them, `comparator.json` lists them, and
`formalization.yaml` holds the metadata. With Lean 4.37.1:

```sh
lake build
./scripts/verify-comparator.sh      # needs bubblewrap
```

`python3 scripts/generate_certificates.py > AltChain/Certificates.lean` writes the certificates again
(needs SymPy).

## Authorship and AI use

Author and responsible maintainer: Murtadha A. Sultan
([ORCID 0009-0007-0350-4684](https://orcid.org/0009-0007-0350-4684)). The Lean source and the certificate
generator were written by Claude (Anthropic), an AI system, at the author's direction. No independent
human review of the Lean statements is documented. No other formalization of these results is known to
the author; a related one, for a single repeated gap, is listed in `formalization.yaml`.

License: CC BY 4.0, as for the whole repository.
