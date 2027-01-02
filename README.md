# Twelve Consecutive Primes with Alternating Gaps 14 and 16

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25607987.svg)](https://doi.org/10.5281/zenodo.25607987)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

Paper, code and data by Murtadha A. Sultan, independent researcher, Baghdad, Iraq
([ORCID 0009-0007-0350-4684](https://orcid.org/0009-0007-0350-4684)).

Read the paper: [Sultan_2026_Alternating_Prime_Chains.pdf](Sultan_2026_Alternating_Prime_Chains.pdf) (version 1.6, 2 January 2027). Also on Hexagon: [hexagon:2701.01179v1](https://hexagonmath.org/2701.01179v1)

An (a, b)-chain is a run of consecutive primes whose gaps alternate a, b, a, b, and so on, beginning with a.

## Main results

| Result | First prime | Gaps |
| --- | --- | --- |
| First chain of 12 primes among all gap sums up to 90 | 23,580,457,015,733 | 14, 16 |
| Only (28, 2)-chain of 12 primes below 10^15 | 454,018,012,006,561 | 28, 2 |
| Smallest chain of 12 primes with gap sum 60 | 56,956,518,432,275,263 | 28, 32 |
| First chain of 11 primes among all gap sums up to 180 | 757,127,791,037 | 14, 16 |

- A chain of 13 or more primes requires a gap sum divisible by 210, so 12 is the greatest possible length for gaps 14 and 16.
- A heuristic estimate places the first chain of 13 primes near 3 x 10^24.

The search ranges behind each statement are in Table 2 of the paper.

The first chain of twelve:

    23580457015733  23580457015747  23580457015763  23580457015777
    23580457015793  23580457015807  23580457015823  23580457015837
    23580457015853  23580457015867  23580457015883  23580457015897

## Files

| File | What it does |
| --- | --- |
| `alt_chain_search.c` | Pattern search for chains of L consecutive primes with alternating gaps A, B |
| `alt_chain_sieve.c` | Faster search (bit-pattern sieve) with the same tests; used for gap sum 60 |
| `full_sieve_scan.c` | Full sieve below 2 x 10^9; longest alternating chain for every gap pair up to 40 |
| `verify_chains.py` | Independent check: full chain, primality, and a factor of every odd number in between |
| `hl_estimate.py` | Hardy-Littlewood estimate of expected counts and first occurrences |
| `AltChain.lean` | Lean 4 proofs of the congruence bound |
| [`palomar/`](palomar/) | Lean 4 project that also proves the three chains of twelve primes, prepared for the Palomar registry |
| `chains.csv` | The 55 verified chains of 9 or more primes reported in the paper |
| `search_log_L12_gap_sum_60.txt` | Log of the searches for 12-prime chains with gap sum 60 |
| `Sultan_2026_Alternating_Prime_Chains.tex` | LaTeX source of the paper |

Columns of `chains.csv`: `first_prime`, `length`, `first_gap`, `gap_before`, `gap_after`,
`members_prime` (Baillie-PSW test, exact below 2^64) and `interior_composites`
(the number of odd numbers between the members, each given a prime factor).

## Reproduce the results

Requirements: GCC, and Python 3 with `pip install gmpy2 sympy numpy`.

Each search below takes a few seconds:

```sh
gcc -O3 -march=native alt_chain_search.c -o alt_chain_search
./alt_chain_search 12 0 14 16 23580000000000 23590000000000
./alt_chain_search 12 0 28 2 454000000000000 455000000000000

gcc -O3 -march=native alt_chain_sieve.c -o alt_chain_sieve
./alt_chain_sieve 12 0 28 32 56956518000000000 56956519000000000
```

Independent verification:

```sh
python3 verify_chains.py 14 16 23580457015733
python3 verify_chains.py 28 2 454018012006561
python3 verify_chains.py 28 32 56956518432275263
```

Heuristic estimate:

```sh
python3 hl_estimate.py 14 16 12 1e14
```

Formal proofs (Lean 4.37.1, no Mathlib needed):

```sh
lean AltChain.lean
cd palomar && lake build
```

## How to cite

> Sultan, M. A. (2027). *Twelve Consecutive Primes with Alternating Gaps 14 and 16* (Version 1.6). Zenodo. https://doi.org/10.5281/zenodo.25886473

The DOI [10.5281/zenodo.25607987](https://doi.org/10.5281/zenodo.25607987) always leads to the latest version.

## Use of AI tools

The programs and the Lean proofs were written, the searches were run, and the text was drafted, with the assistance
of an AI system (Claude, Anthropic). The author directed the work and takes responsibility for its content.

## License

[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE), the same as the Zenodo record.
