module

@[expose] public section

/-!
# Consecutive primes with alternating gaps: twelve terms, and why not thirteen

An `(a,b)`-chain of length `L` is a run of `L` consecutive primes whose successive differences
are `a, b, a, b, ...`, beginning with `a`, where `a ≠ b`.

The statements below say:

* `length_le`: a prime `q` that does not divide `a + b` bounds the length by `2q - 2`, as long as
  all terms exceed `q`. With `q = 7`, no chain of primes greater than `7` has thirteen terms
  unless `7` divides `a + b`.
* `gap_sum_dvd_210`: a chain of thirteen or more primes greater than `7` needs `210 ∣ a + b`.
* `longest_14_16`, `longest_28_2`, `longest_28_32`: for these three pairs of gaps the bound
  twelve is attained by an explicit chain, so the greatest length of a chain is exactly twelve.
  Here the upper bound has no size hypothesis.

The source is M. A. Sultan, *Twelve consecutive primes with alternating gaps 14 and 16*
(hexagon:2701.01179v1). The paper also claims, from exhaustive computer searches, that the three
chains are the first of their kind in stated ranges. Those claims are not formalized here, and
nothing below says that an explicit chain is the smallest one.

Everything is stated with Lean's core library only. `IsPrime` is the usual definition of a prime
natural number, and `IsChain` is the definition of a chain given above.
-/

namespace AltChain

/-- `n` is prime: `n ≥ 2` and its only divisors are `1` and `n`. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ m, m ∣ n → m = 1 ∨ m = n

/-- `P 0 < P 1 < ... < P (L-1)` are consecutive primes whose successive differences are
    `a, b, a, b, ...`, beginning with `a`, where `a ≠ b`. Only the values `P i` with `i < L`
    matter. -/
structure IsChain (a b L : Nat) (P : Nat → Nat) : Prop where
  /-- The two gaps are different. -/
  ne : a ≠ b
  /-- Every term is prime. -/
  prime : ∀ i, i < L → IsPrime (P i)
  /-- The terms increase. -/
  lt : ∀ i, i + 1 < L → P i < P (i + 1)
  /-- There is no prime strictly between two neighbouring terms. -/
  consecutive : ∀ i, i + 1 < L → ∀ m, P i < m → m < P (i + 1) → ¬ IsPrime m
  /-- The differences alternate `a, b, a, b, ...`. -/
  gap : ∀ i, i + 1 < L → P (i + 1) = P i + (if i % 2 = 0 then a else b)

/-- **The congruence bound.** Let `q` be a prime that does not divide the gap sum `a + b`. Every
    `(a,b)`-chain whose terms all exceed `q` has at most `2q - 2` terms. -/
theorem length_le {a b L q : Nat} {P : Nat → Nat} (hq : IsPrime q) (hs : ¬ q ∣ a + b)
    (h : IsChain a b L P) (big : ∀ i, i < L → q < P i) : L ≤ 2 * q - 2 := by
  sorry

/-- **Thirteen or more terms.** If an `(a,b)`-chain has at least thirteen terms, all greater than
    `7`, then `210` divides `a + b`. -/
theorem gap_sum_dvd_210 {a b L : Nat} {P : Nat → Nat} (h : IsChain a b L P) (hL : 13 ≤ L)
    (big : ∀ i, i < L → 7 < P i) : 210 ∣ a + b := by
  sorry

/-- **Gaps 14, 16.** There is a `(14,16)`-chain of twelve consecutive primes beginning at
    `23580457015733`, and no `(14,16)`-chain, wherever it begins, has more than twelve terms. -/
theorem longest_14_16 :
    (∃ P : Nat → Nat, P 0 = 23580457015733 ∧ IsChain 14 16 12 P) ∧
      ∀ (L : Nat) (P : Nat → Nat), IsChain 14 16 L P → L ≤ 12 := by
  sorry

/-- **Gaps 28, 2.** There is a `(28,2)`-chain of twelve consecutive primes beginning at
    `454018012006561`, and no `(28,2)`-chain, wherever it begins, has more than twelve terms. -/
theorem longest_28_2 :
    (∃ P : Nat → Nat, P 0 = 454018012006561 ∧ IsChain 28 2 12 P) ∧
      ∀ (L : Nat) (P : Nat → Nat), IsChain 28 2 L P → L ≤ 12 := by
  sorry

/-- **Gaps 28, 32.** There is a `(28,32)`-chain of twelve consecutive primes beginning at
    `56956518432275263`, and no `(28,32)`-chain, wherever it begins, has more than twelve
    terms. -/
theorem longest_28_32 :
    (∃ P : Nat → Nat, P 0 = 56956518432275263 ∧ IsChain 28 32 12 P) ∧
      ∀ (L : Nat) (P : Nat → Nat), IsChain 28 32 L P → L ≤ 12 := by
  sorry

end AltChain
