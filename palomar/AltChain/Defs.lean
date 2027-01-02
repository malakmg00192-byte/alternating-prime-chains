module

@[expose] public section

/-!
# Definitions

These are the definitions stated in `Challenge.lean`, repeated word for word so that the proof
development can use them.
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

end AltChain
