module

public import AltChain

public section

/-!
# Proofs of the statements in `Challenge.lean`

The definitions come from `AltChain.Defs`, which repeats those of `Challenge.lean`.
-/

namespace AltChain

/-- **The congruence bound.** Let `q` be a prime that does not divide the gap sum `a + b`. Every
    `(a,b)`-chain whose terms all exceed `q` has at most `2q - 2` terms. -/
theorem length_le {a b L q : Nat} {P : Nat → Nat} (hq : IsPrime q) (hs : ¬ q ∣ a + b)
    (h : IsChain a b L P) (big : ∀ i, i < L → q < P i) : L ≤ 2 * q - 2 := by
  exact lemma1 hq hs h big

/-- **Thirteen or more terms.** If an `(a,b)`-chain has at least thirteen terms, all greater than
    `7`, then `210` divides `a + b`. -/
theorem gap_sum_dvd_210 {a b L : Nat} {P : Nat → Nat} (h : IsChain a b L P) (hL : 13 ≤ L)
    (big : ∀ i, i < L → 7 < P i) : 210 ∣ a + b := by
  exact dvd_210 h hL big

/-- **Gaps 14, 16.** There is a `(14,16)`-chain of twelve consecutive primes beginning at
    `23580457015733`, and no `(14,16)`-chain, wherever it begins, has more than twelve terms. -/
theorem longest_14_16 :
    (∃ P : Nat → Nat, P 0 = 23580457015733 ∧ IsChain 14 16 12 P) ∧
      ∀ (L : Nat) (P : Nat → Nat), IsChain 14 16 L P → L ≤ 12 := by
  exact ⟨⟨altSeq 23580457015733 14 16, by decide, chain_14_16⟩,
    fun _ _ h => length_le_twelve (by decide) (by decide) h⟩

/-- **Gaps 28, 2.** There is a `(28,2)`-chain of twelve consecutive primes beginning at
    `454018012006561`, and no `(28,2)`-chain, wherever it begins, has more than twelve terms. -/
theorem longest_28_2 :
    (∃ P : Nat → Nat, P 0 = 454018012006561 ∧ IsChain 28 2 12 P) ∧
      ∀ (L : Nat) (P : Nat → Nat), IsChain 28 2 L P → L ≤ 12 := by
  exact ⟨⟨altSeq 454018012006561 28 2, by decide, chain_28_2⟩,
    fun _ _ h => length_le_twelve (by decide) (by decide) h⟩

/-- **Gaps 28, 32.** There is a `(28,32)`-chain of twelve consecutive primes beginning at
    `56956518432275263`, and no `(28,32)`-chain, wherever it begins, has more than twelve
    terms. -/
theorem longest_28_32 :
    (∃ P : Nat → Nat, P 0 = 56956518432275263 ∧ IsChain 28 32 12 P) ∧
      ∀ (L : Nat) (P : Nat → Nat), IsChain 28 32 L P → L ≤ 12 := by
  exact ⟨⟨altSeq 56956518432275263 28 32, by decide, chain_28_32⟩,
    fun _ _ h => length_le_twelve (by decide) (by decide) h⟩

end AltChain
