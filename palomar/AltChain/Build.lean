module

public import AltChain.Defs
public import AltChain.Pratt

public section

/-!
# Assembling a chain of twelve primes from checked data
-/

namespace AltChain

/-- The sequence `s, s+a, s+(a+b), s+(a+b)+a, ...`. -/
@[expose] def altSeq (s a b i : Nat) : Nat := s + i / 2 * (a + b) + i % 2 * a

/-- `ws` lists one proper divisor for each of `p+j, p+j+1, ...`. -/
@[expose] def gapCheck (p : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, w :: ws => Nat.ble 2 w && Nat.blt w (p + j) && Nat.beq ((p + j) % w) 0 && gapCheck p (j+1) ws

theorem gapCheck_sound {p : Nat} : ∀ (ws : List Nat) (j : Nat), gapCheck p j ws = true →
    ∀ m, p + j ≤ m → m < p + j + ws.length → ¬ IsPrime m := by
  intro ws
  induction ws with
  | nil => intro j _ m h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro j c m h1 h2
    simp only [gapCheck, Bool.and_eq_true] at c
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
    by_cases e : m = p + j
    · subst e
      exact not_prime (Nat.le_of_ble_eq_true c1) (Nat.le_of_ble_eq_true c2)
        (Nat.eq_of_beq_eq_true c3)
    · exact ih (j+1) c4 m (by omega) (by simp only [List.length_cons] at h2; omega)

/-- There is no prime strictly between `p` and `p'`. -/
theorem no_prime_between {p p' : Nat} (ws : List Nat) (hl : p' = p + 1 + ws.length)
    (c : gapCheck p 1 ws = true) : ∀ m, p < m → m < p' → ¬ IsPrime m :=
  fun m h1 h2 => gapCheck_sound ws 1 c m (by omega) (by omega)

/-- `altSeq s a b` is a chain as soon as its terms are prime and its gaps contain no prime. -/
theorem chain_of {s a b L : Nat} (ne : a ≠ b) (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ i, i < L → IsPrime (altSeq s a b i))
    (hc : ∀ i, i + 1 < L → ∀ m, altSeq s a b i < m → m < altSeq s a b (i+1) → ¬ IsPrime m) :
    IsChain a b L (altSeq s a b) := by
  have g : ∀ i, altSeq s a b (i+1) = altSeq s a b i + (if i % 2 = 0 then a else b) := by
    intro i
    unfold altSeq
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [ite_eq_left h, show (i+1)/2 = i/2 by omega, show (i+1)%2 = 1 by omega, h]; omega
    · rw [ite_eq_right (by omega), show (i+1)/2 = i/2 + 1 by omega, show (i+1)%2 = 0 by omega, h,
        Nat.add_mul]
      omega
  exact ⟨ne, hp, fun i _ => by rw [g i]; split <;> omega, hc, fun i _ => g i⟩

end AltChain
