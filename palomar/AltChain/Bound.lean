module

public import AltChain.Defs

public section

/-!
# The congruence bound

If a prime `q` does not divide `a + b`, the first `q` terms in odd positions of an `(a,b)`-chain
run through all residues modulo `q`, so one of them is a multiple of `q`.
-/

namespace AltChain

/-- Bezout's identity. -/
theorem bezout (a b : Nat) :
    ∃ x y : Int, (a : Int) * x + (b : Int) * y = (Nat.gcd a b : Nat) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, e⟩ := ih
    refine ⟨y - ((n / m : Nat) : Int) * x, x, ?_⟩
    rw [Nat.gcd_rec m n, ← e]
    have h : (n : Int) = (m : Int) * ((n / m : Nat) : Int) + ((n % m : Nat) : Int) := by
      exact_mod_cast (Nat.div_add_mod n m).symm
    generalize ((n / m : Nat) : Int) = d at *
    generalize ((n % m : Nat) : Int) = r at *
    rw [h]
    grind

/-- If the prime `q` does not divide `s`, then one of
    `c, c + s, ..., c + (q-1)s` is divisible by `q`. -/
theorem exists_dvd {q s : Nat} (c : Nat) (hq : IsPrime q) (hs : ¬ q ∣ s) :
    ∃ k, k < q ∧ q ∣ c + k * s := by
  have hg : Nat.gcd s q = 1 := by
    rcases hq.2 _ (Nat.gcd_dvd_right s q) with h | h
    · exact h
    · exact absurd (h ▸ Nat.gcd_dvd_left s q) hs
  obtain ⟨x, y, e⟩ := bezout s q
  rw [hg] at e
  have hq0 : (0 : Int) < q := by have := hq.1; omega
  have h0 := Int.emod_nonneg (-(c : Int) * x) (Int.ne_of_gt hq0)
  have h1 := Int.emod_lt_of_pos (-(c : Int) * x) hq0
  have h2 := Int.mul_ediv_add_emod (-(c : Int) * x) q
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h0
  rw [hk] at h1 h2
  refine ⟨k, by exact_mod_cast h1, ?_⟩
  have : (q : Int) ∣ ((c + k * s : Nat) : Int) := by
    refine ⟨c * y - (-(c : Int) * x / q) * s, ?_⟩
    push_cast
    generalize -(c : Int) * x / q = t at *
    grind
  exact_mod_cast this

/-- The terms in odd positions are `P 0 + k (a + b)`. -/
theorem even_index {a b L : Nat} {P : Nat → Nat} (h : IsChain a b L P) :
    ∀ k, 2 * k < L → P (2 * k) = P 0 + k * (a + b) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have e0 := ih (by omega)
    have e1 := h.gap (2 * k) (by omega)
    have e2 := h.gap (2 * k + 1) (by omega)
    rw [ite_eq_left (by omega)] at e1
    rw [ite_eq_right (by omega)] at e2
    have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [this, e2, e1, e0, Nat.add_mul]
    omega

/-- **Lemma 1.** If the prime `q` does not divide the gap sum `a + b`, every
    `(a,b)`-chain whose terms all exceed `q` has length at most `2q - 2`. -/
theorem lemma1 {a b L q : Nat} {P : Nat → Nat} (hq : IsPrime q)
    (hs : ¬ q ∣ a + b) (h : IsChain a b L P) (big : ∀ i, i < L → q < P i) :
    L ≤ 2 * q - 2 := by
  apply Classical.byContradiction
  intro hL
  obtain ⟨k, hk, hd⟩ := exists_dvd (P 0) hq hs
  have hkL : 2 * k < L := by omega
  rw [← even_index h k hkL] at hd
  have := big _ hkL
  have := hq.1
  rcases (h.prime _ hkL).2 q hd with h1 | h1 <;> omega

theorem prime2 : IsPrime 2 := ⟨by omega, fun m h => by
  have := Nat.le_of_dvd (by omega) h
  match m with | 0 | 1 | 2 => omega⟩
theorem prime3 : IsPrime 3 := ⟨by omega, fun m h => by
  have := Nat.le_of_dvd (by omega) h
  match m with | 0 | 1 | 2 | 3 => omega⟩
theorem prime5 : IsPrime 5 := ⟨by omega, fun m h => by
  have := Nat.le_of_dvd (by omega) h
  match m with | 0 | 1 | 2 | 3 | 4 | 5 => omega⟩
theorem prime7 : IsPrime 7 := ⟨by omega, fun m h => by
  have := Nat.le_of_dvd (by omega) h
  match m with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega⟩
theorem prime11 : IsPrime 11 := ⟨by omega, fun m h => by
  have := Nat.le_of_dvd (by omega) h
  match m with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega⟩

/-- **Corollary 2, case L ≥ 13.** A chain of thirteen or more primes, all
    exceeding 7, has gap sum divisible by 210. -/
theorem dvd_210 {a b L : Nat} {P : Nat → Nat} (h : IsChain a b L P)
    (hL : 13 ≤ L) (big : ∀ i, i < L → 7 < P i) : 210 ∣ a + b := by
  have key : ∀ q, IsPrime q → q ≤ 7 → q ∣ a + b := fun q hq hq7 =>
    Classical.byContradiction fun hs => by
      have := lemma1 hq hs h (fun i hi => Nat.lt_of_le_of_lt hq7 (big i hi))
      omega
  have h2 := key 2 prime2 (by omega)
  have h3 := key 3 prime3 (by omega)
  have h5 := key 5 prime5 (by omega)
  have h7 := key 7 prime7 (by omega)
  omega

/-- The terms of a chain are at least its first term. -/
theorem first_le {a b L : Nat} {P : Nat → Nat} (h : IsChain a b L P) :
    ∀ i, i < L → P 0 ≤ P i := by
  intro i
  induction i with
  | zero => intro _; exact Nat.le_refl _
  | succ i ih => intro hi; have := ih (by omega); have := h.lt i hi; omega

/-- **At most twelve terms.** If `a ≥ 10` and `7` does not divide `a + b`, no `(a,b)`-chain has
    more than twelve terms. No size hypothesis on the primes is needed: a chain starting at `7`
    or below would jump over the prime `11`. -/
theorem length_le_twelve {a b L : Nat} {P : Nat → Nat} (ha : 10 ≤ a) (hs : ¬ 7 ∣ a + b)
    (h : IsChain a b L P) : L ≤ 12 := by
  apply Classical.byContradiction
  intro hL
  have h7 : 7 < P 0 := Classical.byContradiction fun hsmall => by
    have g := h.gap 0 (by omega)
    rw [ite_eq_left (by omega)] at g
    have := (h.prime 0 (by omega)).1
    exact h.consecutive 0 (by omega) 11 (by omega) (by omega) prime11
  have := lemma1 prime7 hs h
    (fun i hi => Nat.lt_of_lt_of_le h7 (first_le h i hi))
  omega

end AltChain
