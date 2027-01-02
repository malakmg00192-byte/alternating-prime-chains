module

public import AltChain.Defs

public section

/-!
# Primality certificates (Lucas test), core Lean only

`lucas` : if `a ^ (n-1) ≡ 1 (mod n)`, the list `ps` consists of primes with product `n - 1`,
and `a ^ ((n-1)/p) ≢ 1 (mod n)` for every `p` in `ps`, then `n` is prime.

The proof is self-contained. The order of `a` modulo `n` is `n - 1`, so the powers of `a` are
`n - 1` different residues, all invertible; a nontrivial divisor of `n` would be one residue
too many.
-/

namespace AltChain

/-- Pigeonhole: an injective map from `{0..k-1}` to `{0..m-1}` forces `k ≤ m`. -/
theorem pigeonhole : ∀ (m k : Nat) (g : Nat → Nat), (∀ i, i < k → g i < m) →
    (∀ i j, i < k → j < k → g i = g j → i = j) → k ≤ m := by
  intro m
  induction m with
  | zero =>
    intro k g hg _
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · exact absurd (hg 0 h) (by omega)
  | succ m ih =>
    intro k g hg hi
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    by_cases c : ∃ t, t < k ∧ g t = m
    · obtain ⟨t, ht, et⟩ := c
      -- drop `t`, moving the last index into its place
      have key : k - 1 ≤ m := by
        apply ih (k-1) (fun i => if i = t then g (k-1) else g i)
        · intro i hik
          show (if i = t then g (k-1) else g i) < m
          by_cases c1 : i = t
          · rw [ite_eq_left c1]
            have h1 := hg (k-1) (by omega)
            have h2 : g (k-1) ≠ m := fun e => by
              have := hi (k-1) t (by omega) ht (by rw [e, et]); omega
            omega
          · rw [ite_eq_right c1]
            have h1 := hg i (by omega)
            have h2 : g i ≠ m := fun e => c1 (hi i t (by omega) ht (by rw [e, et]))
            omega
        · intro i j hik hjk e
          have e : (if i = t then g (k-1) else g i) = (if j = t then g (k-1) else g j) := e
          by_cases c1 : i = t <;> by_cases c2 : j = t
          · omega
          · rw [ite_eq_left c1, ite_eq_right c2] at e
            have := hi (k-1) j (by omega) (by omega) e; omega
          · rw [ite_eq_right c1, ite_eq_left c2] at e
            have := hi i (k-1) (by omega) (by omega) e; omega
          · rw [ite_eq_right c1, ite_eq_right c2] at e
            exact hi i j (by omega) (by omega) e
      omega
    · have : k ≤ m := ih k g (fun i hik => by
        have h1 := hg i hik
        have h2 : g i ≠ m := fun e => c ⟨i, hik, e⟩
        omega) hi
      omega

/-- Euclid's lemma. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with g | g
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left g h)
  · exact Or.inl (g ▸ Nat.gcd_dvd_right p a)

/-- Product of a list. -/
@[expose] def prod : List Nat → Nat
  | [] => 1
  | p :: l => p * prod l

/-- If a product of primes equals `d * k` with `k ≠ 1`, one of the primes divides `k`. -/
theorem exists_factor : ∀ (ps : List Nat) (d k : Nat), (∀ p, p ∈ ps → IsPrime p) →
    prod ps = d * k → k ≠ 1 → ∃ p, p ∈ ps ∧ p ∣ k := by
  intro ps
  induction ps with
  | nil =>
    intro d k _ h hk
    exact absurd (Nat.eq_one_of_mul_eq_one_left h.symm) hk
  | cons p l ih =>
    intro d k hp h hk
    have pp := hp p (by simp)
    have h' : p * prod l = d * k := h
    rcases pp.dvd_mul (a := d) (b := k) ⟨prod l, h'.symm⟩ with c | c
    · obtain ⟨d', rfl⟩ := c
      have h2 : prod l = d' * k := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < p by have := pp.1; omega)
        rw [h', Nat.mul_assoc]
      obtain ⟨q, hq, hd⟩ := ih d' k (fun q hq => hp q (by simp [hq])) h2 hk
      exact ⟨q, by simp [hq], hd⟩
    · exact ⟨p, by simp, c⟩

theorem pow_mod_one {a n k : Nat} (hn : 2 ≤ n) (h : a^k % n = 1) (t : Nat) : a^(k*t) % n = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow]
  exact Nat.mod_eq_of_lt hn

theorem pow_mod_add {a n k : Nat} (h : a^k % n = 1) (r : Nat) : a^(k+r) % n = a^r % n := by
  rw [Nat.pow_add, Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod]

/-- A least positive exponent exists. -/
theorem exists_least (q : Nat → Prop) : ∀ N, q N → ∃ d, q d ∧ d ≤ N ∧ ∀ e, e < d → ¬ q e := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    by_cases c : ∃ e, e < N ∧ q e
    · obtain ⟨e, he, qe⟩ := c
      obtain ⟨d, h1, h2, h3⟩ := ih e he qe
      exact ⟨d, h1, by omega, h3⟩
    · exact ⟨N, hN, Nat.le_refl _, fun e he qe => c ⟨e, he, qe⟩⟩

/-- Cancelling a power of `a` modulo `n`, when `a ^ N ≡ 1`. -/
theorem pow_cancel {a n N i j : Nat} (hN : a^N % n = 1) (hj : j ≤ N)
    (h : a^i % n = a^j % n) : a^(N - j + i) % n = 1 := by
  rw [Nat.pow_add, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.pow_add,
    show N - j + j = N by omega]
  exact hN

/-- **Lucas test.** -/
theorem lucas {n : Nat} (a : Nat) (ps : List Nat) (hn : 2 ≤ n) (hps : ∀ p, p ∈ ps → IsPrime p)
    (hprod : prod ps = n - 1) (h1 : a^(n-1) % n = 1)
    (h2 : ∀ p, p ∈ ps → a^((n-1)/p) % n ≠ 1) : IsPrime n := by
  -- the order of `a` is `n - 1`
  have hord : ∀ e, 0 < e → e < n - 1 → a^e % n ≠ 1 := by
    obtain ⟨d, ⟨d0, hd⟩, dle, dmin⟩ :=
      exists_least (fun e => 0 < e ∧ a^e % n = 1) (n-1) ⟨by omega, h1⟩
    have dd : d ∣ n - 1 := by
      have e : n - 1 = d * ((n-1)/d) + (n-1) % d := (Nat.div_add_mod _ _).symm
      have hr : a^((n-1) % d) % n = 1 := by
        have := pow_mod_add (pow_mod_one hn hd ((n-1)/d)) ((n-1) % d)
        rw [← e, h1] at this
        exact this.symm
      rcases Nat.eq_zero_or_pos ((n-1) % d) with c | c
      · exact Nat.dvd_of_mod_eq_zero c
      · exact absurd ⟨c, hr⟩ (dmin _ (Nat.mod_lt _ d0))
    obtain ⟨k, hk⟩ := dd
    have k1 : k = 1 := Classical.byContradiction fun hk1 => by
      obtain ⟨p, pm, t, ht⟩ := exists_factor ps d k hps (by rw [hprod, hk]) hk1
      have p0 : 0 < p := by have := (hps p pm).1; omega
      apply h2 p pm
      have : (n-1)/p = d * t := by
        rw [hk, ht, Nat.mul_left_comm]
        exact Nat.mul_div_cancel_left _ p0
      rw [this]
      exact pow_mod_one hn hd t
    subst k1
    intro e e0 elt he
    exact dmin e (by omega) ⟨e0, he⟩
  refine ⟨hn, fun m hm => ?_⟩
  apply Classical.byContradiction
  intro hc
  have hmle : m ≤ n := Nat.le_of_dvd (by omega) hm
  have m0 : 0 < m := Nat.pos_of_dvd_of_pos hm (by omega)
  have m1 : m ≠ 1 := fun h => hc (Or.inl h)
  have mn : m ≠ n := fun h => hc (Or.inr h)
  -- no power of `a` is divisible by `m` modulo `n`
  have nodiv : ∀ i, i ≤ n-1 → ¬ m ∣ a^i % n := by
    intro i hi hd
    have h3 : m ∣ a^i := (Nat.dvd_mod_iff hm).1 hd
    have h4 : m ∣ a^(n-1) := by
      rw [show n-1 = i + (n-1-i) by omega, Nat.pow_add]
      exact Nat.dvd_trans h3 (Nat.dvd_mul_right _ _)
    have h5 : m ∣ a^(n-1) % n := (Nat.dvd_mod_iff hm).2 h4
    rw [h1] at h5
    exact m1 (Nat.dvd_one.1 h5)
  have inj : ∀ i j, i < j → j < n-1 → a^i % n ≠ a^j % n := by
    intro i j hij hj h
    exact hord (n-1-j+i) (by omega) (by omega) (pow_cancel h1 (by omega) h)
  have big : n + 1 ≤ n := by
    apply pigeonhole n (n+1)
      (fun i => if i < n-1 then a^i % n else if i = n-1 then 0 else m)
    · intro i _
      show (if i < n-1 then a^i % n else if i = n-1 then 0 else m) < n
      split
      · exact Nat.mod_lt _ (by omega)
      · split <;> omega
    · intro i j hi hj e
      have e : (if i < n-1 then a^i % n else if i = n-1 then 0 else m)
        = (if j < n-1 then a^j % n else if j = n-1 then 0 else m) := e
      have z : ∀ i, i < n-1 → a^i % n ≠ 0 := fun i hi h =>
        nodiv i (by omega) (by rw [h]; exact Nat.dvd_zero m)
      have w : ∀ i, i < n-1 → a^i % n ≠ m := fun i hi h =>
        nodiv i (by omega) (by rw [h]; exact Nat.dvd_refl m)
      by_cases c1 : i < n-1 <;> by_cases c2 : j < n-1
      · rw [ite_eq_left c1, ite_eq_left c2] at e
        rcases Nat.lt_trichotomy i j with l | l | l
        · exact absurd e (inj i j l c2)
        · exact l
        · exact absurd e.symm (inj j i l c1)
      · rw [ite_eq_left c1, ite_eq_right c2] at e
        split at e
        · exact absurd e (z i c1)
        · exact absurd e (w i c1)
      · rw [ite_eq_right c1, ite_eq_left c2] at e
        split at e
        · exact absurd e.symm (z j c2)
        · exact absurd e.symm (w j c2)
      · rw [ite_eq_right c1, ite_eq_right c2] at e
        split at e <;> split at e <;> omega
  omega

/-! ## Checking a modular power step by step -/

/-- Square-and-multiply check. `l` lists, from the top binary digit of the exponent down, the
    digit and the residue reached; `e`, `r` are the exponent and residue so far. -/
@[expose] def powCheck (n a E R : Nat) : List (Bool × Nat) → Nat → Nat → Bool
  | [], e, r => Nat.beq e E && Nat.beq r R
  | (true, x) :: l, e, r => Nat.beq (r * r * a % n) x && powCheck n a E R l (2*e+1) x
  | (false, x) :: l, e, r => Nat.beq (r * r % n) x && powCheck n a E R l (2*e) x

theorem powCheck_sound {n a E R : Nat} : ∀ (l : List (Bool × Nat)) (e r : Nat),
    a^e % n = r → powCheck n a E R l e r = true → a^E % n = R := by
  intro l
  induction l with
  | nil =>
    intro e r h c
    simp only [powCheck, Bool.and_eq_true] at c
    rw [← Nat.eq_of_beq_eq_true c.1, ← Nat.eq_of_beq_eq_true c.2]; exact h
  | cons s l ih =>
    intro e r h c
    obtain ⟨b, x⟩ := s
    cases b with
    | true =>
      simp only [powCheck, Bool.and_eq_true] at c
      refine ih _ _ ?_ c.2
      rw [← Nat.eq_of_beq_eq_true c.1, ← h, Nat.pow_succ, Nat.two_mul, Nat.pow_add,
        Nat.mul_mod, Nat.mul_mod (a^e) (a^e), ← Nat.mul_mod]
    | false =>
      simp only [powCheck, Bool.and_eq_true] at c
      refine ih _ _ ?_ c.2
      rw [← Nat.eq_of_beq_eq_true c.1, ← h, Nat.two_mul, Nat.pow_add, Nat.mul_mod]

/-- A modular power from a successful check. -/
theorem pow_of_check {n a E R : Nat} (l : List (Bool × Nat)) (hn : 2 ≤ n)
    (c : powCheck n a E R l 0 1 = true) : a^E % n = R :=
  powCheck_sound l 0 1 (by rw [Nat.pow_zero]; exact Nat.mod_eq_of_lt hn) c

/-! ## A whole certificate

The checker below is one Boolean function, so that no theorem about a concrete prime mentions
a power with a huge exponent. -/

/-- All entries of the list are prime. -/
@[expose] def AllPrime : List Nat → Prop
  | [] => True
  | p :: l => IsPrime p ∧ AllPrime l

theorem AllPrime.mem : ∀ {l : List Nat}, AllPrime l → ∀ p, p ∈ l → IsPrime p
  | [], _, p, hp => by simp at hp
  | q :: l, h, p, hp => by
    rcases List.mem_cons.1 hp with e | e
    · rw [e]; exact h.1
    · exact AllPrime.mem h.2 p e

/-- For every entry `(R, l)` beside a prime `p`, check `a ^ ((n-1)/p) ≡ R` and `R ≠ 1`. -/
@[expose] def quotCheck (n a : Nat) : List Nat → List (Nat × List (Bool × Nat)) → Bool
  | [], [] => true
  | p :: ps, (R, l) :: qs =>
    powCheck n a ((n-1)/p) R l 0 1 && !(Nat.beq R 1) && quotCheck n a ps qs
  | _, _ => false

theorem quotCheck_sound {n a : Nat} (hn : 2 ≤ n) : ∀ (ps : List Nat)
    (qs : List (Nat × List (Bool × Nat))), quotCheck n a ps qs = true →
    ∀ p, p ∈ ps → a^((n-1)/p) % n ≠ 1 := by
  intro ps
  induction ps with
  | nil => intro qs _ p hp; simp at hp
  | cons q ps ih =>
    intro qs c p hp
    cases qs with
    | nil => simp [quotCheck] at c
    | cons x qs =>
      obtain ⟨R, l⟩ := x
      simp only [quotCheck, Bool.and_eq_true] at c
      rcases List.mem_cons.1 hp with e | e
      · rw [e, pow_of_check l hn c.1.1]
        intro h
        have h2 := c.1.2
        rw [h] at h2
        exact absurd h2 (by decide)
      · exact ih qs c.2 p e

/-- Product of the prime powers `p ^ k`, with the exponents in a separate list. -/
@[expose] def powers : List Nat → List Nat → List Nat
  | p :: ps, k :: ks => List.replicate k p ++ powers ps ks
  | _, _ => []

theorem mem_powers : ∀ (ps ks : List Nat) (p : Nat), p ∈ powers ps ks → p ∈ ps := by
  intro ps
  induction ps with
  | nil => intro ks p h; simp [powers] at h
  | cons q ps ih =>
    intro ks p h
    cases ks with
    | nil => simp [powers] at h
    | cons k ks =>
      simp only [powers, List.mem_append] at h
      rcases h with h | h
      · rw [List.eq_of_mem_replicate h]; simp
      · exact List.mem_cons_of_mem _ (ih ks p h)

/-- Certificate for `n`: a base `a`, the primes `ps` dividing `n - 1` with exponents `ks`, the
    steps `l` for `a ^ (n-1) ≡ 1`, and the data `qs` for the exponents `(n-1)/p`. -/
@[expose] def certCheck (n a : Nat) (ps ks : List Nat) (l : List (Bool × Nat))
    (qs : List (Nat × List (Bool × Nat))) : Bool :=
  Nat.ble 2 n && Nat.beq (prod (powers ps ks)) (n-1) && powCheck n a (n-1) 1 l 0 1
    && quotCheck n a ps qs

/-- A checked certificate proves primality. -/
theorem prime_of_cert {n : Nat} (a : Nat) (ps ks : List Nat) (l : List (Bool × Nat))
    (qs : List (Nat × List (Bool × Nat))) (hp : AllPrime ps)
    (c : certCheck n a ps ks l qs = true) : IsPrime n := by
  simp only [certCheck, Bool.and_eq_true] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  have hn := Nat.le_of_ble_eq_true c1
  exact lucas a (powers ps ks) hn (fun p h => hp.mem p (mem_powers ps ks p h))
    (Nat.eq_of_beq_eq_true c2) (pow_of_check l hn c3)
    (fun p h => quotCheck_sound hn ps qs c4 p (mem_powers ps ks p h))

/-! ## Small primes by trial division -/

/-- No `m` with `2 ≤ m < k + 2` divides `n`. -/
@[expose] def noDivisor (n : Nat) : Nat → Bool
  | 0 => true
  | k+1 => !(Nat.beq (n % (k+2)) 0) && noDivisor n k

theorem noDivisor_sound {n : Nat} : ∀ k, noDivisor n k = true →
    ∀ m, 2 ≤ m → m < k + 2 → ¬ m ∣ n := by
  intro k
  induction k with
  | zero => intro _ m h1 h2; omega
  | succ k ih =>
    intro c m h1 h2 hd
    simp only [noDivisor, Bool.and_eq_true] at c
    by_cases e : m = k + 2
    · subst e
      rw [Nat.mod_eq_zero_of_dvd hd] at c
      exact absurd c.1 (by decide)
    · exact ih c.2 m h1 (by omega) hd

/-- Trial division up to a bound whose square exceeds `n`. -/
theorem small_prime {n : Nat} (k : Nat) (hn : 2 ≤ n) (hk : n < (k+2)*(k+2))
    (c : noDivisor n k = true) : IsPrime n := by
  refine ⟨hn, fun m hm => ?_⟩
  apply Classical.byContradiction
  intro hc
  obtain ⟨t, ht⟩ := hm
  have m1 : m ≠ 1 := fun h => hc (Or.inl h)
  have mn : m ≠ n := fun h => hc (Or.inr h)
  have m0 : m ≠ 0 := fun h => by rw [h, Nat.zero_mul] at ht; omega
  have t0 : t ≠ 0 := fun h => by rw [h, Nat.mul_zero] at ht; omega
  have t1 : t ≠ 1 := fun h => by rw [h, Nat.mul_one] at ht; exact mn ht.symm
  have b1 : k + 2 ≤ m := Classical.byContradiction fun h =>
    noDivisor_sound k c m (by omega) (by omega) ⟨t, ht⟩
  have b2 : k + 2 ≤ t := Classical.byContradiction fun h =>
    noDivisor_sound k c t (by omega) (by omega) ⟨m, by rw [ht, Nat.mul_comm]⟩
  have := Nat.mul_le_mul b1 b2
  omega

/-- A number with a proper divisor `w ≥ 2` is not prime. -/
theorem not_prime {n w : Nat} (h1 : 2 ≤ w) (h2 : w < n) (h3 : n % w = 0) : ¬ IsPrime n :=
  fun h => by
    rcases h.2 w (Nat.dvd_of_mod_eq_zero h3) with e | e <;> omega

end AltChain
