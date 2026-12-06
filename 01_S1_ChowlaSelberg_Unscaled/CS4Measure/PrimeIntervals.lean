import CS4Measure.Basic

/-! Residue inequalities for large primes in the common denominator. -/

namespace CS4Measure

/-! ## 1. Counting Multiples of `p` in Shifted Consecutive Blocks -/

/-- If `ℓ > a₀` (with `a₀, ℓ < p`), then the `k₁ + 1` distinct indices
    `a₀, p + a₀, ..., k₁ * p + a₀` all lie strictly below `k₁ * p + ℓ` and are
    congruent to `a₀ (mod p)`. -/
theorem shifted_multiples_exceed_quotient (p k1 ℓ a0 : Nat)
    (_hp : 0 < p) (ha0 : a0 < p) (hgt : a0 < ℓ) :
    ∀ t : Nat, t ≤ k1 → t * p + a0 < k1 * p + ℓ ∧ (t * p + a0) % p = a0 := by
  intro t ht
  constructor
  · have hmul : t * p ≤ k1 * p := Nat.mul_le_mul_right p ht
    omega
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha0]

/-- Necessary condition for an integer `ℓ` to exist strictly above `(2n) % p` and at most
    both `(n + α) % p` and `(n + β') % p`: we must have
    `(2n) % p < min((n + α) % p, (n + β') % p)`. -/
theorem exists_bad_digit_implies_strict_min (d0 a0 b0 ℓ : Nat)
    (h1 : d0 < ℓ) (h2 : ℓ ≤ a0) (h3 : ℓ ≤ b0) :
    d0 < min a0 b0 := by
  omega

/-! ## 2. All-Four-Class Modular Prime-Interval Theorem (`p ≡ 1, 5, 7, 11 mod 12`) -/

private theorem mod_add_eq_of_lt {a b p : Nat} (ha : a < p) (hb : b < p) :
    (a + b) % p = if a + b < p then a + b else a + b - p := by
  by_cases h : a + b < p
  · simp only [h, ↓reduceIte]
    exact Nat.mod_eq_of_lt h
  · simp only [h, ↓reduceIte]
    have hlt : a + b - p < p := by omega
    have hsub : a + b = (a + b - p) + p := by omega
    conv => lhs; rw [hsub]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private theorem two_mul_mod_eq {r p : Nat} (hr : r < p) :
    (2 * r) % p = if 2 * r < p then 2 * r else 2 * r - p := by
  have h2 : 2 * r = r + r := by omega
  rw [h2]
  exact mod_add_eq_of_lt hr hr

private theorem mod_reduce_inputs (n c p : Nat) :
    (2 * n) % p = (2 * (n % p)) % p ∧ (n + c) % p = (n % p + c % p) % p := by
  constructor
  · rw [Nat.mul_mod, Nat.mul_mod 2 (n % p), Nat.mod_mod]
  · exact Nat.add_mod n c p

/-- Class `p = 12q + 1` (`q ≥ 1`): `α_p = q + 1`, `β'_p = 5q`. -/
theorem primeInterval_mod12_1 (q n : Nat) (hq : 1 ≤ q) :
    let p := 12 * q + 1
    let r := n % p
    12 * (q + 1) % p = 11 % p
    ∧ 12 * (5 * q + 1) % p = 7 % p
    ∧ ((2 * n) % p < min ((n + (q + 1)) % p) ((n + 5 * q) % p) →
        (r < q + 1 ∨ (6 * q + 1 ≤ r ∧ r ≤ 7 * q))
        ∧ (12 * r < p ∨ (p ≤ 2 * r ∧ 12 * r < 7 * p))) := by
  intro p r
  have hp : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 12 * (q + 1) = 11 + 1 * p := by omega
    rw [h1, Nat.add_mul_mod_self_right]
  · have h2 : 12 * (5 * q + 1) = 7 + 5 * p := by omega
    rw [h2, Nat.add_mul_mod_self_right]
  · intro hlt
    have hr : r < p := Nat.mod_lt n hp
    have hα : q + 1 < p := by omega
    have hβ : 5 * q < p := by omega
    have ⟨h2n, hna⟩ := mod_reduce_inputs n (q + 1) p
    have ⟨_, hnb⟩ := mod_reduce_inputs n (5 * q) p
    rw [h2n, hna, hnb, Nat.mod_eq_of_lt hα, Nat.mod_eq_of_lt hβ,
        two_mul_mod_eq hr, mod_add_eq_of_lt hr hα, mod_add_eq_of_lt hr hβ] at hlt
    have hlt1 : (if 2 * r < p then 2 * r else 2 * r - p)
        < (if r + (q + 1) < p then r + (q + 1) else r + (q + 1) - p) :=
      Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
    have hlt2 : (if 2 * r < p then 2 * r else 2 * r - p)
        < (if r + 5 * q < p then r + 5 * q else r + 5 * q - p) :=
      Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    by_cases h2r : 2 * r < p
    · simp only [h2r, ↓reduceIte] at hlt1 hlt2
      have hr_lt : r < q + 1 := by split at hlt1 <;> omega
      exact ⟨Or.inl hr_lt, Or.inl (by omega)⟩
    · simp only [h2r, ↓reduceIte] at hlt1 hlt2
      have hr_hi : 6 * q + 1 ≤ r ∧ r ≤ 7 * q :=
        ⟨by split at hlt1 <;> split at hlt2 <;> omega,
         by split at hlt1 <;> split at hlt2 <;> omega⟩
      exact ⟨Or.inr hr_hi, Or.inr ⟨by omega, by omega⟩⟩

/-- Class `p = 12q + 5`: `α_p = 5q + 3`, `β'_p = q`. -/
theorem primeInterval_mod12_5 (q n : Nat) :
    let p := 12 * q + 5
    let r := n % p
    12 * (5 * q + 3) % p = 11 % p
    ∧ 12 * (q + 1) % p = 7 % p
    ∧ ((2 * n) % p < min ((n + (5 * q + 3)) % p) ((n + q) % p) →
        (r < q ∨ (6 * q + 3 ≤ r ∧ r < 7 * q + 2))
        ∧ (12 * r < p ∨ (p ≤ 2 * r ∧ 12 * r < 7 * p))) := by
  intro p r
  have hp : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 12 * (5 * q + 3) = 11 + 5 * p := by omega
    rw [h1, Nat.add_mul_mod_self_right]
  · have h2 : 12 * (q + 1) = 7 + 1 * p := by omega
    rw [h2, Nat.add_mul_mod_self_right]
  · intro hlt
    have hr : r < p := Nat.mod_lt n hp
    have hα : 5 * q + 3 < p := by omega
    have hβ : q < p := by omega
    have ⟨h2n, hna⟩ := mod_reduce_inputs n (5 * q + 3) p
    have ⟨_, hnb⟩ := mod_reduce_inputs n q p
    rw [h2n, hna, hnb, Nat.mod_eq_of_lt hα, Nat.mod_eq_of_lt hβ,
        two_mul_mod_eq hr, mod_add_eq_of_lt hr hα, mod_add_eq_of_lt hr hβ] at hlt
    have hlt1 : (if 2 * r < p then 2 * r else 2 * r - p)
        < (if r + (5 * q + 3) < p then r + (5 * q + 3) else r + (5 * q + 3) - p) :=
      Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
    have hlt2 : (if 2 * r < p then 2 * r else 2 * r - p)
        < (if r + q < p then r + q else r + q - p) :=
      Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    by_cases h2r : 2 * r < p
    · simp only [h2r, ↓reduceIte] at hlt1 hlt2
      have hr_lt : r < q := by split at hlt2 <;> omega
      exact ⟨Or.inl hr_lt, Or.inl (by omega)⟩
    · simp only [h2r, ↓reduceIte] at hlt1 hlt2
      have hr_hi : 6 * q + 3 ≤ r ∧ r < 7 * q + 2 :=
        ⟨by split at hlt1 <;> split at hlt2 <;> omega,
         by split at hlt1 <;> split at hlt2 <;> omega⟩
      exact ⟨Or.inr hr_hi, Or.inr ⟨by omega, by omega⟩⟩

/-- Class `p = 12q + 7`: `α_p = 7q + 5`, `β'_p = 11q + 6`. -/
theorem primeInterval_mod12_7 (q n : Nat) :
    let p := 12 * q + 7
    let r := n % p
    12 * (7 * q + 5) % p = 11 % p
    ∧ 12 * (11 * q + 7) % p = 7 % p
    ∧ ((2 * n) % p < min ((n + (7 * q + 5)) % p) ((n + (11 * q + 6)) % p) →
        (r < q + 1 ∨ (6 * q + 4 ≤ r ∧ r ≤ 7 * q + 4))
        ∧ (12 * r < p ∨ (p ≤ 2 * r ∧ 12 * r < 7 * p))) := by
  intro p r
  have hp : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 12 * (7 * q + 5) = 11 + 7 * p := by omega
    rw [h1, Nat.add_mul_mod_self_right]
  · have h2 : 12 * (11 * q + 7) = 7 + 11 * p := by omega
    rw [h2, Nat.add_mul_mod_self_right]
  · intro hlt
    have hr : r < p := Nat.mod_lt n hp
    have hα : 7 * q + 5 < p := by omega
    have hβ : 11 * q + 6 < p := by omega
    have ⟨h2n, hna⟩ := mod_reduce_inputs n (7 * q + 5) p
    have ⟨_, hnb⟩ := mod_reduce_inputs n (11 * q + 6) p
    rw [h2n, hna, hnb, Nat.mod_eq_of_lt hα, Nat.mod_eq_of_lt hβ,
        two_mul_mod_eq hr, mod_add_eq_of_lt hr hα, mod_add_eq_of_lt hr hβ] at hlt
    have hlt1 : (if 2 * r < p then 2 * r else 2 * r - p)
        < (if r + (7 * q + 5) < p then r + (7 * q + 5) else r + (7 * q + 5) - p) :=
      Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
    have hlt2 : (if 2 * r < p then 2 * r else 2 * r - p)
        < (if r + (11 * q + 6) < p then r + (11 * q + 6) else r + (11 * q + 6) - p) :=
      Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
    by_cases h2r : 2 * r < p
    · simp only [h2r, ↓reduceIte] at hlt1 hlt2
      have hr_lt : r < q + 1 := by split at hlt1 <;> split at hlt2 <;> omega
      exact ⟨Or.inl hr_lt, Or.inl (by omega)⟩
    · simp only [h2r, ↓reduceIte] at hlt1 hlt2
      have hr_hi : 6 * q + 4 ≤ r ∧ r ≤ 7 * q + 4 :=
        ⟨by split at hlt1 <;> split at hlt2 <;> omega,
         by split at hlt1 <;> split at hlt2 <;> omega⟩
      exact ⟨Or.inr hr_hi, Or.inr ⟨by omega, by omega⟩⟩

/-- Class `p = 12q + 11`: `α_p ≡ 11q + 11`, `β'_p = 7q + 6` (with `q = 0`, `p = 11`
    handled explicitly and shown vacuous). -/
theorem primeInterval_mod12_11 (q n : Nat) :
    let p := 12 * q + 11
    let r := n % p
    12 * (11 * q + 11) % p = 11 % p
    ∧ 12 * (7 * q + 7) % p = 7 % p
    ∧ ((2 * n) % p < min ((n + (11 * q + 11)) % p) ((n + (7 * q + 6)) % p) →
        (r < q ∨ (6 * q + 6 ≤ r ∧ r ≤ 7 * q + 5))
        ∧ (12 * r < p ∨ (p ≤ 2 * r ∧ 12 * r < 7 * p))) := by
  intro p r
  have hp : 0 < p := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 12 * (11 * q + 11) = 11 + 11 * p := by omega
    rw [h1, Nat.add_mul_mod_self_right]
  · have h2 : 12 * (7 * q + 7) = 7 + 7 * p := by omega
    rw [h2, Nat.add_mul_mod_self_right]
  · intro hlt
    have hr : r < p := Nat.mod_lt n hp
    have hβ : 7 * q + 6 < p := by omega
    by_cases hq0 : q = 0
    · dsimp only [p, r] at hlt hr ⊢
      subst hq0
      simp only [Nat.mul_zero, Nat.zero_add] at hlt hr
      have h11 : (n + 11) % 11 = n % 11 := Nat.add_mod_right n 11
      have hlt1 : (2 * n) % 11 < n % 11 := by
        have := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
        simpa only [h11] using this
      have hlt2 : (2 * n) % 11 < (n + 6) % 11 :=
        Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      have ⟨h2n, hnb⟩ := mod_reduce_inputs n 6 11
      rw [h2n, two_mul_mod_eq (p := 11) hr] at hlt1 hlt2
      rw [hnb, Nat.mod_eq_of_lt (a := 6) (b := 11) (by decide),
          mod_add_eq_of_lt (p := 11) hr (by decide)] at hlt2
      exfalso
      by_cases h2r : 2 * (n % 11) < 11
      · simp only [h2r, ↓reduceIte] at hlt1 hlt2; omega
      · simp only [h2r, ↓reduceIte] at hlt1 hlt2; split at hlt2 <;> omega
    · have hα : 11 * q + 11 < p := by omega
      have ⟨h2n, hna⟩ := mod_reduce_inputs n (11 * q + 11) p
      have ⟨_, hnb⟩ := mod_reduce_inputs n (7 * q + 6) p
      rw [h2n, hna, hnb, Nat.mod_eq_of_lt hα, Nat.mod_eq_of_lt hβ,
          two_mul_mod_eq hr, mod_add_eq_of_lt hr hα, mod_add_eq_of_lt hr hβ] at hlt
      have hlt1 : (if 2 * r < p then 2 * r else 2 * r - p)
          < (if r + (11 * q + 11) < p then r + (11 * q + 11) else r + (11 * q + 11) - p) :=
        Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt2 : (if 2 * r < p then 2 * r else 2 * r - p)
          < (if r + (7 * q + 6) < p then r + (7 * q + 6) else r + (7 * q + 6) - p) :=
        Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      by_cases h2r : 2 * r < p
      · simp only [h2r, ↓reduceIte] at hlt1 hlt2
        have hr_lt : r < q := by split at hlt1 <;> split at hlt2 <;> omega
        exact ⟨Or.inl hr_lt, Or.inl (by omega)⟩
      · simp only [h2r, ↓reduceIte] at hlt1 hlt2
        have hr_hi : 6 * q + 6 ≤ r ∧ r ≤ 7 * q + 5 :=
          ⟨by split at hlt1 <;> split at hlt2 <;> omega,
           by split at hlt1 <;> split at hlt2 <;> omega⟩
        exact ⟨Or.inr hr_hi, Or.inr ⟨by omega, by omega⟩⟩

private theorem mod_eq_of_mul12_mod_eq {p a b : Nat} (hcop : Nat.gcd 12 p = 1)
    (h : 12 * a % p = 12 * b % p) : a % p = b % p := by
  by_cases hle : b % p ≤ a % p
  · have hdvd : p ∣ 12 * (a % p - b % p) := by
      have ha : 12 * (a % p) % p = 12 * a % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hb : 12 * (b % p) % p = 12 * b % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have heq : 12 * (a % p) % p = 12 * (b % p) % p := by rw [ha, hb, h]
      rw [Nat.mul_sub_left_distrib]
      have h1 := Nat.div_add_mod (12 * (a % p)) p
      have h2 := Nat.div_add_mod (12 * (b % p)) p
      refine ⟨12 * (a % p) / p - 12 * (b % p) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hsub_dvd : p ∣ (a % p - b % p) := nat_coprime_dvd_of_dvd_mul_left hcop hdvd
    have hp_pos : 0 < p := by
      by_cases hp0 : p = 0
      · subst hp0; simp at hcop
      · omega
    have hlt : a % p - b % p < p := by have := Nat.mod_lt a hp_pos; omega
    have h0 : a % p - b % p = 0 := by
      rcases hsub_dvd with ⟨k, hk⟩
      cases k with
      | zero => simpa using hk
      | succ k' =>
        have : p * (k' + 1) ≥ p := by rw [Nat.mul_add, Nat.mul_one]; omega
        omega
    omega
  · have hdvd : p ∣ 12 * (b % p - a % p) := by
      have ha : 12 * (a % p) % p = 12 * a % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hb : 12 * (b % p) % p = 12 * b % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have heq : 12 * (b % p) % p = 12 * (a % p) % p := by rw [ha, hb, h]
      rw [Nat.mul_sub_left_distrib]
      have h1 := Nat.div_add_mod (12 * (b % p)) p
      have h2 := Nat.div_add_mod (12 * (a % p)) p
      refine ⟨12 * (b % p) / p - 12 * (a % p) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]; omega
    have hsub_dvd : p ∣ (b % p - a % p) := nat_coprime_dvd_of_dvd_mul_left hcop hdvd
    have hp_pos : 0 < p := by
      by_cases hp0 : p = 0
      · subst hp0; simp at hcop
      · omega
    have hlt : b % p - a % p < p := by have := Nat.mod_lt b hp_pos; omega
    have h0 : b % p - a % p = 0 := by
      rcases hsub_dvd with ⟨k, hk⟩
      cases k with
      | zero => simpa using hk
      | succ k' =>
        have : p * (k' + 1) ≥ p := by rw [Nat.mul_add, Nat.mul_one]; omega
        omega
    omega

private theorem mod_add_congr_right {n a b p : Nat} (h : a % p = b % p) :
    (n + a) % p = (n + b) % p := by
  rw [Nat.add_mod, h, ← Nat.add_mod]

private theorem mod_eq_of_succ_mod_eq {p a b : Nat} (hp : 0 < p) (h : (a + 1) % p = (b + 1) % p) :
    a % p = b % p := by
  have h1 := mod_add_eq_of_lt (Nat.mod_lt a hp) (a := a % p) (b := 1 % p) (Nat.mod_lt 1 hp)
  have h2 := mod_add_eq_of_lt (Nat.mod_lt b hp) (a := b % p) (b := 1 % p) (Nat.mod_lt 1 hp)
  rw [Nat.add_mod a 1 p, Nat.add_mod b 1 p, h1, h2] at h
  by_cases hp1 : p = 1
  · subst hp1; simp [Nat.mod_one]
  · have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1m] at h
    have ha := Nat.mod_lt a hp
    have hb := Nat.mod_lt b hp
    split at h <;> split at h <;> omega

private theorem coprime12_mod_cases {p : Nat} (hcop : Nat.gcd p 12 = 1) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : p % 2 ≠ 0 := by
    intro h0
    have hd2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hg : 2 ∣ Nat.gcd p 12 := Nat.dvd_gcd hd2 (by decide)
    rw [hcop] at hg
    have := Nat.le_of_dvd (by decide) hg; omega
  have h3 : p % 3 ≠ 0 := by
    intro h0
    have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hg : 3 ∣ Nat.gcd p 12 := Nat.dvd_gcd hd3 (by decide)
    rw [hcop] at hg
    have := Nat.le_of_dvd (by decide) hg; omega
  match hm : p % 12 with
  | 1 => exact Or.inl rfl
  | 5 => exact Or.inr (Or.inl rfl)
  | 7 => exact Or.inr (Or.inr (Or.inl rfl))
  | 11 => exact Or.inr (Or.inr (Or.inr rfl))
  | 0 => exfalso; omega
  | 2 => exfalso; omega
  | 3 => exfalso; omega
  | 4 => exfalso; omega
  | 6 => exfalso; omega
  | 8 => exfalso; omega
  | 9 => exfalso; omega
  | 10 => exfalso; omega
  | _ + 12 => exfalso; omega

/-- Master unified all-4-class prime-interval theorem (`p ≥ 5`, `gcd(p, 12) = 1`):
    `(2n) % p < min((n + α) % p, (n + β') % p)` forces `n % p` strictly into
    `[0, p/12) ∪ [p/2, 7p/12)` with zero boundary overshoot. -/
theorem primeInterval_all4_classes (p α β' n : Nat) (hp : 5 ≤ p) (hcop : Nat.gcd p 12 = 1)
    (hα : 12 * α % p = 11 % p) (hβ : 12 * (β' + 1) % p = 7 % p)
    (hlt : (2 * n) % p < min ((n + α) % p) ((n + β') % p)) :
    12 * (n % p) < p ∨ (p ≤ 2 * (n % p) ∧ 12 * (n % p) < 7 * p) := by
  have hcop' : Nat.gcd 12 p = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hp_pos : 0 < p := by omega
  let q := p / 12
  rcases coprime12_mod_cases hcop with h1 | h5 | h7 | h11
  · have hp_eq : p = 12 * q + 1 := by omega
    have hq : 1 ≤ q := by omega
    have ⟨ha0, hb0, hwin⟩ := primeInterval_mod12_1 q n hq
    rw [← hp_eq] at ha0 hb0 hwin
    have hα_eq : α % p = (q + 1) % p := mod_eq_of_mul12_mod_eq hcop' (hα.trans ha0.symm)
    have hβ_eq : β' % p = (5 * q) % p :=
      mod_eq_of_succ_mod_eq hp_pos (mod_eq_of_mul12_mod_eq hcop' (hβ.trans hb0.symm))
    rw [mod_add_congr_right hα_eq, mod_add_congr_right hβ_eq] at hlt
    exact (hwin hlt).2
  · have hp_eq : p = 12 * q + 5 := by omega
    have ⟨ha0, hb0, hwin⟩ := primeInterval_mod12_5 q n
    rw [← hp_eq] at ha0 hb0 hwin
    have hα_eq : α % p = (5 * q + 3) % p := mod_eq_of_mul12_mod_eq hcop' (hα.trans ha0.symm)
    have hβ_eq : β' % p = q % p :=
      mod_eq_of_succ_mod_eq hp_pos (mod_eq_of_mul12_mod_eq hcop' (hβ.trans hb0.symm))
    rw [mod_add_congr_right hα_eq, mod_add_congr_right hβ_eq] at hlt
    exact (hwin hlt).2
  · have hp_eq : p = 12 * q + 7 := by omega
    have ⟨ha0, hb0, hwin⟩ := primeInterval_mod12_7 q n
    rw [← hp_eq] at ha0 hb0 hwin
    have hα_eq : α % p = (7 * q + 5) % p := mod_eq_of_mul12_mod_eq hcop' (hα.trans ha0.symm)
    have hβ_eq : β' % p = (11 * q + 6) % p :=
      mod_eq_of_succ_mod_eq hp_pos (mod_eq_of_mul12_mod_eq hcop' (hβ.trans hb0.symm))
    rw [mod_add_congr_right hα_eq, mod_add_congr_right hβ_eq] at hlt
    exact (hwin hlt).2
  · have hp_eq : p = 12 * q + 11 := by omega
    have ⟨ha0, hb0, hwin⟩ := primeInterval_mod12_11 q n
    rw [← hp_eq] at ha0 hb0 hwin
    have hα_eq : α % p = (11 * q + 11) % p := mod_eq_of_mul12_mod_eq hcop' (hα.trans ha0.symm)
    have hβ_eq : β' % p = (7 * q + 6) % p :=
      mod_eq_of_succ_mod_eq hp_pos (mod_eq_of_mul12_mod_eq hcop' (hβ.trans hb0.symm))
    rw [mod_add_congr_right hα_eq, mod_add_congr_right hβ_eq] at hlt
    exact (hwin hlt).2

end CS4Measure
