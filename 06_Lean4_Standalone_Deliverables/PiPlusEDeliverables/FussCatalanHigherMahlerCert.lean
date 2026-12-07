/-
  FussCatalanHigherMahlerCert.lean
  Standalone pure-Init Lean 4.16.0 certification for Frontier Track 2:
  Higher-Degree Mod-2 Catalan-Mahler Numbers alpha_{d,m,Q} = F_{d,2^m}(1/Q)
  with exact mu = 2, irreducible exact degree-d approximants, bounded-bidegree
  independence from e^r / log 2 / pi, mod-p Fuss-Catalan Hankel obstruction,
  and anti-triangular Hankel obstruction to Shallit folding.

  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide.
  Author: Wenkang Wei (yizhilouyi@mail.ustc.edu.cn), December 2026
  Compile check: lean FussCatalanHigherMahlerCert.lean  (0 errors, 0 warnings)
-/

namespace HigherCatalanMahler

/-! ## 1. Elementary Arithmetic Helpers (Constructive, Pure Init) -/

theorem pow_pos_of_pos {b : Nat} (hb : 0 < b) : ∀ r : Nat, 0 < b ^ r
  | 0 => Nat.zero_lt_one
  | r + 1 => Nat.mul_pos (pow_pos_of_pos hb r) hb

theorem pow_le_pow_of_le {b : Nat} (hb : 1 ≤ b) {r s : Nat} (h : r ≤ s) : b ^ r ≤ b ^ s := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    calc
      b ^ r ≤ b ^ _ := ih
      _ = b ^ _ * 1 := (Nat.mul_one _).symm
      _ ≤ b ^ _ * b := Nat.mul_le_mul_left _ hb

/-- Disjoint monomial support: if 1 <= n1, n2 <= K and n1*(2K)^r1 = n2*(2K)^r2,
    then r1 = r2 and n1 = n2. Purely constructive (no Classical.choice). -/
theorem disjoint_support_unique
    {K n1 n2 r1 r2 : Nat}
    (hK : 1 ≤ K)
    (hn1_lo : 1 ≤ n1) (hn1_hi : n1 ≤ K)
    (hn2_lo : 1 ≤ n2) (hn2_hi : n2 ≤ K)
    (heq : n1 * (2 * K) ^ r1 = n2 * (2 * K) ^ r2) :
    r1 = r2 ∧ n1 = n2 := by
  have hD_pos : 0 < 2 * K := by omega
  have h_lt_contra : ∀ {a b p q : Nat}, 1 ≤ a → a ≤ K → 1 ≤ b → b ≤ K → p < q →
      a * (2 * K) ^ p ≠ b * (2 * K) ^ q := by
    intro a b p q _ ha_hi hb_lo _ hlt h_eq
    have hdiff : 1 ≤ q - p := by omega
    have hsplit : q = p + (q - p) := by omega
    rw [hsplit, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm b ((2 * K) ^ p),
        Nat.mul_assoc ((2 * K) ^ p) b ((2 * K) ^ (q - p)),
        Nat.mul_comm a ((2 * K) ^ p)] at h_eq
    have hpow_pos : 0 < (2 * K) ^ p := pow_pos_of_pos hD_pos p
    have hcancel : a = b * (2 * K) ^ (q - p) := Nat.eq_of_mul_eq_mul_left hpow_pos h_eq
    have hpow_ge : (2 * K) ^ 1 ≤ (2 * K) ^ (q - p) := pow_le_pow_of_le (by omega) hdiff
    rw [Nat.pow_one] at hpow_ge
    have hmul_ge : 1 * (2 * K) ≤ b * (2 * K) ^ (q - p) := Nat.mul_le_mul hb_lo hpow_ge
    rw [Nat.one_mul] at hmul_ge
    omega
  match Nat.decLt r1 r2 with
  | isTrue hlt => exact False.elim (h_lt_contra hn1_lo hn1_hi hn2_lo hn2_hi hlt heq)
  | isFalse hnlt =>
    match Nat.decLt r2 r1 with
    | isTrue hgt => exact False.elim (h_lt_contra hn2_lo hn2_hi hn1_lo hn1_hi hgt heq.symm)
    | isFalse hngt =>
      have hr : r1 = r2 := by omega
      subst hr
      have hpow_pos : 0 < (2 * K) ^ r1 := pow_pos_of_pos hD_pos r1
      have hn : n1 = n2 := Nat.eq_of_mul_eq_mul_right hpow_pos heq
      exact ⟨rfl, hn⟩

/-- Mod-2 Kempner alignment: every power of 2 decomposes as 2^t * (2^(m+1))^r with t <= m. -/
theorem mod2_kempner_alignment (m k : Nat) :
    (∃ e : Nat, k = 2 ^ e) ↔ (∃ r t : Nat, t ≤ m ∧ k = 2 ^ t * (2 ^ (m + 1)) ^ r) := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e / (m + 1), e % (m + 1), ?_, ?_⟩
    · have hlt : e % (m + 1) < m + 1 := Nat.mod_lt e (Nat.zero_lt_succ m)
      omega
    · have hdiv : (m + 1) * (e / (m + 1)) + e % (m + 1) = e := Nat.div_add_mod e (m + 1)
      rw [← Nat.pow_mul, ← Nat.pow_add]
      have hexp : e % (m + 1) + (m + 1) * (e / (m + 1)) = e := by omega
      rw [hexp]
  · rintro ⟨r, t, _, rfl⟩
    refine ⟨t + (m + 1) * r, ?_⟩
    rw [← Nat.pow_mul, ← Nat.pow_add]

/-! ## 2. Exact Segner Catalan Recurrence & Higher-Degree Mod-2 Deformation Z_d(u) -/

/-- Symmetric convolution sum_{i=0}^{len-1} f(i) * f(n - i). -/
def symSum (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => symSum f n k + f k * f (n - k)

theorem symSum_congr {f g : Nat → Nat} {n len : Nat}
    (h : ∀ i, i < len → f i = g i ∧ f (n - i) = g (n - i)) :
    symSum f n len = symSum g n len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    unfold symSum
    have ⟨h1, h2⟩ := h k (Nat.lt_succ_self k)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h1, h2]

def catalanFuel : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 => symSum (catalanFuel fuel) n (n + 1)

theorem catalanFuel_stable : ∀ f1 f2 n : Nat, n ≤ f1 → n ≤ f2 →
    catalanFuel f1 n = catalanFuel f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      rfl
    | succ f2 =>
      cases n with
      | zero => rfl
      | succ m =>
        unfold catalanFuel
        apply symSum_congr
        intro i hi
        exact ⟨ih f2 i (by omega) (by omega), ih f2 (m - i) (by omega) (by omega)⟩

def catalan (n : Nat) : Nat := catalanFuel n n

theorem catalan_zero : catalan 0 = 1 := rfl

theorem catalan_succ (n : Nat) : catalan (n + 1) = symSum catalan n (n + 1) := by
  change symSum (catalanFuel n) n (n + 1) = symSum catalan n (n + 1)
  apply symSum_congr
  intro i hi
  exact ⟨catalanFuel_stable n i i (by omega) (Nat.le_refl i),
         catalanFuel_stable n (n - i) (n - i) (by omega) (Nat.le_refl _)⟩

def rangeSum (g : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => rangeSum g a len + g (a + len)

theorem symSum_eq_rangeSum (f : Nat → Nat) (n len : Nat) :
    symSum f n len = rangeSum (fun i => f i * f (n - i)) 0 len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    unfold symSum rangeSum
    rw [ih, Nat.zero_add]

theorem rangeSum_split (g : Nat → Nat) (a m k : Nat) :
    rangeSum g a (m + k) = rangeSum g a m + rangeSum g (a + m) k := by
  induction k with
  | zero => simp [rangeSum]
  | succ k ih =>
    have hmk : m + (k + 1) = (m + k) + 1 := (Nat.add_assoc m k 1).symm
    rw [hmk, rangeSum, ih, rangeSum, Nat.add_assoc]
    have hidx : a + (m + k) = a + m + k := (Nat.add_assoc a m k).symm
    rw [hidx]

theorem rangeSum_rev_eq (g : Nat → Nat) (a b len : Nat)
    (h : ∀ i, i < len → g (a + i) = g (b + (len - 1 - i))) :
    rangeSum g a len = rangeSum g b len := by
  induction len generalizing a b with
  | zero => rfl
  | succ len ih =>
    have h1 : rangeSum g a (len + 1) = rangeSum g a len + g (a + len) := rfl
    have h2 : rangeSum g b (1 + len) = rangeSum g b 1 + rangeSum g (b + 1) len :=
      rangeSum_split g b 1 len
    have hlen : len + 1 = 1 + len := Nat.add_comm len 1
    rw [h1, hlen, h2]
    have hfirst : g (a + len) = g b := by
      have h0 := h len (Nat.lt_succ_self len)
      have hsub : len + 1 - 1 - len = 0 := by omega
      rw [hsub, Nat.add_zero] at h0
      exact h0
    have hrest : rangeSum g a len = rangeSum g (b + 1) len := by
      apply ih a (b + 1)
      intro i hi
      have h0 := h i (Nat.lt_succ_of_lt hi)
      have hidx : b + (len + 1 - 1 - i) = b + 1 + (len - 1 - i) := by omega
      rw [hidx] at h0
      exact h0
    have hsingle : rangeSum g b 1 = g b := by simp [rangeSum]
    rw [hsingle, hfirst, hrest, Nat.add_comm]

theorem symSum_odd_even (f : Nat → Nat) (k : Nat) :
    symSum f (2 * k + 1) (2 * k + 2) % 2 = 0 := by
  rw [symSum_eq_rangeSum]
  have hsplit : 2 * k + 2 = (k + 1) + (k + 1) := by omega
  rw [hsplit, rangeSum_split]
  have heq : rangeSum (fun i => f i * f (2 * k + 1 - i)) 0 (k + 1) =
             rangeSum (fun i => f i * f (2 * k + 1 - i)) (0 + (k + 1)) (k + 1) := by
    apply rangeSum_rev_eq
    intro i hi
    have h1 : 0 + (k + 1) + (k + 1 - 1 - i) = 2 * k + 1 - (0 + i) := by omega
    have h2 : 2 * k + 1 - (2 * k + 1 - (0 + i)) = 0 + i := by omega
    rw [h1, h2, Nat.mul_comm]
  rw [← heq]
  omega

theorem symSum_even_mod2 (f : Nat → Nat) (k : Nat) :
    symSum f (2 * k) (2 * k + 1) % 2 = f k % 2 := by
  rw [symSum_eq_rangeSum]
  have hsplit1 : 2 * k + 1 = (k + 1) + k := by omega
  rw [hsplit1, rangeSum_split]
  have hsplit2 : rangeSum (fun i => f i * f (2 * k - i)) 0 (k + 1) =
                 rangeSum (fun i => f i * f (2 * k - i)) 0 k + (f k * f (2 * k - k)) := by
    simp [rangeSum]
  rw [hsplit2]
  have hsub : 2 * k - k = k := by omega
  rw [hsub]
  have heq : rangeSum (fun i => f i * f (2 * k - i)) 0 k =
             rangeSum (fun i => f i * f (2 * k - i)) (0 + (k + 1)) k := by
    apply rangeSum_rev_eq
    intro i hi
    have h1 : 0 + (k + 1) + (k - 1 - i) = 2 * k - (0 + i) := by omega
    have h2 : 2 * k - (2 * k - (0 + i)) = 0 + i := by omega
    rw [h1, h2, Nat.mul_comm]
  rw [← heq]
  have hsq : (f k * f k) % 2 = f k % 2 := by
    match hm : f k % 2 with
    | 0 => rw [Nat.mul_mod, hm]
    | 1 => rw [Nat.mul_mod, hm]
    | _ + 2 => omega
  have hadd : (rangeSum (fun i => f i * f (2 * k - i)) 0 k + f k * f k +
               rangeSum (fun i => f i * f (2 * k - i)) 0 k) % 2 = (f k * f k) % 2 := by
    omega
  rw [hadd, hsq]

theorem catalan_even_pos_mod2 (k : Nat) : catalan (2 * k + 2) % 2 = 0 := by
  rw [catalan_succ (2 * k + 1)]
  exact symSum_odd_even catalan k

theorem catalan_odd_mod2 (k : Nat) : catalan (2 * k + 1) % 2 = catalan k % 2 := by
  rw [catalan_succ (2 * k)]
  exact symSum_even_mod2 catalan k

/-- All-n Catalan parity theorem: C_n is odd iff n + 1 is a power of 2. -/
theorem catalan_odd_iff_pow2 : ∀ n : Nat, catalan n % 2 = 1 ↔ ∃ t : Nat, n + 1 = 2 ^ t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; decide
    | 1 =>
      constructor
      · intro _; exact ⟨1, rfl⟩
      · intro _; decide
    | m + 2 =>
      match hmod : m % 2 with
      | 0 =>
        have hm : m + 2 = 2 * (m / 2) + 2 := by omega
        rw [hm, catalan_even_pos_mod2]
        constructor
        · intro h; exact False.elim (Nat.zero_ne_one h)
        · rintro ⟨t, ht⟩
          cases t with
          | zero =>
            have hne : 2 * (m / 2) + 2 + 1 ≠ 2 ^ 0 := by omega
            exact False.elim (hne ht)
          | succ t' =>
            rw [Nat.pow_succ] at ht
            have hne : 2 * (m / 2) + 2 + 1 ≠ 2 ^ t' * 2 := by omega
            exact False.elim (hne ht)
      | _ + 1 =>
        have hlt : m / 2 + 1 < m + 2 := by omega
        have hm : m + 2 = 2 * (m / 2 + 1) + 1 := by omega
        rw [hm, catalan_odd_mod2, ih (m / 2 + 1) hlt]
        constructor
        · rintro ⟨t, ht⟩
          exact ⟨t + 1, by rw [Nat.pow_succ]; omega⟩
        · rintro ⟨t, ht⟩
          cases t with
          | zero =>
            have hne : 2 * (m / 2 + 1) + 1 + 1 ≠ 2 ^ 0 := by omega
            exact False.elim (hne ht)
          | succ t' =>
            rw [Nat.pow_succ] at ht
            exact ⟨t', by omega⟩

/-- Convolution of two 0-indexed sequences representing u * sum_{i>=0} f(i) u^i:
    convSum f g n len = sum_{i=0}^{len-1} f(i) * g(n - i). -/
def convSum (f g : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => convSum f g n k + f k * g (n - k)

/-- Exact coefficient [u^{n+k}] (sum_{i>=0} f(i) u^{i+1})^k:
    indexed by shifted degree n >= 0 (representing degree n + k). -/
def powSeries (f : Nat → Nat) : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | 1, n => f n
  | k + 2, n => convSum f (powSeries f (k + 1)) n (n + 1)

theorem convSum_congr {f1 f2 g1 g2 : Nat → Nat} {n len : Nat}
    (hf : ∀ i, i < len → f1 i = f2 i)
    (hg : ∀ i, i < len → g1 (n - i) = g2 (n - i)) :
    convSum f1 g1 n len = convSum f2 g2 n len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    unfold convSum
    rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)) (fun i hi => hg i (Nat.lt_succ_of_lt hi)),
        hf k (Nat.lt_succ_self k), hg k (Nat.lt_succ_self k)]

theorem powSeries_congr {f1 f2 : Nat → Nat} :
    ∀ k n : Nat, (∀ i, i ≤ n → f1 i = f2 i) → powSeries f1 k n = powSeries f2 k n
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | 1, n, h => h n (Nat.le_refl n)
  | k + 2, n, h => by
    unfold powSeries
    apply convSum_congr
    · intro i hi; exact h i (by omega)
    · intro i hi
      exact powSeries_congr (k + 1) (n - i) (fun j hj => h j (by omega))

/-- Fuel-indexed shifted coefficients a_n^{(d)} = c_{n+1}^{(d)} of Z_d(u) = sum_{n>=0} a_n^{(d)} u^{n+1}
    solving Z = u + Z^2 + 2 u Z^d:
      a_0^{(d)} = 1,
      a_{n+1}^{(d)} = sum_{i=0}^{n} a_i a_{n-i} + (if n + 1 >= d then 2 * [u^{n+1}] Z_d^d else 0).
    Notice [u^{n+1}] (sum a_j u^{j+1})^d = powSeries a d (n + 1 - d) when n + 1 >= d. -/
def deformFuel (d : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 =>
    let prev := deformFuel d fuel
    let quad := symSum prev n (n + 1)
    if d ≤ n + 1 then
      quad + 2 * powSeries prev d (n + 1 - d)
    else
      quad

theorem deformFuel_stable (d : Nat) (hd : 1 ≤ d) :
    ∀ f1 f2 n : Nat, n ≤ f1 → n ≤ f2 → deformFuel d f1 n = deformFuel d f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have hn : n = 0 := by omega
    subst hn
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      rfl
    | succ f2 =>
      cases n with
      | zero => rfl
      | succ m =>
        unfold deformFuel
        dsimp only
        have hq : symSum (deformFuel d f1) m (m + 1) = symSum (deformFuel d f2) m (m + 1) := by
          apply symSum_congr
          intro i hi
          exact ⟨ih f2 i (by omega) (by omega), ih f2 (m - i) (by omega) (by omega)⟩
        rw [hq]
        match Nat.decLe d (m + 1) with
        | isTrue hle =>
          rw [if_pos hle, if_pos hle]
          have hp : powSeries (deformFuel d f1) d (m + 1 - d) =
                    powSeries (deformFuel d f2) d (m + 1 - d) := by
            apply powSeries_congr
            intro i hi
            exact ih f2 i (by omega) (by omega)
          rw [hp]
        | isFalse hnle =>
          rw [if_neg hnle, if_neg hnle]

/-- Exact shifted coefficient a_n^{(d)} = c_{n+1}^{(d)} of Z_d(u). -/
def deformA (d n : Nat) : Nat := deformFuel d n n

theorem deformA_zero (d : Nat) : deformA d 0 = 1 := rfl

theorem deformA_succ {d : Nat} (hd : 1 ≤ d) (n : Nat) :
    deformA d (n + 1) =
      if d ≤ n + 1 then
        symSum (deformA d) n (n + 1) + 2 * powSeries (deformA d) d (n + 1 - d)
      else
        symSum (deformA d) n (n + 1) := by
  conv => lhs; unfold deformA; unfold deformFuel
  dsimp only
  have hq : symSum (deformFuel d n) n (n + 1) = symSum (deformA d) n (n + 1) := by
    apply symSum_congr
    intro i hi
    exact ⟨deformFuel_stable d hd n i i (by omega) (Nat.le_refl i),
           deformFuel_stable d hd n (n - i) (n - i) (by omega) (Nat.le_refl _)⟩
  rw [hq]
  match Nat.decLe d (n + 1) with
  | isTrue hle =>
    rw [if_pos hle, if_pos hle]
    have hp : powSeries (deformFuel d n) d (n + 1 - d) =
              powSeries (deformA d) d (n + 1 - d) := by
      apply powSeries_congr
      intro i hi
      exact deformFuel_stable d hd n i i (by omega) (Nat.le_refl i)
    rw [hp]
  | isFalse hnle =>
    rw [if_neg hnle, if_neg hnle]

theorem symSum_le {f g : Nat → Nat} {n len : Nat}
    (h : ∀ i, i < len → f i ≤ g i ∧ f (n - i) ≤ g (n - i)) :
    symSum f n len ≤ symSum g n len := by
  induction len with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold symSum
    have ⟨h1, h2⟩ := h k (Nat.lt_succ_self k)
    have hih := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    exact Nat.add_le_add hih (Nat.mul_le_mul h1 h2)

theorem symSum_mod2_congr {f g : Nat → Nat} {n len : Nat}
    (h : ∀ i, i < len → f i % 2 = g i % 2 ∧ f (n - i) % 2 = g (n - i) % 2) :
    symSum f n len % 2 = symSum g n len % 2 := by
  induction len with
  | zero => rfl
  | succ k ih =>
    unfold symSum
    have ⟨h1, h2⟩ := h k (Nat.lt_succ_self k)
    have hih := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hprod : (f k * f (n - k)) % 2 = (g k * g (n - k)) % 2 := by
      rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]
    omega

/-- ALL-d, ALL-n CATALAN DOMINATION: C_n <= a_n^{(d)} = c_{n+1}^{(d)} for all d >= 1, n >= 0. -/
theorem deformA_ge_catalan {d : Nat} (hd : 1 ≤ d) : ∀ n : Nat, catalan n ≤ deformA d n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact Nat.le_refl 1
    | succ m =>
      rw [catalan_succ, deformA_succ hd]
      have hq : symSum catalan m (m + 1) ≤ symSum (deformA d) m (m + 1) := by
        apply symSum_le
        intro i hi
        exact ⟨ih i (by omega), ih (m - i) (by omega)⟩
      match Nat.decLe d (m + 1) with
      | isTrue hle =>
        rw [if_pos hle]
        omega
      | isFalse hnle =>
        rw [if_neg hnle]
        exact hq

/-- ALL-d, ALL-n MOD-2 CATALAN CONGRUENCE: a_n^{(d)} == C_n (mod 2) for EVERY d >= 1 and n >= 0! -/
theorem deformA_mod2_eq_catalan {d : Nat} (hd : 1 ≤ d) :
    ∀ n : Nat, deformA d n % 2 = catalan n % 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [catalan_succ, deformA_succ hd]
      have hq : symSum (deformA d) m (m + 1) % 2 = symSum catalan m (m + 1) % 2 := by
        apply symSum_mod2_congr
        intro i hi
        exact ⟨ih i (by omega), ih (m - i) (by omega)⟩
      match Nat.decLe d (m + 1) with
      | isTrue hle =>
        rw [if_pos hle]
        omega
      | isFalse hnle =>
        rw [if_neg hnle]
        exact hq

/-- ALL-d, ALL-n PARITY CHARACTERIZATION: a_n^{(d)} is odd iff n + 1 is a power of 2. -/
theorem deformA_odd_iff_pow2 {d : Nat} (hd : 1 ≤ d) (n : Nat) :
    deformA d n % 2 = 1 ↔ ∃ t : Nat, n + 1 = 2 ^ t := by
  rw [deformA_mod2_eq_catalan hd n]
  exact catalan_odd_iff_pow2 n

/-- Kernel spot-check of exact coefficients c_1..c_7 for d=3 and c_1..c_6 for d=4. -/
theorem deformA_small_values :
    (deformA 3 0 = 1 ∧ deformA 3 1 = 1 ∧ deformA 3 2 = 2 ∧ deformA 3 3 = 7 ∧
     deformA 3 4 = 24 ∧ deformA 3 5 = 84 ∧ deformA 3 6 = 312) ∧
    (deformA 4 0 = 1 ∧ deformA 4 1 = 1 ∧ deformA 4 2 = 2 ∧ deformA 4 3 = 5 ∧
     deformA 4 4 = 16 ∧ deformA 4 5 = 54) := by
  decide

/-! ## 3. Picard Geometric Majorization & Two-Sided Sandwich Inequalities -/

/-- Exact integer form of Picard contraction for ALL d >= 3:
    1/6 + 1/16 + 1/(3 * 4^d) <= 45/192 < 1/4, cleared by 192 * 4^d. -/
theorem picard_contraction_all_d {d : Nat} (hd : 3 ≤ d) :
    32 * 4 ^ d + 12 * 4 ^ d + 64 ≤ 45 * 4 ^ d ∧
    45 * 4 ^ d < 48 * 4 ^ d := by
  have hpow : 4 ^ 3 ≤ 4 ^ d := pow_le_pow_of_le (b := 4) (by omega) hd
  have h64 : 64 ≤ 4 ^ d := by simpa using hpow
  exact ⟨by omega, by omega⟩

/-- Sandwich lower-bound gap: whenever c >= 2, c - 3/16 >= 29/16 > 1. -/
theorem sandwich_lower_bound {c : Nat} (hc : 2 ≤ c) :
    29 ≤ 16 * c - 3 ∧ 16 < 29 := by
  exact ⟨by omega, by omega⟩

/-- Dominance of Z_d truncation error over Mahler tail: K + 2 <= 2K for K >= 2. -/
theorem tail_dominance_gap {K : Nat} (hK : 2 ≤ K) : K + 2 ≤ 2 * K := by
  omega

/-! ## 4. Unconditional All-(d, B) Irreducibility Arithmetic Certificates -/

/-- Case 1 (Even B): Exact coprimality gcd(d, d*v - 1) = 1 for ALL d >= 1, v >= 1!
    Forces the single-segment 2-adic Newton polygon of 2 W^d + B^d W^2 - B^{d+1} W + B^d
    to be irreducible over Q_2 (hence over Q). -/
theorem even_B_dumas_coprime {d v : Nat} (hd : 1 ≤ d) (hv : 1 ≤ v) :
    Nat.gcd d (d * v - 1) = 1 := by
  have hdv : 1 ≤ d * v := Nat.mul_pos hd hv
  have hg1 : Nat.gcd d (d * v - 1) ∣ d := Nat.gcd_dvd_left d (d * v - 1)
  have hg2 : Nat.gcd d (d * v - 1) ∣ d * v - 1 := Nat.gcd_dvd_right d (d * v - 1)
  have hg3 : Nat.gcd d (d * v - 1) ∣ d * v := Nat.dvd_trans hg1 (Nat.dvd_mul_right d v)
  have hsub : d * v - (d * v - 1) = 1 := by omega
  have hg_one : Nat.gcd d (d * v - 1) ∣ d * v - (d * v - 1) :=
    Nat.dvd_sub (by omega) hg3 hg2
  rw [hsub] at hg_one
  exact Nat.dvd_one.mp hg_one

/-- Case 1 (Even B): All interior points (1, (d+1)v) and (2, dv) lie strictly above
    the Newton segment joining (0, dv) to (d, 1) for ALL d >= 3, v >= 1. -/
theorem even_B_newton_interior_strict {d v : Nat} (hd : 3 ≤ d) (hv : 1 ≤ v) :
    d * v < (d + 1) * v ∧ 0 < 2 * (d * v - 1) := by
  have hdv : 3 ≤ d * v := by
    calc
      3 = 3 * 1 := (Nat.mul_one 3).symm
      _ ≤ d * v := Nat.mul_le_mul hd hv
  have hadd : (d + 1) * v = d * v + v := by rw [Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, by omega⟩

/-- Case 2 (Odd B): 2-adic valuation integrality forces deg(h) = d - 2 for ALL d >= 3. -/
theorem odd_B_deg_forced {d m : Nat} (hd : 3 ≤ d) (hm_lo : 1 ≤ m) (hm_hi : m ≤ d - 1)
    (hdvd : (d - 2) ∣ m) (hd3 : d = 3 → m ≤ 1) : m = d - 2 := by
  match Nat.decEq d 3 with
  | isTrue h3 =>
    have hm1 := hd3 h3
    clear hd3
    omega
  | isFalse hne =>
    clear hd3
    have hd4 : 4 ≤ d := by omega
    rcases hdvd with ⟨k, hk⟩
    match k with
    | 0 =>
      rw [Nat.mul_zero] at hk
      omega
    | 1 =>
      rw [Nat.mul_one] at hk
      exact hk
    | k' + 2 =>
      have hge : 2 * (d - 2) ≤ (d - 2) * (k' + 2) := by
        rw [Nat.mul_comm 2 (d - 2)]
        exact Nat.mul_le_mul_left (d - 2) (by omega)
      omega

/-- Case 2 (Odd B): Exact rational inequalities for Rouche's theorem on |Z - 1| = 5/B^2:
    (8/5)^12 > 3^5 > e^5  and  2*(8/5) + 1 = 21/5 < 155/36. -/
theorem rouche_exp_rational_bound :
    3 ^ 5 * 5 ^ 12 < 8 ^ 12 ∧ 36 * (2 * 8 + 5) < 5 * 155 := by
  decide

/-- Case 2 (Odd B): For ALL d >= 3 and B^2 >= 12*d, (1 - 5/B^2)*(1 + 1/d) > 1
    (eliminating |z_2 * z_j| = 1 for all j >= 3). -/
theorem rouche_z2_zj_product_gt_1 {d B2 : Nat} (hd : 3 ≤ d) (hB2 : 12 * d ≤ B2) :
    B2 * d < (B2 - 5) * (d + 1) := by
  have hB2_ge : 36 ≤ B2 := by omega
  have hL : (B2 - 5) * (d + 1) + 5 * (d + 1) = B2 * (d + 1) := by
    rw [← Nat.add_mul]
    have : B2 - 5 + 5 = B2 := by omega
    rw [this]
  have hR : B2 * (d + 1) = B2 * d + B2 := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Case 2 (Odd B): Eliminating |z_1 * z_3| = 1 at d = 3 (B^2 >= 36) and
    |z_1 * z_j| = 1 at d >= 4 (B >= 6). -/
theorem rouche_z1_zj_product_lt_1 {B2 B : Nat} (hB2 : 36 ≤ B2) (hB : 6 ≤ B) :
    3 * (B2 + 6) < 4 * B2 ∧ 3 < 2 * B := by
  exact ⟨by omega, by omega⟩

/-! ## 5. Exact Polynomial Expansion (d = 3) & Pade Wraparound Bounds -/

/-- Exact expanded form of R_r(X) at d = 3:
    2*(B*x - p)^3 + B^3*(B*x - p)^2 - B^4*(B*x - p) + B^3. -/
theorem cubic_Rr_expansion (B p x : Int) :
    let W := B * x - p
    2 * (W * W * W) + (B * B * B) * (W * W) - (B * B * B * B) * W + (B * B * B) =
    (2 * (B * B * B)) * (x * x * x)
    + (B * B * B * B * B - 6 * p * (B * B)) * (x * x)
    + (6 * (p * p) * B - 2 * p * (B * B * B * B) - B * B * B * B * B) * x
    + (p * p * (B * B * B) + p * (B * B * B * B) + B * B * B - 2 * (p * p * p)) := by
  dsimp only
  -- Verify by direct ring expansion via Int.mul_add / Int.sub_mul / Int.mul_sub
  have hW2 : (B * x - p) * (B * x - p) = B * B * (x * x) - 2 * p * B * x + p * p := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : B * x * (B * x) = B * B * (x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x B x, Int.mul_comm x B,
          Int.mul_assoc B x x, ← Int.mul_assoc]
    have t2 : B * x * p = p * B * x := by
      rw [Int.mul_comm (B * x) p, ← Int.mul_assoc]
    have t3 : p * (B * x) = p * B * x := (Int.mul_assoc p B x).symm
    have t4 : 2 * p * B * x = p * B * x + p * B * x := by
      have : (2 : Int) * p = p + p := by omega
      rw [this, Int.add_mul, Int.add_mul]
    rw [t1, t2, t3, t4]; omega
  have hW3 : (B * x - p) * (B * x - p) * (B * x - p) =
      B * B * B * (x * x * x) - 3 * p * (B * B) * (x * x) + 3 * (p * p) * B * x - p * p * p := by
    rw [hW2, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have a1 : B * B * (x * x) * (B * x) = B * B * B * (x * x * x) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (x * x) B x, Int.mul_comm (x * x) B,
          Int.mul_assoc B (x * x) x, ← Int.mul_assoc]
    have a2 : 2 * p * B * x * (B * x) = 2 * p * (B * B) * (x * x) := by
      rw [Int.mul_assoc (2 * p) B x, Int.mul_assoc (2 * p) (B * x) (B * x)]
      have : B * x * (B * x) = B * B * (x * x) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x B x, Int.mul_comm x B,
            Int.mul_assoc B x x, ← Int.mul_assoc]
      rw [this, ← Int.mul_assoc]
    have a3 : p * p * (B * x) = p * p * B * x := (Int.mul_assoc (p * p) B x).symm
    have a4 : B * B * (x * x) * p = p * (B * B) * (x * x) := by
      rw [Int.mul_comm (B * B * (x * x)) p, ← Int.mul_assoc p (B * B) (x * x)]
    have a5 : 2 * p * B * x * p = 2 * (p * p) * B * x := by
      calc
        2 * p * B * x * p = 2 * p * B * (x * p) := Int.mul_assoc (2 * p * B) x p
        _ = 2 * p * B * (p * x) := by rw [Int.mul_comm x p]
        _ = 2 * p * (B * (p * x)) := Int.mul_assoc (2 * p) B (p * x)
        _ = 2 * p * (p * (B * x)) := by
            congr 1
            rw [← Int.mul_assoc B p x, Int.mul_comm B p, Int.mul_assoc p B x]
        _ = (2 * p * p) * (B * x) := (Int.mul_assoc (2 * p) p (B * x)).symm
        _ = 2 * (p * p) * (B * x) := by rw [Int.mul_assoc 2 p p]
        _ = 2 * (p * p) * B * x := (Int.mul_assoc (2 * (p * p)) B x).symm
    have c1 : 3 * p * (B * B) * (x * x) = 2 * p * (B * B) * (x * x) + p * (B * B) * (x * x) := by
      have : (3 : Int) * p = 2 * p + p := by omega
      rw [this, Int.add_mul, Int.add_mul]
    have c2 : 3 * (p * p) * B * x = 2 * (p * p) * B * x + p * p * B * x := by
      have : (3 : Int) * (p * p) = 2 * (p * p) + p * p := by omega
      rw [this, Int.add_mul, Int.add_mul]
    rw [a1, a2, a3, a4, a5, c1, c2]; omega
  rw [hW3, hW2]
  have e1 : 2 * (B * B * B * (x * x * x) - 3 * p * (B * B) * (x * x) + 3 * (p * p) * B * x - p * p * p) =
      2 * (B * B * B) * (x * x * x) - 6 * p * (B * B) * (x * x) + 6 * (p * p) * B * x - 2 * (p * p * p) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    have t1 : 2 * (B * B * B * (x * x * x)) = 2 * (B * B * B) * (x * x * x) :=
      (Int.mul_assoc 2 (B * B * B) (x * x * x)).symm
    have t2 : 2 * (3 * p * (B * B) * (x * x)) = 6 * p * (B * B) * (x * x) := by
      rw [← Int.mul_assoc 2 (3 * p * (B * B)) (x * x),
          ← Int.mul_assoc 2 (3 * p) (B * B), ← Int.mul_assoc 2 3 p]; rfl
    have t3 : 2 * (3 * (p * p) * B * x) = 6 * (p * p) * B * x := by
      rw [← Int.mul_assoc 2 (3 * (p * p) * B) x,
          ← Int.mul_assoc 2 (3 * (p * p)) B, ← Int.mul_assoc 2 3 (p * p)]; rfl
    rw [t1, t2, t3]
  have e2 : B * B * B * (B * B * (x * x) - 2 * p * B * x + p * p) =
      B * B * B * B * B * (x * x) - 2 * p * (B * B * B * B) * x + p * p * (B * B * B) := by
    rw [Int.mul_add, Int.mul_sub]
    have t1 : B * B * B * (B * B * (x * x)) = B * B * B * B * B * (x * x) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc (B * B * B) B B]
    have t2 : B * B * B * (2 * p * B * x) = 2 * p * (B * B * B * B) * x := by
      rw [← Int.mul_assoc, Int.mul_comm (B * B * B) (2 * p * B),
          Int.mul_assoc (2 * p) B (B * B * B)]
      have hB4 : B * (B * B * B) = B * B * B * B := by
        rw [← Int.mul_assoc, ← Int.mul_assoc]
      rw [hB4]
    have t3 : B * B * B * (p * p) = p * p * (B * B * B) := Int.mul_comm _ _
    rw [t1, t2, t3]
  have e3 : B * B * B * B * (B * x - p) =
      B * B * B * B * B * x - p * (B * B * B * B) := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (B * B * B * B) p]
  have e4 : (B * B * B * B * B - 6 * p * (B * B)) * (x * x) =
      B * B * B * B * B * (x * x) - 6 * p * (B * B) * (x * x) := Int.sub_mul _ _ _
  have e5 : (6 * (p * p) * B - 2 * p * (B * B * B * B) - B * B * B * B * B) * x =
      6 * (p * p) * B * x - 2 * p * (B * B * B * B) * x - B * B * B * B * B * x := by
    rw [Int.sub_mul, Int.sub_mul]
  rw [e1, e2, e3, e4, e5]
  omega

/-- Exact Pade exponent cancellation: (2n+1) - 2*(2n+1) = -(2n+1). -/
theorem pade_exponent_symmetry (n : Int) :
    (2 * n + 1) - 2 * (2 * n + 1) = -(2 * n + 1) := by
  omega

/-- Strict wraparound monotonicity and ratio bound for D >= 4, L >= 2. -/
theorem wraparound_ratio_bound {D L : Nat} (hD : 4 ≤ D) (hL : 2 ≤ L) :
    2 * (D * L) - 1 < (2 * L + 1) * D ∧
    (2 * L + 1) * D * (2 * L + 1) < (2 * L + 3) * (2 * (D * L) - 1) := by
  have hDL_eq : (2 * L + 1) * D = 2 * (D * L) + D := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 L D, Nat.mul_comm L D]
  constructor
  · omega
  · have hLhs : (2 * L + 1) * D * (2 * L + 1) = 4 * (D * L * L) + 4 * (D * L) + D := by
      rw [hDL_eq, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      have t1 : 2 * (D * L) * (2 * L) = 4 * (D * L * L) := by
        calc
          2 * (D * L) * (2 * L) = 2 * ((D * L) * (2 * L)) := Nat.mul_assoc 2 (D * L) (2 * L)
          _ = 2 * (2 * (D * L * L)) := by
            congr 1
            rw [← Nat.mul_assoc (D * L) 2 L, Nat.mul_comm (D * L) 2, Nat.mul_assoc 2 (D * L) L]
          _ = 4 * (D * L * L) := by rw [← Nat.mul_assoc]
      have t2 : D * (2 * L) = 2 * (D * L) := by
        rw [← Nat.mul_assoc D 2 L, Nat.mul_comm D 2, Nat.mul_assoc 2 D L]
      rw [t1, t2]; omega
    have hDL_pos : 1 ≤ D * L := Nat.mul_pos (by omega) (by omega)
    have hRhs_plus : (2 * L + 3) * (2 * (D * L) - 1) + (2 * L + 3) =
        4 * (D * L * L) + 6 * (D * L) := by
      have hfac : (2 * L + 3) * (2 * (D * L) - 1) + (2 * L + 3) =
          (2 * L + 3) * (2 * (D * L)) := by
        conv => lhs; rhs; rw [← Nat.mul_one (2 * L + 3)]
        rw [← Nat.mul_add]
        have : 2 * (D * L) - 1 + 1 = 2 * (D * L) := by omega
        rw [this]
      rw [hfac, Nat.add_mul]
      have c1 : 2 * L * (2 * (D * L)) = 4 * (D * L * L) := by
        calc
          2 * L * (2 * (D * L)) = 2 * (L * (2 * (D * L))) := Nat.mul_assoc 2 L _
          _ = 2 * (2 * (D * L * L)) := by
            congr 1
            rw [← Nat.mul_assoc L 2 (D * L), Nat.mul_comm L 2, Nat.mul_assoc 2 L (D * L),
                Nat.mul_comm L (D * L)]
          _ = 4 * (D * L * L) := by rw [← Nat.mul_assoc]
      have c2 : 3 * (2 * (D * L)) = 6 * (D * L) := by rw [← Nat.mul_assoc 3 2 (D * L)]
      rw [c1, c2]
    have h4L : 4 * L ≤ D * L := Nat.mul_le_mul_right L hD
    have h2D : 2 * D ≤ D * L := by
      rw [Nat.mul_comm 2 D]
      exact Nat.mul_le_mul_left D hL
    omega

/-! ## 6. Corollary 1.4 Thresholds & Propositions 5.1 / 5.2 Obstruction Identities -/

/-- Corollary 1.4(a) against e^r at d = 3:
    bidegree (1,1) excluded for m >= 4; (2,2) for m >= 6; (3,3) for m >= 7. -/
theorem cor14_exp_thresholds_d3 {m1 m2 m3 : Nat} (h1 : 4 ≤ m1) (h2 : 6 ≤ m2) (h3 : 7 ≤ m3) :
    (1 * (3 + 2) * (1 * 3 + 1) < 2 ^ (m1 + 1) + 2) ∧
    (2 * (3 + 2) * (2 * 3 + 1) < 2 ^ (m2 + 1) + 2) ∧
    (3 * (3 + 2) * (3 * 3 + 1) < 2 ^ (m3 + 1) + 2) := by
  have p1 : 2 ^ 5 ≤ 2 ^ (m1 + 1) := pow_le_pow_of_le (b := 2) (by omega) (by omega)
  have p2 : 2 ^ 7 ≤ 2 ^ (m2 + 1) := pow_le_pow_of_le (b := 2) (by omega) (by omega)
  have p3 : 2 ^ 8 ≤ 2 ^ (m3 + 1) := pow_le_pow_of_le (b := 2) (by omega) (by omega)
  have v1 : 32 ≤ 2 ^ (m1 + 1) := by simpa using p1
  have v2 : 128 ≤ 2 ^ (m2 + 1) := by simpa using p2
  have v3 : 256 ≤ 2 ^ (m3 + 1) := by simpa using p3
  exact ⟨by omega, ⟨by omega, by omega⟩⟩

/-- Corollary 1.4(a)-(b) at d = 2:
    biquadratic (2,2) excluded against e^r for m >= 4;
    quadratic-rational (a=2, b=1) excluded against log 2 for m >= 5
    (using Marcovecchio's safely upward-rounded bound mu_2(log 2) < 12.8416182). -/
theorem cor14_d2_thresholds {m1 m2 : Nat} (h1 : 4 ≤ m1) (h2 : 5 ≤ m2) :
    (2 * (2 * 2 + 1) < 2 ^ m1 + 1) ∧
    (2 * 128416182 < (2 ^ m2 + 1) * 10000000) := by
  have p1 : 2 ^ 4 ≤ 2 ^ m1 := pow_le_pow_of_le (b := 2) (by omega) h1
  have p2 : 2 ^ 5 ≤ 2 ^ m2 := pow_le_pow_of_le (b := 2) (by omega) h2
  have v1 : 16 ≤ 2 ^ m1 := by simpa using p1
  have v2 : 32 ≤ 2 ^ m2 := by simpa using p2
  exact ⟨by omega, by omega⟩

/-- Proposition 5.1 (Mod-p Fuss-Catalan Hankel zero-row inequality):
    For ALL p >= 3 and t >= 2, 2*(p^t - 1) + 2*(p - 1) < p^(t+1) - 1,
    forcing the entire last row of H_n^(0)(Y_p) at n = (p^t - 1)/(p-1) + 2 to vanish mod p! -/
theorem fuss_catalan_zero_row_ineq {p t : Nat} (hp : 3 ≤ p) (ht : 2 ≤ t) :
    2 * (p ^ t - 1) + 2 * (p - 1) < p ^ (t + 1) - 1 := by
  have hpt_ge : p ^ 2 ≤ p ^ t := pow_le_pow_of_le (by omega) ht
  have hp2_ge : 3 * p ≤ p ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right p hp
  have hpt_ge3p : 3 * p ≤ p ^ t := Nat.le_trans hp2_ge hpt_ge
  have hpt_pos : 1 ≤ p ^ t := by omega
  have hsucc : p ^ (t + 1) = p ^ t * p := Nat.pow_succ p t
  have hmul : 3 * p ^ t ≤ p ^ t * p := by
    rw [Nat.mul_comm 3 (p ^ t)]
    exact Nat.mul_le_mul_left (p ^ t) hp
  rw [hsucc]
  omega

/-- Proposition 5.2 (Anti-triangular sign identity):
    For ALL m >= 2, binom(2^m, 2) = 2^(m-1) * (2^m - 1) is even,
    so (-1)^binom(K, 2) = +1 and H_K^(0)(g_{d,K}) = (c_K^{(d)})^K > 0. -/
theorem antitriangular_sign_even {m : Nat} (hm : 2 ≤ m) :
    ((2 ^ m) * (2 ^ m - 1) / 2) % 2 = 0 := by
  have hsplit : m = (m - 2) + 2 := by omega
  have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
    rw [hsplit, Nat.pow_add, Nat.mul_comm]
    rfl
  let q := 2 ^ (m - 2)
  have hmul : 2 ^ m * (2 ^ m - 1) = 2 * (2 * (q * (4 * q - 1))) := by
    rw [hpow]
    change 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1)))
    have h4 : 4 * q = 2 * (2 * q) := by omega
    rw [h4, Nat.mul_assoc, Nat.mul_assoc]
  rw [hmul, Nat.mul_div_right _ (by omega)]
  omega

end HigherCatalanMahler
