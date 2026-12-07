/-
  MahlerRigidityCore.lean
  Standalone pure-`Init` Lean 4.16.0 formalization (ZERO Mathlib, ZERO `sorry`,
  ZERO `Classical.choice`, ZERO `native_decide`) of the algebraic, arithmetic,
  and combinatorial core theorems for:
    "Algebraic-Group Orbit Lifting, Unit Group Characterization, and
     Affine Variety Rigidity in the Ring of Mahler-Function Values"
-/

namespace MahlerRigidityCore

/-! ## Section 1: Torsion-Shift Vanishing Theorem on O_beta

In `Mod_sigma^{free}(O_beta)`, any morphism `f : M_1 -> M_2` induces an
isomorphism `sigma*(coker f) ~= coker f`, whose primary length sequence
`L(k) = length(T_k)` at maximal ideals `m_k = (z - beta^{q^k})` satisfies
`L(k) = L(k + 1)` for all `k` and `L(k) = 0` for all sufficiently large `k`.
Hence `T = 0` and `coker f` is automatically torsion-free (hence free).
-/

theorem shift_const_add (L : Nat → Nat) (hshift : ∀ k, L k = L (k + 1)) :
    ∀ k d, L k = L (k + d) := by
  intro k d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih]
    exact hshift (k + d)

theorem torsion_shift_vanishing
    (L : Nat → Nat)
    (hshift : ∀ k, L k = L (k + 1))
    (hfin : ∃ K, ∀ k, K ≤ k → L k = 0) :
    ∀ k, L k = 0 := by
  rcases hfin with ⟨K, hK⟩
  intro k
  have h1 : L k = L (k + K) := shift_const_add L hshift k K
  have hle : K ≤ k + K := Nat.le_add_left K k
  rw [h1]
  exact hK (k + K) hle

/-! ## Section 2: Constant sigma_q-Invariant Power Series Theorem

If `q >= 2` and `h(z) = sum_{n >= 0} c_n z^n` satisfies `h(z^q) = h(z)`, then
comparing coefficients yields:
  (1) `c(q * n) = c(n)` for all `n >= 1`,
  (2) `c(n) = 0` whenever `n % q != 0`.
By strong induction on `n`, every coefficient `c(n)` with `n >= 1` vanishes,
so `h(z) = c_0` is constant.
-/

theorem sigma_fixed_series_constant
    (q : Nat) (hq : 2 ≤ q) (c : Nat → Int)
    (hscale : ∀ m, 1 ≤ m → c (q * m) = c m)
    (hmod : ∀ n, 1 ≤ n → n % q ≠ 0 → c n = 0) :
    ∀ n, 1 ≤ n → c n = 0 := by
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih hk1
  if hdiv : k % q = 0 then
    let m := k / q
    have hkm : q * m = k := by
      have hdm := Nat.div_add_mod k q
      rw [hdiv, Nat.add_zero] at hdm
      exact hdm
    have hm1 : 1 ≤ m := by
      cases hm : m with
      | zero =>
        rw [hm, Nat.mul_zero] at hkm
        omega
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hlt : m < k := by
      have h2m : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq
      have hm_lt_2m : m < 2 * m := by omega
      rw [← hkm]
      exact Nat.lt_of_lt_of_le hm_lt_2m h2m
    have hcm : c m = 0 := ih m hlt hm1
    rw [← hkm]
    rw [hscale m hm1]
    exact hcm
  else
    exact hmod k hk1 hdiv

/-! ## Section 3: Backward-Tree Mod-m Obstruction (TM(alpha)^{1/m} not in M_{2,alpha})

Along a backward `2^t`-tree rooted at `zeta` (respectively `1`), a rational
function `u` has valuations `v : Nat -> Int` satisfying `v(n) == v(n+1) (mod m)`
for all `n >= 0` and `v(n) = 0` for all `n >= N`. Therefore `v(0) == 0 (mod m)`.
Combined with `ord_zeta(P_t) = 1` and `1 + v_zeta == v_1 (mod m)`, we obtain
`1 == 0 (mod m)`, contradicting `m >= 2`.
-/

theorem backward_tree_mod_zero
    (m : Int) (v : Nat → Int)
    (hstep : ∀ n, v n % m = v (n + 1) % m)
    (hfin : ∃ N, ∀ n, N ≤ n → v n = 0) :
    v 0 % m = 0 % m := by
  rcases hfin with ⟨N, hN⟩
  have hwalk : ∀ d, v 0 % m = v d % m := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [ih]
      exact hstep d
  rw [hwalk N, hN N (Nat.le_refl N)]

theorem backward_tree_no_root
    (m : Int) (hm : 2 ≤ m)
    (v_zeta v_one : Nat → Int)
    (hstep_z : ∀ n, v_zeta n % m = v_zeta (n + 1) % m)
    (hfin_z : ∃ N, ∀ n, N ≤ n → v_zeta n = 0)
    (hstep_1 : ∀ n, v_one n % m = v_one (n + 1) % m)
    (hfin_1 : ∃ N, ∀ n, N ≤ n → v_one n = 0)
    (hrel : (1 + v_zeta 0) % m = v_one 0 % m) :
    False := by
  have hz : v_zeta 0 % m = 0 := by
    have h := backward_tree_mod_zero m v_zeta hstep_z hfin_z
    simpa using h
  have h1 : v_one 0 % m = 0 := by
    have h := backward_tree_mod_zero m v_one hstep_1 hfin_1
    simpa using h
  have h1mod : (1 + v_zeta 0) % m = (1 % m + v_zeta 0 % m) % m := Int.add_emod 1 (v_zeta 0) m
  rw [hz, Int.add_zero] at h1mod
  have h1_eq : 1 % m = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1_eq, h1_eq] at h1mod
  rw [h1mod, h1] at hrel
  omega

/-! ## Section 4: Curve Euler Characteristic Trichotomy & Riemann-Hurwitz Bound

For an irreducible affine curve `C` with normalization `C~ = Cbar \ S` of
genus `g >= 0` and `s = |S| >= 1` punctures, `chi(C~) = 2 - 2g - s`.
-/

def eulerChar (g s : Nat) : Int :=
  2 - 2 * (g : Int) - (s : Int)

theorem euler_char_neg_iff (g s : Nat) (hs : 1 ≤ s) :
    eulerChar g s < 0 ↔ (2 ≤ g ∨ (g = 1 ∧ 1 ≤ s) ∨ (g = 0 ∧ 3 ≤ s)) := by
  unfold eulerChar
  constructor
  · intro h
    cases g with
    | zero =>
      right; right
      exact ⟨rfl, by omega⟩
    | succ g1 =>
      cases g1 with
      | zero =>
        right; left
        exact ⟨rfl, hs⟩
      | succ g2 =>
        left
        omega
  · intro h
    rcases h with hg | ⟨hg, hs1⟩ | ⟨hg, hs3⟩
    · omega
    · subst hg; omega
    · subst hg; omega

theorem euler_char_zero_iff (g s : Nat) (hs : 1 ≤ s) :
    eulerChar g s = 0 ↔ (g = 0 ∧ s = 2) := by
  unfold eulerChar
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro ⟨hg, hs2⟩; subst hg; subst hs2; omega

theorem euler_char_pos_iff (g s : Nat) (hs : 1 ≤ s) :
    0 < eulerChar g s ↔ (g = 0 ∧ s = 1) := by
  unfold eulerChar
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro ⟨hg, hs1⟩; subst hg; subst hs1; omega

theorem fermat_euler_char_neg (d : Nat) (hd : 3 ≤ d) :
    eulerChar ((d - 1) * (d - 2) / 2) d < 0 := by
  unfold eulerChar
  have hmul : 2 * ((d - 1) * (d - 2) / 2) = (d - 1) * (d - 2) := by
    have hpair : (d - 1) * (d - 2) % 2 = 0 := by
      cases Nat.mod_two_eq_zero_or_one (d - 1) with
      | inl h =>
        have hmod2 : ((d - 1) * (d - 2)) % 2 = ((d - 1) % 2 * ((d - 2) % 2)) % 2 := Nat.mul_mod _ _ 2
        rw [hmod2, h, Nat.zero_mul]
      | inr h =>
        have h2 : (d - 2) % 2 = 0 := by omega
        have hmod2 : ((d - 1) * (d - 2)) % 2 = ((d - 1) % 2 * ((d - 2) % 2)) % 2 := Nat.mul_mod _ _ 2
        rw [hmod2, h2, Nat.mul_zero]
    have hdm := Nat.div_add_mod ((d - 1) * (d - 2)) 2
    rw [hpair, Nat.add_zero] at hdm
    exact hdm
  have hge : 2 ≤ (d - 1) * (d - 2) := by
    have h1 : 2 ≤ d - 1 := by omega
    have h2 : 1 ≤ d - 2 := by omega
    calc 2 = 2 * 1 := by rfl
      _ ≤ (d - 1) * (d - 2) := Nat.mul_le_mul h1 h2
  omega

/-- Riemann-Hurwitz bound for cyclic covers `Y^{d1} = P1(X)` of `G_m`:
    if ramification index `e >= 2` divides `d1 >= 2`, then the contribution
    `d1 - d1 / e` at the ramified point `a_1 in G_m` is at least `1`, forcing
    `chi(C~) <= -(d1 - d1/e) < 0`. -/
theorem riemann_hurwitz_radical_neg (d1 e : Nat) (hd1 : 2 ≤ d1) (he : 2 ≤ e)
    (hdiv : e ∣ d1) :
    (0 : Int) < ((d1 : Int) - ((d1 / e : Nat) : Int)) := by
  rcases hdiv with ⟨q, hq⟩
  have hq_pos : 1 ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq
      omega
    · omega
  have hdiv_eq : d1 / e = q := by
    rw [hq]
    exact Nat.mul_div_right q (by omega)
  rw [hdiv_eq]
  have hle : 2 * q ≤ e * q := Nat.mul_le_mul_right q he
  omega

/-! ## Section 5: Exact Bezout / Mobius Algebraic Identities

Cleared-denominator polynomial identities backing Theorem on Rational Functions
and Sharp Mobius Trichotomy (`|S(xi)| <= 2`).
-/

theorem mobius_two_pole_cleared (xi a1 a2 : Int) :
    ((a1 - a2) + (xi - a1)) * ((a1 - a2) - (xi - a2)) = -((xi - a1) * (xi - a2)) := by
  have h1 : (a1 - a2) + (xi - a1) = xi - a2 := by omega
  have h2 : (a1 - a2) - (xi - a2) = a1 - xi := by omega
  rw [h1, h2]
  have h3 : a1 - xi = -(xi - a1) := by omega
  rw [h3, Int.mul_neg, Int.mul_comm (xi - a2) (xi - a1)]

theorem mobius_three_pole_linear (xi a1 a2 a3 : Int) :
    (a2 - a3) * (xi - a1) + (a3 - a1) * (xi - a2) + (a1 - a2) * (xi - a3) = 0 := by
  have e1 : (a2 - a3) * (xi - a1) = a2 * xi - a2 * a1 - a3 * xi + a3 * a1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2 : (a3 - a1) * (xi - a2) = a3 * xi - a3 * a2 - a1 * xi + a1 * a2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e3 : (a1 - a2) * (xi - a3) = a1 * xi - a1 * a3 - a2 * xi + a2 * a3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [e1, e2, e3]
  have c12 : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
  have c23 : a3 * a2 = a2 * a3 := Int.mul_comm a3 a2
  have c31 : a1 * a3 = a3 * a1 := Int.mul_comm a1 a3
  omega

theorem puncture_bound_three_is_hyperbolic (s : Nat) (hs : 3 ≤ s) :
    eulerChar 0 s < 0 := by
  unfold eulerChar
  omega

/-! ## Section 6: Affine Fermat Partition Obstruction (k = 3, d >= 7)

Formalizes the combinatorial impossibility of partitioning `{1, 2, 3}` into
`I_0 \sqcup I_1 \sqcup ...` where:
  - Block label `0` means constant/algebraic (`I_0`), and `I_0` must be nonempty
    (because `sum_{i in I_0} a_i x_i^d = 1 != 0`);
  - Every positive block `m >= 1` that appears must have cardinality `>= 2`;
  - Coordinates `1` and `2` are transcendental (so label `!= 0`) and algebraically
    independent / non-proportional (so `label 1 != label 2`).
-/

structure FermatPartition3 where
  lbl1 : Nat
  lbl2 : Nat
  lbl3 : Nat
  h_I0_nonempty : lbl1 = 0 ∨ lbl2 = 0 ∨ lbl3 = 0
  h_block_ge2 : ∀ m, 1 ≤ m →
    ((if lbl1 = m then 1 else 0) +
     (if lbl2 = m then 1 else 0) +
     (if lbl3 = m then 1 else 0)) = 0 ∨
    2 ≤ ((if lbl1 = m then 1 else 0) +
         (if lbl2 = m then 1 else 0) +
         (if lbl3 = m then 1 else 0))

theorem fermat_k3_partition_obstruction
    (P : FermatPartition3)
    (h1_trans : P.lbl1 ≠ 0)
    (h2_trans : P.lbl2 ≠ 0)
    (h12_indep : P.lbl1 ≠ P.lbl2) :
    False := by
  have h3_zero : P.lbl3 = 0 := by
    rcases P.h_I0_nonempty with h | h | h
    · exact False.elim (h1_trans h)
    · exact False.elim (h2_trans h)
    · exact h
  have h1_pos : 1 ≤ P.lbl1 := by omega
  have hblk := P.h_block_ge2 P.lbl1 h1_pos
  have hif1 : (if P.lbl1 = P.lbl1 then 1 else 0) = 1 := if_pos rfl
  have hif2 : (if P.lbl2 = P.lbl1 then 1 else 0) = 0 := if_neg (Ne.symm h12_indep)
  have hif3 : (if P.lbl3 = P.lbl1 then 1 else 0) = 0 := by
    rw [h3_zero]
    exact if_neg (Ne.symm h1_trans)
  rw [hif1, hif2, hif3] at hblk
  omega

-- =============================================================================
-- SECTION 5: COMPOSITE-q FACTORIZATION & CYCLOTOMIC TWIST KILL (LEMMA 4.1 FIXES)
-- =============================================================================

/-- Lemma 4.1 fix (part 1, composite `q`):
    Every positive integer `D >= 1` factors as `D = D_q * d` with `Nat.gcd d q = 1`
    and `D_q ∣ q ^ k` for some `k : Nat` (so `u^{1/D_q} in K_infty` even for composite `q`,
    e.g., `q = 6, D = 2`). Proved constructively without `Classical.choice`. -/
theorem composite_q_factorization_coprime (q : Nat) :
    ∀ D : Nat, 1 ≤ D → ∃ Dq d k : Nat, D = Dq * d ∧ Nat.gcd d q = 1 ∧ Dq ∣ q ^ k := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hD
    let g := Nat.gcd D q
    by_cases hg : g = 1
    · exact ⟨1, D, 0, by simp, hg, by simp⟩
    · have hg_dvd_D : g ∣ D := Nat.gcd_dvd_left D q
      have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right D q
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
      have hg_ge2 : 2 ≤ g := by omega
      rcases hg_dvd_D with ⟨D', hD'⟩
      have hD'_pos : 1 ≤ D' := by
        cases D' with
        | zero => simp at hD'; omega
        | succ _ => omega
      have hD'_lt : D' < D := by
        have h2 : 2 * D' ≤ g * D' := Nat.mul_le_mul_right D' hg_ge2
        omega
      rcases ih D' hD'_lt hD'_pos with ⟨Dq', d, k', hfac, hcop, hdvd⟩
      refine ⟨g * Dq', d, k' + 1, ?_, hcop, ?_⟩
      · rw [hD', hfac, Nat.mul_assoc]
      · rw [Nat.pow_succ, Nat.mul_comm (q ^ k') q]
        exact Nat.mul_dvd_mul hg_dvd_q hdvd

/-- Geometric sum `sum_{j=0}^{n-1} a^j` over `Nat`. -/
def geomSum (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum a n + a ^ n

private theorem geomSum_add_mod (a d m n : Nat) (hm : a ^ m % d = 1 % d) :
    geomSum a (m + n) % d = (geomSum a m + geomSum a n) % d := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    have hpow : a ^ (m + n) % d = a ^ n % d := by
      rw [Nat.pow_add, Nat.mul_mod, hm, ← Nat.mul_mod, Nat.one_mul]
    calc geomSum a (m + (n + 1)) % d
        = (geomSum a (m + n) + a ^ (m + n)) % d := rfl
      _ = (geomSum a (m + n) % d + a ^ (m + n) % d) % d := Nat.add_mod _ _ _
      _ = ((geomSum a m + geomSum a n) % d + a ^ n % d) % d := by rw [ih, hpow]
      _ = (geomSum a m + geomSum a n + a ^ n) % d := by rw [← Nat.add_mod]
      _ = (geomSum a m + (geomSum a n + a ^ n)) % d := by rw [Nat.add_assoc]
      _ = (geomSum a m + geomSum a (n + 1)) % d := rfl

private theorem geomSum_mul_mod (a d e : Nat) (he : a ^ e % d = 1 % d) :
    ∀ c : Nat, geomSum a (c * e) % d = (c * geomSum a e) % d
  | 0 => by simp [geomSum]
  | c + 1 => by
    have hmul : (c + 1) * e = e + c * e := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul, geomSum_add_mod a d e (c * e) he, Nat.add_mod, geomSum_mul_mod a d e he c,
        ← Nat.add_mod, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem pow_mod_one_of_mod_one (a d : Nat) (ha : a % d = 1 % d) :
    ∀ t : Nat, a ^ t % d = 1 % d
  | 0 => by simp
  | t + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_mod_one_of_mod_one a d ha t, ha, ← Nat.mul_mod, Nat.one_mul]

/-- Lemma 4.1 fix (part 2, killing the `d`-th root-of-unity twist `sigma_{q^t}(w) = zeta * w^{q^t}`):
    Whenever `q^e ≡ 1 (mod d)` (e.g., `e = phi(d)` by Euler's theorem since `gcd(d, q) = 1`),
    replacing `t` by `t' = t * (d * e)` makes `sum_{j=0}^{d*e - 1} (q^t)^j ≡ 0 (mod d)`,
    so the accumulated root-of-unity factor `zeta^{sum_{j=0}^{de-1} q^{jt}} = 1` identically! -/
theorem cyclotomic_twist_kill_mod_d (q t d e : Nat) (he : q ^ e % d = 1 % d) :
    geomSum (q ^ t) (d * e) % d = 0 := by
  have hae : (q ^ t) ^ e % d = 1 % d := by
    rw [← Nat.pow_mul, Nat.mul_comm t e, Nat.pow_mul]
    exact pow_mod_one_of_mod_one (q ^ e) d he t
  rw [geomSum_mul_mod (q ^ t) d e hae d]
  exact Nat.mul_mod_right d (geomSum (q ^ t) e)

end MahlerRigidityCore

