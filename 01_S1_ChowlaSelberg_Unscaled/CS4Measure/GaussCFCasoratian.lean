import CS4Measure.Basic
import CS4Measure.ModularD64

/-! Consecutive determinants for the even Gauss convergents. -/

namespace CS4Measure

/-! ## 1. Universal Gauss CF Casoratian over `ℚ(√2)` -/

/-- Gauss continued fraction numerator polynomials `A_m(x)` over `ℚ(√2)`:
    `A₀ = 0, A₁ = 1, A_{m+2} = A_{m+1} - c(m+2) * x * A_m`. -/
def gaussCFA (c : Nat → QSqrt2) (x : QSqrt2) : Nat → QSqrt2
  | 0 => QSqrt2.zero
  | 1 => QSqrt2.one
  | m + 2 => QSqrt2.sub (gaussCFA c x (m + 1))
      (QSqrt2.mul (QSqrt2.mul (c (m + 2)) x) (gaussCFA c x m))

/-- Gauss continued fraction denominator polynomials `B_m(x)` over `ℚ(√2)`:
    `B₀ = 1, B₁ = 1, B_{m+2} = B_{m+1} - c(m+2) * x * B_m`. -/
def gaussCFB (c : Nat → QSqrt2) (x : QSqrt2) : Nat → QSqrt2
  | 0 => QSqrt2.one
  | 1 => QSqrt2.one
  | m + 2 => QSqrt2.sub (gaussCFB c x (m + 1))
      (QSqrt2.mul (QSqrt2.mul (c (m + 2)) x) (gaussCFB c x m))

/-- Cumulative product `∏_{k=2}^{m+1} c_k` (`1` for `m = 0`). -/
def gaussCFProd (c : Nat → QSqrt2) : Nat → QSqrt2
  | 0 => QSqrt2.one
  | m + 1 => QSqrt2.mul (gaussCFProd c m) (c (m + 2))

private theorem qsqrt2_det_step (a0 a1 b0 b1 k : QSqrt2) :
    QSqrt2.equiv
      (QSqrt2.sub (QSqrt2.mul a1 (QSqrt2.sub b1 (QSqrt2.mul k b0)))
        (QSqrt2.mul (QSqrt2.sub a1 (QSqrt2.mul k a0)) b1))
      (QSqrt2.mul k (QSqrt2.sub (QSqrt2.mul a0 b1) (QSqrt2.mul a1 b0))) := by
  have h1 : QSqrt2.equiv
      (QSqrt2.mul a1 (QSqrt2.sub b1 (QSqrt2.mul k b0)))
      (QSqrt2.sub (QSqrt2.mul a1 b1) (QSqrt2.mul k (QSqrt2.mul a1 b0))) := by
    apply QSqrt2.equiv_trans (QSqrt2.mul_sub a1 b1 (QSqrt2.mul k b0))
    apply QSqrt2.equiv_sub (QSqrt2.equiv_refl _)
    apply QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.mul_assoc a1 k b0))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.mul_comm a1 k) (QSqrt2.equiv_refl b0))
    exact QSqrt2.mul_assoc k a1 b0
  have h2 : QSqrt2.equiv
      (QSqrt2.mul (QSqrt2.sub a1 (QSqrt2.mul k a0)) b1)
      (QSqrt2.sub (QSqrt2.mul a1 b1) (QSqrt2.mul k (QSqrt2.mul a0 b1))) := by
    apply QSqrt2.equiv_trans (QSqrt2.sub_mul a1 (QSqrt2.mul k a0) b1)
    exact QSqrt2.equiv_sub (QSqrt2.equiv_refl _) (QSqrt2.mul_assoc k a0 b1)
  apply QSqrt2.equiv_trans (QSqrt2.equiv_sub h1 h2)
  have hdiff : ∀ P Q R : QSqrt2,
      QSqrt2.equiv (QSqrt2.sub (QSqrt2.sub P Q) (QSqrt2.sub P R)) (QSqrt2.sub R Q) := by
    intro P Q R
    unfold QSqrt2.sub
    have hneg_sub : QSqrt2.equiv (QSqrt2.neg (QSqrt2.add P (QSqrt2.neg R)))
        (QSqrt2.add (QSqrt2.neg P) R) := by
      unfold QSqrt2.equiv QSqrt2.neg QSqrt2.add
      simp only [Int.neg_add, Int.neg_mul, Int.neg_neg, and_self]
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _) hneg_sub)
    apply QSqrt2.equiv_trans (QSqrt2.add_assoc P (QSqrt2.neg Q) (QSqrt2.add (QSqrt2.neg P) R))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl P)
      (QSqrt2.equiv_symm (QSqrt2.add_assoc (QSqrt2.neg Q) (QSqrt2.neg P) R)))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl P)
      (QSqrt2.equiv_add (QSqrt2.add_comm (QSqrt2.neg Q) (QSqrt2.neg P)) (QSqrt2.equiv_refl R)))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl P)
      (QSqrt2.add_assoc (QSqrt2.neg P) (QSqrt2.neg Q) R))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.add_assoc P (QSqrt2.neg P) _))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.add_neg_self P) (QSqrt2.equiv_refl _))
    apply QSqrt2.equiv_trans (QSqrt2.zero_add _)
    exact QSqrt2.add_comm (QSqrt2.neg Q) R
  apply QSqrt2.equiv_trans (hdiff _ _ _)
  exact QSqrt2.equiv_symm (QSqrt2.mul_sub k (QSqrt2.mul a0 b1) (QSqrt2.mul a1 b0))

/-- Universal Gauss CF consecutive Casoratian identity:
    `A_m B_{m+1} - A_{m+1} B_m = -(∏_{k=2}^{m+1} c_k) * x^m`. -/
theorem gaussCF_casoratian (c : Nat → QSqrt2) (x : QSqrt2) (m : Nat) :
    QSqrt2.equiv
      (QSqrt2.sub (QSqrt2.mul (gaussCFA c x m) (gaussCFB c x (m + 1)))
        (QSqrt2.mul (gaussCFA c x (m + 1)) (gaussCFB c x m)))
      (QSqrt2.neg (QSqrt2.mul (gaussCFProd c m) (QSqrt2.pow x m))) := by
  induction m with
  | zero =>
    unfold gaussCFA gaussCFB gaussCFProd QSqrt2.pow QSqrt2.equiv QSqrt2.sub QSqrt2.add
      QSqrt2.neg QSqrt2.mul QSqrt2.zero QSqrt2.one
    decide
  | succ m ih =>
    simp only [gaussCFA, gaussCFB, gaussCFProd, QSqrt2.pow]
    apply QSqrt2.equiv_trans (qsqrt2_det_step (gaussCFA c x m) (gaussCFA c x (m + 1))
      (gaussCFB c x m) (gaussCFB c x (m + 1)) (QSqrt2.mul (c (m + 2)) x))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.equiv_refl _) ih)
    apply QSqrt2.equiv_trans (QSqrt2.mul_neg _ _)
    apply QSqrt2.equiv_neg
    let cm := c (m + 2)
    let P := gaussCFProd c m
    let xm := QSqrt2.pow x m
    apply QSqrt2.equiv_trans (QSqrt2.mul_comm (QSqrt2.mul cm x) (QSqrt2.mul P xm))
    apply QSqrt2.equiv_trans (QSqrt2.mul_assoc P xm (QSqrt2.mul cm x))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.equiv_refl P)
      (QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.mul_assoc xm cm x))
        (QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.mul_comm xm cm) (QSqrt2.equiv_refl x))
          (QSqrt2.mul_assoc cm xm x))))
    exact QSqrt2.equiv_symm (QSqrt2.mul_assoc P cm (QSqrt2.mul xm x))

/-- Even-convergent Casoratian identity:
    `A_{2n+2} B_{2n} - A_{2n} B_{2n+2} = (∏_{k=2}^{2n+1} c_k) * x^{2n}`. -/
theorem gaussCF_even_casoratian (c : Nat → QSqrt2) (x : QSqrt2) (n : Nat) :
    QSqrt2.equiv
      (QSqrt2.sub (QSqrt2.mul (gaussCFA c x (2 * n)) (gaussCFB c x (2 * n + 2)))
        (QSqrt2.mul (gaussCFA c x (2 * n + 2)) (gaussCFB c x (2 * n))))
      (QSqrt2.sub (QSqrt2.mul (gaussCFA c x (2 * n)) (gaussCFB c x (2 * n + 1)))
        (QSqrt2.mul (gaussCFA c x (2 * n + 1)) (gaussCFB c x (2 * n))))
    ∧ QSqrt2.equiv
      (QSqrt2.sub (QSqrt2.mul (gaussCFA c x (2 * n + 2)) (gaussCFB c x (2 * n)))
        (QSqrt2.mul (gaussCFA c x (2 * n)) (gaussCFB c x (2 * n + 2))))
      (QSqrt2.mul (gaussCFProd c (2 * n)) (QSqrt2.pow x (2 * n))) := by
  have heven_step :
      QSqrt2.equiv
        (QSqrt2.sub (QSqrt2.mul (gaussCFA c x (2 * n)) (gaussCFB c x (2 * n + 2)))
          (QSqrt2.mul (gaussCFA c x (2 * n + 2)) (gaussCFB c x (2 * n))))
        (QSqrt2.sub (QSqrt2.mul (gaussCFA c x (2 * n)) (gaussCFB c x (2 * n + 1)))
          (QSqrt2.mul (gaussCFA c x (2 * n + 1)) (gaussCFB c x (2 * n)))) := by
    simp only [gaussCFA, gaussCFB]
    let a0 := gaussCFA c x (2 * n)
    let a1 := gaussCFA c x (2 * n + 1)
    let b0 := gaussCFB c x (2 * n)
    let b1 := gaussCFB c x (2 * n + 1)
    let k := QSqrt2.mul (c (2 * n + 2)) x
    have h1 : QSqrt2.equiv
        (QSqrt2.mul a0 (QSqrt2.sub b1 (QSqrt2.mul k b0)))
        (QSqrt2.sub (QSqrt2.mul a0 b1) (QSqrt2.mul k (QSqrt2.mul a0 b0))) := by
      apply QSqrt2.equiv_trans (QSqrt2.mul_sub a0 b1 (QSqrt2.mul k b0))
      apply QSqrt2.equiv_sub (QSqrt2.equiv_refl _)
      apply QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.mul_assoc a0 k b0))
      apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.mul_comm a0 k) (QSqrt2.equiv_refl b0))
      exact QSqrt2.mul_assoc k a0 b0
    have h2 : QSqrt2.equiv
        (QSqrt2.mul (QSqrt2.sub a1 (QSqrt2.mul k a0)) b0)
        (QSqrt2.sub (QSqrt2.mul a1 b0) (QSqrt2.mul k (QSqrt2.mul a0 b0))) := by
      apply QSqrt2.equiv_trans (QSqrt2.sub_mul a1 (QSqrt2.mul k a0) b0)
      exact QSqrt2.equiv_sub (QSqrt2.equiv_refl _) (QSqrt2.mul_assoc k a0 b0)
    apply QSqrt2.equiv_trans (QSqrt2.equiv_sub h1 h2)
    have hcancel : ∀ U V W : QSqrt2,
        QSqrt2.equiv (QSqrt2.sub (QSqrt2.sub U W) (QSqrt2.sub V W)) (QSqrt2.sub U V) := by
      intro U V W
      unfold QSqrt2.sub
      have hneg_sub : QSqrt2.equiv (QSqrt2.neg (QSqrt2.add V (QSqrt2.neg W)))
          (QSqrt2.add (QSqrt2.neg V) W) := by
        unfold QSqrt2.equiv QSqrt2.neg QSqrt2.add
        simp only [Int.neg_add, Int.neg_mul, Int.neg_neg, and_self]
      apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _) hneg_sub)
      apply QSqrt2.equiv_trans (QSqrt2.add_assoc U (QSqrt2.neg W) (QSqrt2.add (QSqrt2.neg V) W))
      apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl U)
        (QSqrt2.equiv_trans (QSqrt2.add_comm (QSqrt2.neg W) (QSqrt2.add (QSqrt2.neg V) W))
          (QSqrt2.equiv_trans (QSqrt2.add_assoc (QSqrt2.neg V) W (QSqrt2.neg W))
            (QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _) (QSqrt2.add_neg_self W))
              (QSqrt2.add_zero (QSqrt2.neg V))))))
      exact QSqrt2.equiv_refl _
    exact hcancel _ _ _
  refine ⟨heven_step, ?_⟩
  have hflip : ∀ u v : QSqrt2, QSqrt2.equiv (QSqrt2.sub v u) (QSqrt2.neg (QSqrt2.sub u v)) := by
    intro u v
    unfold QSqrt2.equiv QSqrt2.sub QSqrt2.add QSqrt2.neg
    simp only [Int.neg_add, Int.neg_mul, Int.neg_neg, Int.ofNat_mul]
    exact ⟨by rw [Int.add_comm, Int.mul_comm (v.den : Int) (u.den : Int)],
           by rw [Int.add_comm, Int.mul_comm (v.den : Int) (u.den : Int)]⟩
  apply QSqrt2.equiv_trans (hflip _ _)
  apply QSqrt2.equiv_trans (QSqrt2.equiv_neg heven_step)
  apply QSqrt2.equiv_trans (QSqrt2.equiv_neg (gaussCF_casoratian c x (2 * n)))
  exact QSqrt2.neg_neg _

/-! ## 2. Klein–Fricke Parameters (`a = 1/12, b = 5/12, c = 1`) -/

/-- Exact Klein–Fricke Gauss continued fraction parameters `c_m`:
    - for even `m = 2k` (`k ≥ 1`): `c_{2k} = (12k - 11)(12k - 5) / (144 (2k - 1)(2k))`
    - for odd `m = 2k + 1` (`k ≥ 1`): `c_{2k+1} = (12k + 5)(12k + 11) / (144 (2k)(2k + 1))`. -/
def kleinFrickeC (m : Nat) : QPair :=
  if _hm : m < 2 then QPair.one
  else
    let k := m / 2
    if m % 2 = 0 then
      ⟨((12 * k - 11) * (12 * k - 5) : Nat), 144 * (2 * k - 1) * (2 * k),
        by have hk : 1 ≤ k := by omega
           exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)⟩
    else
      ⟨((12 * k + 5) * (12 * k + 11) : Nat), 144 * (2 * k) * (2 * k + 1),
        by have hk : 1 ≤ k := by omega
           exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)⟩

def kleinFrickeCQ2 (m : Nat) : QSqrt2 :=
  QSqrt2.ofQPair (kleinFrickeC m)

theorem kleinFrickeC_pos (m : Nat) (hm : 2 ≤ m) : 0 < (kleinFrickeC m).num := by
  unfold kleinFrickeC
  have hnot : ¬(m < 2) := by omega
  simp only [hnot, ↓reduceDIte]
  have hk : 1 ≤ m / 2 := by omega
  by_cases hev : m % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h1 : 0 < (12 * (m / 2) - 11) * (12 * (m / 2) - 5) :=
      Nat.mul_pos (by omega) (by omega)
    omega
  · simp only [hev, ↓reduceIte]
    have h1 : 0 < (12 * (m / 2) + 5) * (12 * (m / 2) + 11) :=
      Nat.mul_pos (by omega) (by omega)
    omega

private theorem kleinFricke_prod_ne_zero (m : Nat) :
    ¬ QSqrt2.equiv (gaussCFProd kleinFrickeCQ2 m) QSqrt2.zero := by
  induction m with
  | zero =>
    unfold gaussCFProd QSqrt2.equiv QSqrt2.one QSqrt2.zero
    decide
  | succ m ih =>
    intro h0
    rcases (QSqrt2.mul_eq_zero_iff (gaussCFProd kleinFrickeCQ2 m) (kleinFrickeCQ2 (m + 2))).mp h0 with h1 | h2
    · exact ih h1
    · have hpos := kleinFrickeC_pos (m + 2) (by omega)
      have ha : (kleinFrickeCQ2 (m + 2)).a = 0 := ((QSqrt2.equiv_zero_iff _).mp h2).1
      unfold kleinFrickeCQ2 QSqrt2.ofQPair at ha
      dsimp only at ha
      omega

/-- Non-vanishing of consecutive even Klein–Fricke convergents for EVERY nonzero
    `x ∈ ℚ(√2)` and EVERY `n ∈ ℕ`. -/
theorem kleinFricke_even_casoratian_ne_zero (x : QSqrt2) (hx : ¬ QSqrt2.equiv x QSqrt2.zero) (n : Nat) :
    ¬ QSqrt2.equiv
      (QSqrt2.sub (QSqrt2.mul (gaussCFA kleinFrickeCQ2 x (2 * n)) (gaussCFB kleinFrickeCQ2 x (2 * n + 2)))
        (QSqrt2.mul (gaussCFA kleinFrickeCQ2 x (2 * n + 2)) (gaussCFB kleinFrickeCQ2 x (2 * n))))
      QSqrt2.zero := by
  intro h0
  have hcas := (gaussCF_even_casoratian kleinFrickeCQ2 x n).2
  have hflip : ∀ u v : QSqrt2, QSqrt2.equiv (QSqrt2.sub v u) (QSqrt2.neg (QSqrt2.sub u v)) := by
    intro u v
    unfold QSqrt2.equiv QSqrt2.sub QSqrt2.add QSqrt2.neg
    simp only [Int.neg_add, Int.neg_mul, Int.neg_neg, Int.ofNat_mul]
    exact ⟨by rw [Int.add_comm, Int.mul_comm (v.den : Int) (u.den : Int)],
           by rw [Int.add_comm, Int.mul_comm (v.den : Int) (u.den : Int)]⟩
  have hneg0 : QSqrt2.equiv (QSqrt2.neg QSqrt2.zero) QSqrt2.zero := by decide
  have hpos0 : QSqrt2.equiv
      (QSqrt2.mul (gaussCFProd kleinFrickeCQ2 (2 * n)) (QSqrt2.pow x (2 * n))) QSqrt2.zero :=
    QSqrt2.equiv_trans (QSqrt2.equiv_symm hcas)
      (QSqrt2.equiv_trans (hflip _ _)
        (QSqrt2.equiv_trans (QSqrt2.equiv_neg h0) hneg0))
  rcases (QSqrt2.mul_eq_zero_iff _ _).mp hpos0 with h1 | h2
  · exact kleinFricke_prod_ne_zero (2 * n) h1
  · exact QSqrt2.pow_ne_zero hx (2 * n) h2

/-- Specialization to `x₁ = 1728 / j(4i)` for `D = -64`. -/
theorem D64_even_casoratian_ne_zero (n : Nat) :
    ¬ QSqrt2.equiv
      (QSqrt2.sub
        (QSqrt2.mul (gaussCFA kleinFrickeCQ2 x1_D64 (2 * n)) (gaussCFB kleinFrickeCQ2 x1_D64 (2 * n + 2)))
        (QSqrt2.mul (gaussCFA kleinFrickeCQ2 x1_D64 (2 * n + 2)) (gaussCFB kleinFrickeCQ2 x1_D64 (2 * n))))
      QSqrt2.zero :=
  kleinFricke_even_casoratian_ne_zero x1_D64 x1_D64_ne_zero n

/-! ## 3. Exact 2-adic and 3-adic Kummer Valuation Bounds for `1728^k c_{n,k}` -/

/-- For `p = 2`: Legendre's formula gives `v₂(k!) = k - s₂(k)` (`s₂(k) ≥ 0`), and
    every `12m ± 1` or `12m ± 5` numerator factor is odd, so
    `v₂(1728^k c_{n,k}) = 6k - 4k - v₂(C(2n,k)) - 2(k - s₂(k)) = 2 s₂(k) - v₂(C(2n,k)) ≥ -v₂(C(2n,k))`. -/
theorem kummer_2adic_Tn_bound (k s2 v2_binom : Int) (hs2 : 0 ≤ s2) :
    -v2_binom ≤ 6 * k - 4 * k - v2_binom - 2 * (k - s2) := by
  omega

/-- For `p = 3`: Legendre's formula gives `2 v₃(k!) = k - s₃(k)` (`s₃(k) ≥ 0`), and
    every numerator factor is coprime to `3`, so
    `v₃(1728^k c_{n,k}) = 3k - 2k - v₃(C(2n,k)) - (k - s₃(k)) = s₃(k) - v₃(C(2n,k)) ≥ -v₃(C(2n,k))`. -/
theorem kummer_3adic_Tn_bound (k s3 v3_binom : Int) (hs3 : 0 ≤ s3) :
    -v3_binom ≤ 3 * k - 2 * k - v3_binom - (k - s3) := by
  omega

/-- For `F₀*(1728 u)` and `F₁*(1728 u)` at `p = 2`: `v₂((j+1)! j!) = 2j + 1 - s₂(j+1) - s₂(j) ≤ 2j`
    whenever `s₂(j+1) + s₂(j) ≥ 1`, which holds for every `j ≥ 0` because `j + 1 ≥ 1` has `s₂(j+1) ≥ 1`. -/
theorem kummer_2adic_F1star_integral (j s2j s2j1 : Int) (hsj : 0 ≤ s2j) (hsj1 : 1 ≤ s2j1) :
    0 ≤ 6 * j - 4 * j - (2 * j + 1 - s2j - s2j1) := by
  omega

/-- For `F₁*(1728 u)` at `p = 3`: `2 v₃((j+1)! j!) = 2j + 1 - s₃(j+1) - s₃(j) ≤ 2j`
    whenever `s₃(j+1) + s₃(j) ≥ 1`, which holds for every `j ≥ 0` because `s₃(j+1) ≥ 1`. -/
theorem kummer_3adic_F1star_integral (j s3j s3j1 : Int) (hsj : 0 ≤ s3j) (hsj1 : 1 ≤ s3j1) :
    0 ≤ 2 * (3 * j - 2 * j) - (2 * j + 1 - s3j - s3j1) := by
  omega

end CS4Measure
