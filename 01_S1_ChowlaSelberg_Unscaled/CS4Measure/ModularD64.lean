import CS4Measure.Basic

/-! Polynomial identities for the two conjugate modular evaluations at order -64. -/

namespace CS4Measure

/-! ## 1. Landen 2-Isogeny at `τ₁ = 4i` -/

/-- Exact Landen inputs at `τ = 2i`:
    `u₂ = (k₂')² = -16 + 12√2`, `θ₃(2i)⁴ / θ₃(i)⁴ = 3/8 + (1/4)√2`, `k₂² = 17 - 12√2`. -/
def u2_4i : QSqrt2 := ⟨-16, 12, 1, by decide⟩
def th3_2_ratio : QSqrt2 := ⟨3, 2, 8, by decide⟩
def k2_sq_2i : QSqrt2 := ⟨17, -12, 1, by decide⟩

/-- Landen 2-isogeny formula for `E₄(4i) / θ₃(i)⁸`. -/
def E4_4i_landen : QSqrt2 :=
  QSqrt2.mul (QSqrt2.mul (QSqrt2.pow th3_2_ratio 2) (QSqrt2.ofFrac 1 16 (by decide)))
    (QSqrt2.add (QSqrt2.add QSqrt2.one (QSqrt2.scale 14 u2_4i)) (QSqrt2.pow u2_4i 2))

/-- Landen 2-isogeny formula for `E₆(4i) / θ₃(i)¹²`. -/
def E6_4i_landen : QSqrt2 :=
  let onePlusU := QSqrt2.add QSqrt2.one u2_4i
  QSqrt2.mul (QSqrt2.mul (QSqrt2.pow th3_2_ratio 3) (QSqrt2.ofFrac 1 64 (by decide)))
    (QSqrt2.mul onePlusU (QSqrt2.sub (QSqrt2.scale 36 u2_4i) (QSqrt2.pow onePlusU 2)))

/-- Jacobi 2-isogeny formula for `E₂_alg(4i) / θ₃(i)⁴`. -/
def E2_alg_4i_landen : QSqrt2 :=
  QSqrt2.add (QSqrt2.ofFrac 3 16 (by decide))
    (QSqrt2.mul (QSqrt2.mul (QSqrt2.ofFrac 1 2 (by decide)) th3_2_ratio)
      (QSqrt2.sub QSqrt2.one (QSqrt2.mul (QSqrt2.ofFrac 1 2 (by decide)) k2_sq_2i)))

/-- Exact closed-form normalized values at `τ₁ = 4i` in `ℚ(√2)`. -/
def E4_4i : QSqrt2 := ⟨273, 180, 1024, by decide⟩
def E6_4i : QSqrt2 := ⟨6237, 4158, 32768, by decide⟩
def E2_alg_4i : QSqrt2 := ⟨9, 6, 32, by decide⟩
def j_4i : QSqrt2 := ⟨41113158120, 29071392966, 1, by decide⟩
def j_4i_Z : ZSqrt2 := ⟨41113158120, 29071392966⟩

theorem E4_4i_eq_landen : QSqrt2.equiv E4_4i_landen E4_4i := by decide
theorem E6_4i_eq_landen : QSqrt2.equiv E6_4i_landen E6_4i := by decide
theorem E2_alg_4i_eq_landen : QSqrt2.equiv E2_alg_4i_landen E2_alg_4i := by decide

/-- Exact `j`-invariant identity at `τ₁ = 4i`:
    `1728 E₄(4i)³ = j(4i) (E₄(4i)³ - E₆(4i)²)` and `E₄(4i)³ ≠ E₆(4i)²`. -/
theorem j_4i_exact :
    QSqrt2.equiv (QSqrt2.scale 1728 (QSqrt2.pow E4_4i 3))
      (QSqrt2.mul j_4i (QSqrt2.sub (QSqrt2.pow E4_4i 3) (QSqrt2.pow E6_4i 2)))
    ∧ ¬ QSqrt2.equiv (QSqrt2.pow E4_4i 3) (QSqrt2.pow E6_4i 2) := by
  decide

theorem j_4i_ne_zero : ¬ QSqrt2.equiv j_4i QSqrt2.zero := by decide

/-- Exact argument `x₁ = 1728 / j(4i) ∈ ℚ(√2)`. -/
def x1_D64 : QSqrt2 :=
  QSqrt2.mul (QSqrt2.ofInt 1728) (QSqrt2.inv j_4i j_4i_ne_zero)

theorem x1_D64_mul_j : QSqrt2.equiv (QSqrt2.mul j_4i x1_D64) (QSqrt2.ofInt 1728) := by
  unfold x1_D64
  apply QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.mul_assoc j_4i (QSqrt2.ofInt 1728) _))
  apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.mul_comm j_4i (QSqrt2.ofInt 1728)) (QSqrt2.equiv_refl _))
  apply QSqrt2.equiv_trans (QSqrt2.mul_assoc (QSqrt2.ofInt 1728) j_4i _)
  apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.equiv_refl _) (QSqrt2.mul_inv_self j_4i j_4i_ne_zero))
  apply QSqrt2.equiv_trans (QSqrt2.mul_comm (QSqrt2.ofInt 1728) QSqrt2.one)
  exact QSqrt2.one_mul (QSqrt2.ofInt 1728)

theorem x1_D64_ne_zero : ¬ QSqrt2.equiv x1_D64 QSqrt2.zero := by
  intro h0
  have h1 : QSqrt2.equiv (QSqrt2.ofInt 1728) QSqrt2.zero := by
    apply QSqrt2.equiv_trans (QSqrt2.equiv_symm x1_D64_mul_j)
    apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.equiv_refl j_4i) h0)
    exact QSqrt2.mul_zero j_4i
  exact (by decide : ¬ QSqrt2.equiv (QSqrt2.ofInt 1728) QSqrt2.zero) h1

/-! ## 2. `Γ₀(2)` Cubic Factorization & Galois Conjugate Evaluation at `τ₂ = -1/2 + i` -/

private theorem qsqrt2_cubic_expand (U c1 c2 : QSqrt2) :
    QSqrt2.equiv
      (QSqrt2.add (QSqrt2.sub (QSqrt2.pow U 3)
        (QSqrt2.mul (QSqrt2.add c2 (QSqrt2.pow c1 2)) U))
        (QSqrt2.mul c1 c2))
      (QSqrt2.mul (QSqrt2.sub U c1)
        (QSqrt2.sub (QSqrt2.add (QSqrt2.pow U 2) (QSqrt2.mul c1 U)) c2)) := by
  let U2 := QSqrt2.mul U U
  let U3 := QSqrt2.mul U2 U
  let c1sq := QSqrt2.mul c1 c1
  have hU2 : QSqrt2.equiv (QSqrt2.pow U 2) U2 :=
    QSqrt2.equiv_mul (QSqrt2.one_mul U) (QSqrt2.equiv_refl U)
  have hU3 : QSqrt2.equiv (QSqrt2.pow U 3) U3 :=
    QSqrt2.equiv_mul hU2 (QSqrt2.equiv_refl U)
  have hc1sq : QSqrt2.equiv (QSqrt2.pow c1 2) c1sq :=
    QSqrt2.equiv_mul (QSqrt2.one_mul c1) (QSqrt2.equiv_refl c1)
  have hR1 : QSqrt2.equiv
      (QSqrt2.mul (QSqrt2.sub U c1)
        (QSqrt2.sub (QSqrt2.add (QSqrt2.pow U 2) (QSqrt2.mul c1 U)) c2))
      (QSqrt2.mul (QSqrt2.sub U c1) (QSqrt2.sub (QSqrt2.add U2 (QSqrt2.mul c1 U)) c2)) :=
    QSqrt2.equiv_mul (QSqrt2.equiv_refl _)
      (QSqrt2.equiv_sub (QSqrt2.equiv_add hU2 (QSqrt2.equiv_refl _)) (QSqrt2.equiv_refl _))
  have hcancel_mid : ∀ a b c d e : QSqrt2,
      QSqrt2.equiv
        (QSqrt2.add (QSqrt2.sub a (QSqrt2.add b c)) e)
        (QSqrt2.sub (QSqrt2.sub (QSqrt2.add a d) b) (QSqrt2.sub (QSqrt2.add d c) e)) := by
    intro a b c d e
    have hneg_add : ∀ x y : QSqrt2,
        QSqrt2.equiv (QSqrt2.neg (QSqrt2.add x y)) (QSqrt2.add (QSqrt2.neg x) (QSqrt2.neg y)) := by
      intro x y
      unfold QSqrt2.equiv QSqrt2.neg QSqrt2.add
      simp only [Int.neg_add, Int.neg_mul, and_self]
    have hneg_sub : ∀ x y : QSqrt2,
        QSqrt2.equiv (QSqrt2.neg (QSqrt2.sub x y)) (QSqrt2.add (QSqrt2.neg x) y) := by
      intro x y
      unfold QSqrt2.equiv QSqrt2.sub QSqrt2.neg QSqrt2.add
      dsimp only
      simp only [Int.neg_add, Int.neg_mul, Int.neg_neg, and_self]
    apply QSqrt2.equiv_symm
    unfold QSqrt2.sub
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _) (hneg_sub _ _))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.add_assoc _ _ e))
    apply QSqrt2.equiv_add _ (QSqrt2.equiv_refl e)
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _) (hneg_add d c))
    apply QSqrt2.equiv_trans (QSqrt2.add_assoc (QSqrt2.add a d) (QSqrt2.neg b) (QSqrt2.add (QSqrt2.neg d) (QSqrt2.neg c)))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _)
      (QSqrt2.equiv_symm (QSqrt2.add_assoc (QSqrt2.neg b) (QSqrt2.neg d) (QSqrt2.neg c))))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _)
      (QSqrt2.equiv_add (QSqrt2.add_comm (QSqrt2.neg b) (QSqrt2.neg d)) (QSqrt2.equiv_refl _)))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl _)
      (QSqrt2.add_assoc (QSqrt2.neg d) (QSqrt2.neg b) (QSqrt2.neg c)))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.add_assoc (QSqrt2.add a d) (QSqrt2.neg d) _))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.add_assoc a d (QSqrt2.neg d)) (QSqrt2.equiv_refl _))
    apply QSqrt2.equiv_trans (QSqrt2.equiv_add
      (QSqrt2.equiv_trans (QSqrt2.equiv_add (QSqrt2.equiv_refl a) (QSqrt2.add_neg_self d)) (QSqrt2.add_zero a))
      (QSqrt2.equiv_refl _))
    exact QSqrt2.equiv_add (QSqrt2.equiv_refl a) (QSqrt2.equiv_symm (hneg_add b c))
  have hL : QSqrt2.equiv
      (QSqrt2.add (QSqrt2.sub (QSqrt2.pow U 3)
        (QSqrt2.mul (QSqrt2.add c2 (QSqrt2.pow c1 2)) U))
        (QSqrt2.mul c1 c2))
      (QSqrt2.add (QSqrt2.sub U3 (QSqrt2.add (QSqrt2.mul c2 U) (QSqrt2.mul c1sq U)))
        (QSqrt2.mul c1 c2)) := by
    apply QSqrt2.equiv_add _ (QSqrt2.equiv_refl _)
    apply QSqrt2.equiv_sub hU3
    apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.equiv_add (QSqrt2.equiv_refl c2) hc1sq) (QSqrt2.equiv_refl U))
    exact QSqrt2.add_mul c2 c1sq U
  have hR2 : QSqrt2.equiv
      (QSqrt2.mul (QSqrt2.sub U c1) (QSqrt2.sub (QSqrt2.add U2 (QSqrt2.mul c1 U)) c2))
      (QSqrt2.sub
        (QSqrt2.sub (QSqrt2.add U3 (QSqrt2.mul c1 U2)) (QSqrt2.mul c2 U))
        (QSqrt2.sub (QSqrt2.add (QSqrt2.mul c1 U2) (QSqrt2.mul c1sq U)) (QSqrt2.mul c1 c2))) := by
    apply QSqrt2.equiv_trans (QSqrt2.sub_mul U c1 _)
    apply QSqrt2.equiv_sub
    · apply QSqrt2.equiv_trans (QSqrt2.mul_sub U (QSqrt2.add U2 (QSqrt2.mul c1 U)) c2)
      apply QSqrt2.equiv_sub _ (QSqrt2.mul_comm U c2)
      apply QSqrt2.equiv_trans (QSqrt2.mul_add U U2 (QSqrt2.mul c1 U))
      apply QSqrt2.equiv_add (QSqrt2.mul_comm U U2)
      apply QSqrt2.equiv_trans (QSqrt2.equiv_symm (QSqrt2.mul_assoc U c1 U))
      apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.mul_comm U c1) (QSqrt2.equiv_refl U))
      exact QSqrt2.mul_assoc c1 U U
    · apply QSqrt2.equiv_trans (QSqrt2.mul_sub c1 (QSqrt2.add U2 (QSqrt2.mul c1 U)) c2)
      apply QSqrt2.equiv_sub _ (QSqrt2.equiv_refl _)
      apply QSqrt2.equiv_trans (QSqrt2.mul_add c1 U2 (QSqrt2.mul c1 U))
      exact QSqrt2.equiv_add (QSqrt2.equiv_refl _) (QSqrt2.equiv_symm (QSqrt2.mul_assoc c1 c1 U))
  apply QSqrt2.equiv_trans hL
  apply QSqrt2.equiv_trans (hcancel_mid U3 (QSqrt2.mul c2 U) (QSqrt2.mul c1sq U) (QSqrt2.mul c1 U2) (QSqrt2.mul c1 c2))
  exact QSqrt2.equiv_symm (QSqrt2.equiv_trans hR1 hR2)

/-- Universal `Γ₀(2)` cubic factorization over `ℚ(√2)`:
    `U³ - (99/64) U + 189/256 = (U - 3/4) * (U² + (3/4) U - 63/64)`. -/
theorem gamma0_2_cubic_factor (U : QSqrt2) :
    QSqrt2.equiv
      (QSqrt2.add (QSqrt2.sub (QSqrt2.pow U 3)
        (QSqrt2.mul (QSqrt2.ofFrac 99 64 (by decide)) U))
        (QSqrt2.ofFrac 189 256 (by decide)))
      (QSqrt2.mul (QSqrt2.sub U (QSqrt2.ofFrac 3 4 (by decide)))
        (QSqrt2.sub (QSqrt2.add (QSqrt2.pow U 2)
          (QSqrt2.mul (QSqrt2.ofFrac 3 4 (by decide)) U))
          (QSqrt2.ofFrac 63 64 (by decide)))) := by
  let c1 := QSqrt2.ofFrac 3 4 (by decide)
  let c2 := QSqrt2.ofFrac 63 64 (by decide)
  have hlin : QSqrt2.equiv (QSqrt2.ofFrac 99 64 (by decide)) (QSqrt2.add c2 (QSqrt2.pow c1 2)) := by decide
  have hcon : QSqrt2.equiv (QSqrt2.ofFrac 189 256 (by decide)) (QSqrt2.mul c1 c2) := by decide
  have hL : QSqrt2.equiv
      (QSqrt2.add (QSqrt2.sub (QSqrt2.pow U 3) (QSqrt2.mul (QSqrt2.ofFrac 99 64 (by decide)) U))
        (QSqrt2.ofFrac 189 256 (by decide)))
      (QSqrt2.add (QSqrt2.sub (QSqrt2.pow U 3) (QSqrt2.mul (QSqrt2.add c2 (QSqrt2.pow c1 2)) U))
        (QSqrt2.mul c1 c2)) :=
    QSqrt2.equiv_add
      (QSqrt2.equiv_sub (QSqrt2.equiv_refl _) (QSqrt2.equiv_mul hlin (QSqrt2.equiv_refl U)))
      hcon
  exact QSqrt2.equiv_trans hL (qsqrt2_cubic_expand U c1 c2)

/-- Exact `Γ₀(2)` root at `τ₂ = -1/2 + i`: `U₂ = -3/8 + (3/4)√2`. -/
def U2_t2 : QSqrt2 := ⟨-3, 6, 8, by decide⟩

theorem U2_t2_is_quad_root :
    QSqrt2.equiv
      (QSqrt2.sub (QSqrt2.add (QSqrt2.pow U2_t2 2)
        (QSqrt2.mul (QSqrt2.ofFrac 3 4 (by decide)) U2_t2))
        (QSqrt2.ofFrac 63 64 (by decide)))
      QSqrt2.zero := by
  decide

theorem U2_t2_is_cubic_root :
    QSqrt2.equiv
      (QSqrt2.add (QSqrt2.sub (QSqrt2.pow U2_t2 3)
        (QSqrt2.mul (QSqrt2.ofFrac 99 64 (by decide)) U2_t2))
        (QSqrt2.ofFrac 189 256 (by decide)))
      QSqrt2.zero := by
  apply QSqrt2.equiv_trans (gamma0_2_cubic_factor U2_t2)
  apply QSqrt2.equiv_trans (QSqrt2.equiv_mul (QSqrt2.equiv_refl _) U2_t2_is_quad_root)
  exact QSqrt2.mul_zero _

/-- Exact `Γ₀(2)` modular forms at `τ₂ = -1/2 + i`. -/
def E4_t2 : QSqrt2 :=
  QSqrt2.sub (QSqrt2.scale 5 (QSqrt2.pow U2_t2 2))
    (QSqrt2.scale 4 (QSqrt2.ofFrac 33 64 (by decide)))

def E6_t2 : QSqrt2 :=
  QSqrt2.sub (QSqrt2.scale 12 (QSqrt2.mul U2_t2 (QSqrt2.ofFrac 33 64 (by decide))))
    (QSqrt2.scale 11 (QSqrt2.pow U2_t2 3))

def E2_alg_t2 : QSqrt2 :=
  QSqrt2.sub (QSqrt2.ofFrac 3 4 (by decide)) U2_t2

/-- Exact Galois scaling identities at `τ₂ = -1/2 + i`. -/
theorem E4_t2_galois_scaling :
    QSqrt2.equiv E4_t2 (QSqrt2.scale 16 (QSqrt2.sigma E4_4i)) := by decide

theorem E6_t2_galois_scaling :
    QSqrt2.equiv E6_t2 (QSqrt2.scale 64 (QSqrt2.sigma E6_4i)) := by decide

theorem E2_alg_t2_galois_scaling :
    QSqrt2.equiv E2_alg_t2 (QSqrt2.scale 4 (QSqrt2.sigma E2_alg_4i)) := by decide

theorem j_t2_exact :
    QSqrt2.equiv (QSqrt2.scale 1728 (QSqrt2.pow E4_t2 3))
      (QSqrt2.mul (QSqrt2.sigma j_4i) (QSqrt2.sub (QSqrt2.pow E4_t2 3) (QSqrt2.pow E6_t2 2)))
    ∧ ¬ QSqrt2.equiv (QSqrt2.pow E4_t2 3) (QSqrt2.pow E6_t2 2) := by
  decide

/-! ## 3. Simultaneous Klein–Fricke Evaluations & `ℤ[√2]` Integrality -/

/-- Exact Klein–Fricke simultaneous `ℚ(√2)` coefficients for `D = -64`:
    `r₁ = 13632015/11 + (1752597/2)√2`, `r₂ = -108482976/5 - (76709052/5)√2`. -/
def kf_r1 : QSqrt2 := ⟨27264030, 19278567, 22, by decide⟩
def kf_r2 : QSqrt2 := ⟨-108482976, -76709052, 5, by decide⟩

/-- Cleared `ℤ[√2]` integers `110 r₁` and `110 r₂`. -/
def kf_110r1_Z : ZSqrt2 := ⟨136320150, 96392835⟩
def kf_110r2_Z : ZSqrt2 := ⟨-2386625472, -1687599144⟩

/-- Cleared-denominator Klein–Fricke predicate encoding
    `G(1728/j) = (12/11)(1 - (12(1-x)/(5x))((E₂ E₄/E₆ - 1)/12)) = r₁ + r₂ α`
    with `x = 1728/j` and `E₂ = E₂_alg + c_α · α`. -/
def SatisfiesKleinFrickeD64 (E4 E6 E2_alg j r1 r2 : QSqrt2) (c_alpha : Int) : Prop :=
  ¬ QSqrt2.equiv E6 QSqrt2.zero
  ∧ ¬ QSqrt2.equiv j QSqrt2.zero
  ∧ QSqrt2.equiv
      (QSqrt2.scale (55 * 1728) (QSqrt2.mul E6 r1))
      (QSqrt2.sub
        (QSqrt2.scale (60 * 1728) E6)
        (QSqrt2.scale 12 (QSqrt2.mul (QSqrt2.sub j (QSqrt2.ofInt 1728))
          (QSqrt2.sub (QSqrt2.mul E2_alg E4) E6))))
  ∧ QSqrt2.equiv
      (QSqrt2.scale (55 * 1728) (QSqrt2.mul E6 r2))
      (QSqrt2.scale (-12 * c_alpha)
        (QSqrt2.mul (QSqrt2.sub j (QSqrt2.ofInt 1728)) E4))

theorem kf_D64_tau1_exact :
    SatisfiesKleinFrickeD64 E4_4i E6_4i E2_alg_4i j_4i kf_r1 kf_r2 3 := by
  unfold SatisfiesKleinFrickeD64; decide

theorem kf_D64_tau2_exact :
    SatisfiesKleinFrickeD64 E4_t2 E6_t2 E2_alg_t2 (QSqrt2.sigma j_4i)
      (QSqrt2.sigma kf_r1) (QSqrt2.sigma kf_r2) 12 := by
  unfold SatisfiesKleinFrickeD64; decide

theorem kf_D64_cleared_ZSqrt2 :
    QSqrt2.equiv (QSqrt2.scale 110 kf_r1) (QSqrt2.ofZSqrt2 kf_110r1_Z)
    ∧ QSqrt2.equiv (QSqrt2.scale 110 kf_r2) (QSqrt2.ofZSqrt2 kf_110r2_Z) := by
  decide

theorem kf_110r2_Z_ne_zero : kf_110r2_Z ≠ ZSqrt2.zero := by decide

/-! ## 4. Determinant Transfer under Affine `α`-Transformation -/

/-- Exact determinant identity for the affine transformation
    `Q'_m = r₂' · Q_m`, `P'_m = c · P_m - r₁' · Q_m` over `ℤ[√2]`:
    `P'_0 Q'_1 - P'_1 Q'_0 = (c · r₂') · (P_0 Q_1 - P_1 Q_0)`. -/
theorem affine_det_transfer_ZSqrt2 (c : Int) (r1' r2' P0 Q0 P1 Q1 : ZSqrt2) :
    let Q0' := ZSqrt2.mul r2' Q0
    let Q1' := ZSqrt2.mul r2' Q1
    let P0' := ZSqrt2.sub (ZSqrt2.scale c P0) (ZSqrt2.mul r1' Q0)
    let P1' := ZSqrt2.sub (ZSqrt2.scale c P1) (ZSqrt2.mul r1' Q1)
    ZSqrt2.sub (ZSqrt2.mul P0' Q1') (ZSqrt2.mul P1' Q0')
      = ZSqrt2.mul (ZSqrt2.scale c r2') (ZSqrt2.sub (ZSqrt2.mul P0 Q1) (ZSqrt2.mul P1 Q0)) := by
  intro Q0' Q1' P0' P1'
  have h1 : ZSqrt2.mul P0' Q1'
      = ZSqrt2.sub (ZSqrt2.mul (ZSqrt2.scale c r2') (ZSqrt2.mul P0 Q1))
          (ZSqrt2.mul (ZSqrt2.mul r1' r2') (ZSqrt2.mul Q0 Q1)) := by
    unfold P0' Q1'
    rw [ZSqrt2.sub_mul]
    congr 1
    · rw [ZSqrt2.scale_eq_mul_ofInt, ZSqrt2.scale_eq_mul_ofInt,
          ZSqrt2.mul_assoc, ZSqrt2.mul_assoc,
          ← ZSqrt2.mul_assoc P0 r2' Q1, ZSqrt2.mul_comm P0 r2', ZSqrt2.mul_assoc r2' P0 Q1]
    · rw [ZSqrt2.mul_assoc r1' Q0, ← ZSqrt2.mul_assoc Q0 r2' Q1,
          ZSqrt2.mul_comm Q0 r2', ZSqrt2.mul_assoc r2' Q0 Q1, ← ZSqrt2.mul_assoc r1' r2']
  have h2 : ZSqrt2.mul P1' Q0'
      = ZSqrt2.sub (ZSqrt2.mul (ZSqrt2.scale c r2') (ZSqrt2.mul P1 Q0))
          (ZSqrt2.mul (ZSqrt2.mul r1' r2') (ZSqrt2.mul Q0 Q1)) := by
    unfold P1' Q0'
    rw [ZSqrt2.sub_mul]
    congr 1
    · rw [ZSqrt2.scale_eq_mul_ofInt, ZSqrt2.scale_eq_mul_ofInt,
          ZSqrt2.mul_assoc, ZSqrt2.mul_assoc,
          ← ZSqrt2.mul_assoc P1 r2' Q0, ZSqrt2.mul_comm P1 r2', ZSqrt2.mul_assoc r2' P1 Q0]
    · rw [ZSqrt2.mul_assoc r1' Q1, ← ZSqrt2.mul_assoc Q1 r2' Q0,
          ZSqrt2.mul_comm Q1 r2', ZSqrt2.mul_assoc r2' Q1 Q0,
          ZSqrt2.mul_comm Q1 Q0, ← ZSqrt2.mul_assoc r1' r2']
  have hcancel : ∀ X Y W : ZSqrt2,
      ZSqrt2.sub (ZSqrt2.sub X W) (ZSqrt2.sub Y W) = ZSqrt2.sub X Y := by
    intro X Y W
    unfold ZSqrt2.sub
    apply ZSqrt2.ext <;> dsimp only <;> omega
  rw [h1, h2, hcancel, ZSqrt2.mul_sub]

/-- Non-vanishing determinant transfer for the `D = -64` affine `α`-transformation
    (`c = 110`, `r₁' = 110 r₁`, `r₂' = 110 r₂`). -/
theorem D64_affine_det_ne_zero (P0 Q0 P1 Q1 : ZSqrt2)
    (hdet : ZSqrt2.sub (ZSqrt2.mul P0 Q1) (ZSqrt2.mul P1 Q0) ≠ ZSqrt2.zero) :
    let Q0' := ZSqrt2.mul kf_110r2_Z Q0
    let Q1' := ZSqrt2.mul kf_110r2_Z Q1
    let P0' := ZSqrt2.sub (ZSqrt2.scale 110 P0) (ZSqrt2.mul kf_110r1_Z Q0)
    let P1' := ZSqrt2.sub (ZSqrt2.scale 110 P1) (ZSqrt2.mul kf_110r1_Z Q1)
    ZSqrt2.sub (ZSqrt2.mul P0' Q1') (ZSqrt2.mul P1' Q0') ≠ ZSqrt2.zero := by
  intro Q0' Q1' P0' P1' h0
  rw [affine_det_transfer_ZSqrt2 110 kf_110r1_Z kf_110r2_Z P0 Q0 P1 Q1] at h0
  rcases (ZSqrt2.mul_eq_zero_iff _ _).mp h0 with hcr | hd
  · rcases (ZSqrt2.scale_eq_zero_iff 110 kf_110r2_Z).mp hcr with hc | hr
    · exact (by decide : (110 : Int) ≠ 0) hc
    · exact kf_110r2_Z_ne_zero hr
  · exact hdet hd

end CS4Measure
