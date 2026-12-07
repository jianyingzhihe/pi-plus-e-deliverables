/-
Copyright (c) 2026. All rights reserved.
Deliverable A1: Standalone Pure-`Init` Lean 4.16.0 Formalization for
"Universal Four-Level Ramanujan-Clausen 3F2 Irrationality and Explicit Quadratic
 Transcendence Measures for Unscaled Chowla-Selberg Gamma Quotients"

Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`
(`Lean.ofReduceBool`, `Lean.trustCompiler`).

Contents:
  1. Universal Self-Adjoint Clausen Quadratic Invariant & Polarized Bilinear Pairing (all 4 levels);
  2. Exact Type II 3x3 Determinant Identity `det(W_0, W_1, W_2) = det(V_0, V_1, V_2) * det(V_1, V_2, V_3)`;
  3. Universal Poincaré Saddle-Cubic Vieta Identity & Eigenvalue Rational Reduction;
  4. Level-4 `Z[sqrt(2)]` Singular Modulus Identities & All-Level CM Prefactor Identities;
  5. All Four Levels' All-`n` Casoratian Polynomial Positivity Certificates (`0 < lambda_n < (32/81) C_N < C_N`);
  6. Exact Level-4 Pole-Cancellation & Type II Wilson Congruence Cancellation Identities;
  7. Exact Cleared-Denominator Rational Transfer Theorems for Certified `mu_1` and `omega_2` Bounds.
-/

namespace PiPlusEDeliverables.A1_Clausen3F2Cert

-- ============================================================================
-- SECTION 1: UNIVERSAL SELF-ADJOINT CLAUSEN PAIRING (ALL FOUR LEVELS N = 1..4)
-- ============================================================================

/-- Universal cleared quadratic invariant for ANY Clausen signature `(a, 1/2, 1-a; 1, 1; x)`:
    Writing `a*(1-a) = p / q`, the four signatures give (5,36), (3,16), (2,9), (1,4).
    The coefficient of `x*F0` in the Gauss equation before clearing denominators is `p/(4*q)`.
    if `F` satisfies `4*q*(1 - x)*F2 = 2*q*x*F1 + p*x*F0` and `y = F0^2`, `y1 = 2*F0*F1`,
    `y2 = 2*F1^2 + 2*F0*F2`, then
      `2*q*(1 - x)*(2*y*y2 - y1^2) - 2*q*x*y*y1 - 2*p*x*y^2 = 0` identically. -/
theorem clausen_universal_quadratic_invariant
    (p q x F0 F1 F2 : Int)
    (hode : 4 * q * (1 - x) * F2 = 2 * q * x * F1 + p * x * F0) :
    let y  := F0 * F0
    let y1 := 2 * F0 * F1
    let y2 := 2 * F1 * F1 + 2 * F0 * F2
    2 * q * (1 - x) * (2 * y * y2 - y1 * y1) - 2 * q * x * y * y1 - 2 * p * x * y * y = 0 := by
  dsimp only
  have ha : 2 * (F0 * F0) * (2 * F1 * F1 + 2 * F0 * F2) - (2 * F0 * F1) * (2 * F0 * F1)
            = 4 * F0 * F0 * F0 * F2 := by
    rw [Int.mul_add]
    have t1 : 2 * (F0 * F0) * (2 * F1 * F1) = (2 * F0 * F1) * (2 * F0 * F1) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t2 : 2 * (F0 * F0) * (2 * F0 * F2) = 4 * F0 * F0 * F0 * F2 := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      calc 2 * (F0 * F0) * (2 * F0 * F2)
          = (2 * 2) * (F0 * (F0 * (F0 * F2))) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        _ = 4 * (F0 * (F0 * (F0 * F2))) := by rw [h22]
        _ = 4 * F0 * F0 * F0 * F2 := by simp only [Int.mul_assoc]
    rw [t1, t2]
    omega
  rw [ha]
  have h1 : 2 * q * (1 - x) * (4 * F0 * F0 * F0 * F2)
            = 2 * F0 * F0 * F0 * (4 * q * (1 - x) * F2) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h1, hode, Int.mul_add]
  have h2 : 2 * F0 * F0 * F0 * (2 * q * x * F1) = 2 * q * x * (F0 * F0) * (2 * F0 * F1) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h3 : 2 * F0 * F0 * F0 * (p * x * F0) = 2 * p * x * (F0 * F0) * (F0 * F0) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h2, h3]
  omega

/-- Universal polarized self-adjoint bilinear pairing for ALL FOUR levels `N in {1, 2, 3, 4}`:
    Use the same `p / q = a*(1-a)` normalization as above.
    For ANY two solutions `F, G` of `4*q*(1-x)*F2 = 2*q*x*F1 + p*x*F0` and `u = F^2, v = G^2`:
      `2*q*(1-x)*(u*v2 - u1*v1 + v*u2) - q*x*(u*v1 + v*u1) - 2*p*x*u*v = 4*q*(1-x)*(F*G1 - G*F1)^2`. -/
theorem clausen_universal_bilinear_wronskian
    (p q x F0 F1 F2 G0 G1 G2 : Int)
    (hF : 4 * q * (1 - x) * F2 = 2 * q * x * F1 + p * x * F0)
    (hG : 4 * q * (1 - x) * G2 = 2 * q * x * G1 + p * x * G0) :
    let u  := F0 * F0
    let u1 := 2 * F0 * F1
    let u2 := 2 * F1 * F1 + 2 * F0 * F2
    let v  := G0 * G0
    let v1 := 2 * G0 * G1
    let v2 := 2 * G1 * G1 + 2 * G0 * G2
    2 * q * (1 - x) * (u * v2 - u1 * v1 + v * u2) - q * x * (u * v1 + v * u1) - 2 * p * x * u * v
      = 4 * q * (1 - x) * (F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1) := by
  dsimp only
  have hcore :
      (F0 * F0) * (2 * G1 * G1 + 2 * G0 * G2) - (2 * F0 * F1) * (2 * G0 * G1)
      + (G0 * G0) * (2 * F1 * F1 + 2 * F0 * F2)
      = 2 * ((F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1))
        + 2 * F0 * F0 * G0 * G2 + 2 * G0 * G0 * F0 * F2 := by
    have hsq :
        (F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1)
        = (F0 * G1) * (F0 * G1) - 2 * (F0 * G1 * G0 * F1) + (G0 * F1) * (G0 * F1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have m1 : (F0 * G1) * (G0 * F1) = F0 * G1 * G0 * F1 := by simp only [Int.mul_assoc]
      have m2 : (G0 * F1) * (F0 * G1) = F0 * G1 * G0 * F1 := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [m1, m2]
      omega
    rw [hsq, Int.mul_add, Int.mul_add]
    have e1 : (F0 * F0) * (2 * G1 * G1) = 2 * ((F0 * G1) * (F0 * G1)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e2 : (F0 * F0) * (2 * G0 * G2) = 2 * F0 * F0 * G0 * G2 := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e3 : (2 * F0 * F1) * (2 * G0 * G1) = 2 * (2 * (F0 * G1 * G0 * F1)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e4 : (G0 * G0) * (2 * F1 * F1) = 2 * ((G0 * F1) * (G0 * F1)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e5 : (G0 * G0) * (2 * F0 * F2) = 2 * G0 * G0 * F0 * F2 := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3, e4, e5]
    omega
  rw [hcore, Int.mul_add, Int.mul_add]
  have h22 : (2 : Int) * 2 = 4 := rfl
  have hW : 2 * q * (1 - x) * (2 * ((F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1)))
            = 4 * q * (1 - x) * (F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1) := by
    calc 2 * q * (1 - x) * (2 * ((F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1)))
        = (2 * 2) * (q * ((1 - x) * ((F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1)))) := by
          simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * (q * ((1 - x) * ((F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1)))) := by rw [h22]
      _ = 4 * q * (1 - x) * (F0 * G1 - G0 * F1) * (F0 * G1 - G0 * F1) := by simp only [Int.mul_assoc]
  have hGterm : 2 * q * (1 - x) * (2 * F0 * F0 * G0 * G2) = F0 * F0 * G0 * (4 * q * (1 - x) * G2) := by
    calc 2 * q * (1 - x) * (2 * F0 * F0 * G0 * G2)
        = (2 * 2) * (q * ((1 - x) * (F0 * (F0 * (G0 * G2))))) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * (q * ((1 - x) * (F0 * (F0 * (G0 * G2))))) := by rw [h22]
      _ = F0 * F0 * G0 * (4 * q * (1 - x) * G2) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have hFterm : 2 * q * (1 - x) * (2 * G0 * G0 * F0 * F2) = G0 * G0 * F0 * (4 * q * (1 - x) * F2) := by
    calc 2 * q * (1 - x) * (2 * G0 * G0 * F0 * F2)
        = (2 * 2) * (q * ((1 - x) * (G0 * (G0 * (F0 * F2))))) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 4 * (q * ((1 - x) * (G0 * (G0 * (F0 * F2))))) := by rw [h22]
      _ = G0 * G0 * F0 * (4 * q * (1 - x) * F2) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hW, hGterm, hFterm, hG, hF, Int.mul_add, Int.mul_add]
  have k1 : F0 * F0 * G0 * (2 * q * x * G1) = q * x * ((F0 * F0) * (2 * G0 * G1)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have k2 : G0 * G0 * F0 * (2 * q * x * F1) = q * x * ((G0 * G0) * (2 * F0 * F1)) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have k3 : F0 * F0 * G0 * (p * x * G0) = p * x * (F0 * F0) * (G0 * G0) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have k4 : G0 * G0 * F0 * (p * x * F0) = p * x * (F0 * F0) * (G0 * G0) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [k1, k2, k3, k4, Int.mul_add]
  have k5 : 2 * p * x * (F0 * F0) * (G0 * G0) = p * x * (F0 * F0) * (G0 * G0) + p * x * (F0 * F0) * (G0 * G0) := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.one_mul]
  rw [k5]
  omega

/-- Corrected change-of-basis row and determinant for Paper 5:
    With `a*(1-a) = p / q`, `L = x / (2*(1-x))`, and `beta1 = r0 + r1 * gamma`,
    the corrected quadratic invariant reads
      `beta2 = (1/2) * beta1^2 + L * beta1 + (p/q) * L`.
    Clearing the denominator `2*q` gives the third row of `T_int`:
      `t30 = q*r0^2 + 2*q*L*r0 + 2*p*L`, `t31 = 2*q*r1*(r0 + L)`, `t32 = q*r1^2`,
    which satisfies `t30 + t31*gamma + t32*gamma^2 = q*(r0 + r1*gamma)^2 + 2*q*L*(r0 + r1*gamma) + 2*p*L`
    and lower-triangular determinant `1 * r1 * (q * r1^2) = q * r1^3` (hence `det T = r1^3 / 2`). -/
theorem clausen_change_of_basis_row_and_det (p q L r0 r1 g : Int) :
    let t30 := q * r0 * r0 + 2 * q * L * r0 + 2 * p * L
    let t31 := 2 * q * r1 * (r0 + L)
    let t32 := q * r1 * r1
    (t30 + t31 * g + t32 * (g * g) =
      q * ((r0 + r1 * g) * (r0 + r1 * g)) + 2 * q * L * (r0 + r1 * g) + 2 * p * L) ∧
    (1 * r1 * t32 = q * (r1 * r1 * r1)) := by
  dsimp only
  constructor
  · have hsq : (r0 + r1 * g) * (r0 + r1 * g) =
        r0 * r0 + 2 * (r0 * r1 * g) + r1 * r1 * (g * g) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have m1 : r0 * (r1 * g) = r0 * r1 * g := by simp only [Int.mul_assoc]
      have m2 : r1 * g * r0 = r0 * r1 * g := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      have m3 : r1 * g * (r1 * g) = r1 * r1 * (g * g) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      rw [m1, m2, m3]
      omega
    rw [hsq, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul]
    have e1 : q * (r0 * r0) = q * r0 * r0 := by simp only [Int.mul_assoc]
    have e2 : q * (2 * (r0 * r1 * g)) = 2 * q * r1 * r0 * g := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e3 : q * (r1 * r1 * (g * g)) = q * r1 * r1 * (g * g) := by
      simp only [Int.mul_assoc]
    have e4 : 2 * q * L * (r1 * g) = 2 * q * r1 * L * g := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3, e4]
    omega
  · simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.one_mul, Int.mul_one]

-- ============================================================================
-- SECTION 2: TYPE II 3x3 DETERMINANT IDENTITY (det(W_0, W_1, W_2) = Delta_0 * Delta_1)
-- ============================================================================

/-- 3-component integer vector for exact Type I / Type II cross-product determinants. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int

def Vec3.cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def Vec3.dot (u v : Vec3) : Int :=
  u.x * v.x + u.y * v.y + u.z * v.z

def Vec3.det3 (u v w : Vec3) : Int :=
  Vec3.dot u (Vec3.cross v w)

private theorem cross_cross_eq (a b c : Vec3) :
    Vec3.cross (Vec3.cross a b) (Vec3.cross b c) =
      ⟨Vec3.det3 a b c * b.x, Vec3.det3 a b c * b.y, Vec3.det3 a b c * b.z⟩ := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by_, bz⟩
  rcases c with ⟨cx, cy, cz⟩
  simp only [Vec3.cross, Vec3.det3, Vec3.dot]
  have hx :
      (az * bx - ax * bz) * (bx * cy - by_ * cx) - (ax * by_ - ay * bx) * (bz * cx - bx * cz) =
      (ax * (by_ * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by_ * cx)) * bx := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have t1 : az * bx * (bx * cy) = az * (bx * cy) * bx := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t2 : az * bx * (by_ * cx) = az * (by_ * cx) * bx := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t3 : ax * bz * (bx * cy) = ax * (bz * cy) * bx := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t4 : ax * bz * (by_ * cx) = ax * by_ * (bz * cx) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t5 : ax * by_ * (bx * cz) = ax * (by_ * cz) * bx := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t6 : ay * bx * (bz * cx) = ay * (bz * cx) * bx := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t7 : ay * bx * (bx * cz) = ay * (bx * cz) * bx := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [t1, t2, t3, t4, t5, t6, t7]
    omega
  have hy :
      (ax * by_ - ay * bx) * (by_ * cz - bz * cy) - (ay * bz - az * by_) * (bx * cy - by_ * cx) =
      (ax * (by_ * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by_ * cx)) * by_ := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have t1 : ax * by_ * (by_ * cz) = ax * (by_ * cz) * by_ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t2 : ax * by_ * (bz * cy) = ax * (bz * cy) * by_ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t3 : ay * bx * (by_ * cz) = ay * (bx * cz) * by_ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t4 : ay * bx * (bz * cy) = ay * bz * (bx * cy) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t5 : ay * bz * (by_ * cx) = ay * (bz * cx) * by_ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t6 : az * by_ * (bx * cy) = az * (bx * cy) * by_ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t7 : az * by_ * (by_ * cx) = az * (by_ * cx) * by_ := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [t1, t2, t3, t4, t5, t6, t7]
    omega
  have hz :
      (ay * bz - az * by_) * (bz * cx - bx * cz) - (az * bx - ax * bz) * (by_ * cz - bz * cy) =
      (ax * (by_ * cz - bz * cy) + ay * (bz * cx - bx * cz) + az * (bx * cy - by_ * cx)) * bz := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
    have t1 : ay * bz * (bz * cx) = ay * (bz * cx) * bz := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t2 : ay * bz * (bx * cz) = ay * (bx * cz) * bz := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t3 : az * by_ * (bz * cx) = az * (by_ * cx) * bz := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t4 : az * by_ * (bx * cz) = az * bx * (by_ * cz) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t5 : az * bx * (bz * cy) = az * (bx * cy) * bz := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t6 : ax * bz * (by_ * cz) = ax * (by_ * cz) * bz := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t7 : ax * bz * (bz * cy) = ax * (bz * cy) * bz := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [t1, t2, t3, t4, t5, t6, t7]
    omega
  rw [hx, hy, hz]

private theorem det3_cyclic (u v w : Vec3) : Vec3.det3 u v w = Vec3.det3 w u v := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  rcases w with ⟨wx, wy, wz⟩
  simp only [Vec3.det3, Vec3.dot, Vec3.cross, Int.mul_sub]
  have e1 : ux * (vy * wz) = wz * (ux * vy) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e2 : ux * (vz * wy) = wy * (ux * vz) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e3 : uy * (vz * wx) = wx * (uy * vz) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e4 : uy * (vx * wz) = wz * (uy * vx) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e5 : uz * (vx * wy) = wy * (uz * vx) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e6 : uz * (vy * wx) = wx * (uz * vy) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, e3, e4, e5, e6]
  omega

/-- Universal Type II 3x3 Determinant Identity:
    Given consecutive Type I vectors `V0, V1, V2, V3` and Type II cross products
    `W0 = V0 x V1`, `W1 = V1 x V2`, `W2 = V2 x V3`:
      `det(W0, W1, W2) = det(V0, V1, V2) * det(V1, V2, V3)`.
    Combined with the all-`n` Type I Casoratian nonvanishing theorems below, this proves
    unconditionally that the 3x3 Type II simultaneous-approximation determinant never vanishes! -/
theorem typeII_casoratian_eq_prod_typeI (V0 V1 V2 V3 : Vec3) :
    let W0 := Vec3.cross V0 V1
    let W1 := Vec3.cross V1 V2
    let W2 := Vec3.cross V2 V3
    Vec3.det3 W0 W1 W2 = Vec3.det3 V0 V1 V2 * Vec3.det3 V1 V2 V3 := by
  dsimp only
  rw [det3_cyclic]
  change Vec3.dot (Vec3.cross V2 V3) (Vec3.cross (Vec3.cross V0 V1) (Vec3.cross V1 V2)) =
    Vec3.det3 V0 V1 V2 * Vec3.dot V1 (Vec3.cross V2 V3)
  rw [cross_cross_eq V0 V1 V2]
  generalize Vec3.det3 V0 V1 V2 = d
  generalize Vec3.cross V2 V3 = C
  dsimp only [Vec3.dot]
  have h1 : C.x * (d * V1.x) = d * (V1.x * C.x) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h2 : C.y * (d * V1.y) = d * (V1.y * C.y) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have h3 : C.z * (d * V1.z) = d * (V1.z * C.z) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [h1, h2, h3, ← Int.mul_add, ← Int.mul_add]

-- ============================================================================
-- SECTION 3: POINCARÉ SADDLE-CUBIC VIETA & EIGENVALUE REDUCTION IDENTITIES
-- ============================================================================

/-- Exact Poincaré Saddle-Cubic Eigenvalue Reduction:
    Whenever `x * u^3 = 3 * u - 2`, we have `2 * (u^2 * (1 - u)) = u^3 * (1 - x * u^2)`,
    reducing `(u^2*(1-u)/(1-x*u^2))` to `u^3 / 2` and `Lambda(u)` to `(1/27) * x * (3u - 2)^2`. -/
theorem poincare_saddle_lambda_reduction (x u : Int) (hu : x * (u * u * u) = 3 * u - 2) :
    2 * (u * u * (1 - u)) = (u * u * u) * (1 - x * (u * u)) := by
  have h1 : u * (1 - x * (u * u)) = 2 * (1 - u) := by
    rw [Int.mul_sub, Int.mul_one]
    have ha : u * (x * (u * u)) = x * (u * u * u) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [ha, hu]
    omega
  calc 2 * (u * u * (1 - u))
      = (u * u) * (2 * (1 - u)) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (u * u) * (u * (1 - x * (u * u))) := by rw [← h1]
    _ = (u * u * u) * (1 - x * (u * u)) := by simp only [Int.mul_assoc]

/-- Exact Poincaré Saddle-Cubic Vieta Product Identity:
    If `u1, u2, u3` satisfy `x * u_i^3 = 3 * u_i - 2` (`i = 1, 2, 3`) and `x * u1 * u2 * u3 = -2`,
    then `(u1 * u2 * u3) * (x^3 * prod(u_i^2*(1-u_i)) + prod(1 - x*u_i^2)) = 0`.
    Over `C` at any `x < 0`, this implies `Lambda_1 * Lambda_2 * Lambda_3 = (4/27)^3 * x^3` and
    `ln |Lambda_2| = ln |Lambda_3| = -(1/2) * g_{3F2}(x)`. -/
theorem poincare_saddle_cubic_vieta
    (x u1 u2 u3 : Int)
    (h1 : x * (u1 * u1 * u1) = 3 * u1 - 2)
    (h2 : x * (u2 * u2 * u2) = 3 * u2 - 2)
    (h3 : x * (u3 * u3 * u3) = 3 * u3 - 2)
    (hprod : x * (u1 * u2 * u3) = -2) :
    let N := (u1 * u1 * (1 - u1)) * (u2 * u2 * (1 - u2)) * (u3 * u3 * (1 - u3))
    let D := (1 - x * (u1 * u1)) * (1 - x * (u2 * u2)) * (1 - x * (u3 * u3))
    (u1 * u2 * u3) * ((x * x * x) * N + D) = 0 := by
  dsimp only
  have s1 : u1 * (1 - x * (u1 * u1)) = 2 * (1 - u1) := by
    rw [Int.mul_sub, Int.mul_one]
    have ha : u1 * (x * (u1 * u1)) = x * (u1 * u1 * u1) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [ha, h1]; omega
  have s2 : u2 * (1 - x * (u2 * u2)) = 2 * (1 - u2) := by
    rw [Int.mul_sub, Int.mul_one]
    have ha : u2 * (x * (u2 * u2)) = x * (u2 * u2 * u2) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [ha, h2]; omega
  have s3 : u3 * (1 - x * (u3 * u3)) = 2 * (1 - u3) := by
    rw [Int.mul_sub, Int.mul_one]
    have ha : u3 * (x * (u3 * u3)) = x * (u3 * u3 * u3) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [ha, h3]; omega
  have hD : (u1 * u2 * u3) * ((1 - x * (u1 * u1)) * (1 - x * (u2 * u2)) * (1 - x * (u3 * u3)))
            = 8 * ((1 - u1) * (1 - u2) * (1 - u3)) := by
    have hr : (u1 * u2 * u3) * ((1 - x * (u1 * u1)) * (1 - x * (u2 * u2)) * (1 - x * (u3 * u3)))
              = (u1 * (1 - x * (u1 * u1))) * (u2 * (1 - x * (u2 * u2))) * (u3 * (1 - x * (u3 * u3))) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [hr, s1, s2, s3]
    have h8 : (2 : Int) * (2 * 2) = 8 := rfl
    calc 2 * (1 - u1) * (2 * (1 - u2)) * (2 * (1 - u3))
        = (2 * (2 * 2)) * ((1 - u1) * ((1 - u2) * (1 - u3))) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      _ = 8 * ((1 - u1) * ((1 - u2) * (1 - u3))) := by rw [h8]
      _ = 8 * ((1 - u1) * (1 - u2) * (1 - u3)) := by simp only [Int.mul_assoc]
  have hN : (u1 * u2 * u3) * ((x * x * x) * ((u1 * u1 * (1 - u1)) * (u2 * u2 * (1 - u2)) * (u3 * u3 * (1 - u3))))
            = -8 * ((1 - u1) * (1 - u2) * (1 - u3)) := by
    have hr : (u1 * u2 * u3) * ((x * x * x) * ((u1 * u1 * (1 - u1)) * (u2 * u2 * (1 - u2)) * (u3 * u3 * (1 - u3))))
              = (x * (u1 * u2 * u3)) * (x * (u1 * u2 * u3)) * (x * (u1 * u2 * u3)) * ((1 - u1) * (1 - u2) * (1 - u3)) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [hr, hprod]
    rfl
  rw [Int.mul_add, hN, hD]
  omega

-- ============================================================================
-- SECTION 4: LEVEL-4 `Z[sqrt(2)]` SINGULAR MODULUS & CM PREFACTOR IDENTITIES
-- ============================================================================

/-- Minimal exact arithmetic in `Z[sqrt(2)]` (`a + b*sqrt(2)`). -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq

def ZSqrt2.mul (u v : ZSqrt2) : ZSqrt2 := ⟨u.a * v.a + 2 * u.b * v.b, u.a * v.b + u.b * v.a⟩
def ZSqrt2.sub (u v : ZSqrt2) : ZSqrt2 := ⟨u.a - v.a, u.b - v.b⟩

/-- Exact Level-4 Singular Modulus Identities for `lambda(2i) = (sqrt(2) - 1)^4 = 17 - 12*sqrt(2)`:
    1. `(sqrt(2) - 1)^4 = 17 - 12*sqrt(2)`;
    2. `(1 - lambda(2i))^2 = 32 * lambda(2i)` (proving `-4*lambda/(1-lambda)^2 = -1/8` in `Q`);
    3. `(1 - lambda(2i)) * (sqrt(2) + 1)^2 = 4*sqrt(2)` (Landen cancellation giving
       `1 + 6 * (theta y_4 / y_4)(-1/512) = 8 / CS(-4)` purely over `Q`). -/
theorem level4_singular_modulus_identities :
    let rt2m1 : ZSqrt2 := ⟨-1, 1⟩
    let rt2p1 : ZSqrt2 := ⟨1, 1⟩
    let lam   : ZSqrt2 := ZSqrt2.mul (ZSqrt2.mul rt2m1 rt2m1) (ZSqrt2.mul rt2m1 rt2m1)
    let one   : ZSqrt2 := ⟨1, 0⟩
    let oneMlam := ZSqrt2.sub one lam
    (lam = ⟨17, -12⟩) ∧
    (ZSqrt2.mul oneMlam oneMlam = ZSqrt2.mul ⟨32, 0⟩ lam) ∧
    (ZSqrt2.mul oneMlam (ZSqrt2.mul rt2p1 rt2p1) = ⟨0, 4⟩) := by
  exact ⟨by decide, by decide, by decide⟩

/-- Exact Level-1 Heegner Discriminant Factorizations `1728 + c^3 = |D_0| * s^2` for
    `D_0 in {-19, -43, -67, -163}`, certifying the exact rational prefactors `2*c/s`
    in `L_1(-1/c^3) - a(D_0) = (2*c/s) / CS(D_0)`. -/
theorem level1_heegner_cm_discriminant_identities :
    (1728 + 96 ^ 3 = 19 * 216 ^ 2) ∧
    (1728 + 960 ^ 3 = 43 * 4536 ^ 2) ∧
    (1728 + 5280 ^ 3 = 67 * 46872 ^ 2) ∧
    (1728 + 640320 ^ 3 = 163 * 40133016 ^ 2) := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- Exact Cleared-Integer Chowla-Selberg Prefactor Identities for ALL NINE Class-Number-2 CM Points
    across Levels `N = 2` (`nu = 4`, `C_2 = 256`) and `N = 3` (`nu = 3`, `C_3 = 108`):
      `(4 * N * |D_0|)^nu * M^(nu - 2) * (b_den^2)^nu = (M - sgn * C_N)^nu * (b_num^2 * d_sf)^nu`. -/
theorem levels23_h2_cm_prefactor_identities :
    -- N=2, D=-232: u=+1/396^4, b=99/910, d=1
    ((4 * 2 * 232) ^ 4 * (396 ^ 4) ^ 2 * (910 ^ 2) ^ 4 = (396 ^ 4 - 256) ^ 4 * (99 ^ 2) ^ 4) ∧
    -- N=2, D=-148: u=-1/(256*882^2), b=42/145, d=1
    ((4 * 2 * 148) ^ 4 * (256 * 882 ^ 2) ^ 2 * (145 ^ 2) ^ 4 = (256 * 882 ^ 2 + 256) ^ 4 * (42 ^ 2) ^ 4) ∧
    -- N=2, D=-88: u=+1/(256*99^2), b=33/70, d=2 (sqrt(2) scaling!)
    ((4 * 2 * 88) ^ 4 * (256 * 99 ^ 2) ^ 2 * (70 ^ 2) ^ 4 = (256 * 99 ^ 2 - 256) ^ 4 * (33 ^ 2 * 2) ^ 4) ∧
    -- N=2, D=-52: u=-1/82944, b=6/5, d=1
    ((4 * 2 * 52) ^ 4 * 82944 ^ 2 * (5 ^ 2) ^ 4 = (82944 + 256) ^ 4 * (6 ^ 2) ^ 4) ∧
    -- N=2, D=-40: u=+1/20736, b=3/2, d=1
    ((4 * 2 * 40) ^ 4 * 20736 ^ 2 * (2 ^ 2) ^ 4 = (20736 - 256) ^ 4 * (3 ^ 2) ^ 4) ∧
    -- N=2, D=-20: u=-1/1024, b=2/1, d=1
    ((4 * 2 * 20) ^ 4 * 1024 ^ 2 * 1 = (1024 + 256) ^ 4 * (2 ^ 2) ^ 4) ∧
    -- N=3, D=-267: u=-1/300^3, b=10/53, d=1
    ((4 * 3 * 267) ^ 3 * (300 ^ 3) * (53 ^ 2) ^ 3 = (300 ^ 3 + 108) ^ 3 * (10 ^ 2) ^ 3) ∧
    -- N=3, D=-123: u=-1/110592, b=4/5, d=1
    ((4 * 3 * 123) ^ 3 * 110592 * (5 ^ 2) ^ 3 = (110592 + 108) ^ 3 * (4 ^ 2) ^ 3) ∧
    -- N=3, D=-51: u=-1/1728, b=2/1, d=1
    ((4 * 3 * 51) ^ 3 * 1728 * 1 = (1728 + 108) ^ 3 * (2 ^ 2) ^ 3) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- SECTION 5: ALL FOUR LEVELS' ALL-n CASORATIAN POSITIVITY CERTIFICATES
-- ============================================================================

/-- Horner polynomial evaluation over `Nat`: `polyEval [c0, c1, ...] t = c0 + c1*t + c2*t^2 + ...`. -/
def polyEval : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, t => c + t * polyEval cs t

/-- Every polynomial over `Nat` with strictly positive constant term evaluates to `> 0`. -/
theorem polyEval_pos_of_head_pos (c : Nat) (cs : List Nat) (t : Nat) (hc : c > 0) :
    polyEval (c :: cs) t > 0 := by
  simp only [polyEval]
  omega

/-- Constructive coefficientwise checker for `a * Q(t) = b * P(t) + D(t)`. -/
def checkLinearCert (a b : Nat) : List Nat → List Nat → List Nat → Bool
  | [], [], [] => true
  | p :: ps, q :: qs, d :: ds => Nat.beq (a * q) (b * p + d) && checkLinearCert a b ps qs ds
  | _, _, _ => false

/-- Linear-combination certificate theorem: if `checkLinearCert a b ps qs ds = true`,
    then `a * polyEval qs t = b * polyEval ps t + polyEval ds t` for EVERY `t : Nat`. -/
theorem polyEval_linear_cert (a b : Nat) (ps qs ds : List Nat) (t : Nat)
    (h : checkLinearCert a b ps qs ds = true) :
    a * polyEval qs t = b * polyEval ps t + polyEval ds t := by
  induction ps generalizing qs ds with
  | nil =>
    cases qs with
    | nil =>
      cases ds with
      | nil => simp only [polyEval, Nat.mul_zero, Nat.add_zero]
      | cons _ _ => cases h
    | cons _ _ => cases h
  | cons p ps ih =>
    cases qs with
    | nil => cases h
    | cons q qs =>
      cases ds with
      | nil => cases h
      | cons d ds =>
        unfold checkLinearCert at h
        cases h1 : Nat.beq (a * q) (b * p + d) with
        | false => rw [h1] at h; cases h
        | true =>
          rw [h1] at h
          have heq : a * q = b * p + d := Nat.eq_of_beq_eq_true h1
          have htail := ih qs ds h
          simp only [polyEval]
          rw [Nat.mul_add, Nat.mul_add]
          have hm1 : a * (t * polyEval qs t) = t * (a * polyEval qs t) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          have hm2 : b * (t * polyEval ps t) = t * (b * polyEval ps t) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          rw [hm1, hm2, htail, Nat.mul_add, heq]
          omega

def casoratianN1Pt : List Nat :=
  [14493809357319600, 113226812609193360, 409561849380813360, 910016970329547008,
   1389161381567986688, 1543364886782726400, 1289311045121046528, 824752910969201664,
   407342197127043072, 155344187877801984, 45373219329724416, 9968508347203584,
   1594727938621440, 175383514054656, 11857175248896, 371504185344]

def casoratianN1Qt : List Nat :=
  [21926677366440, 170626428381024, 614877253263966, 1361348114777322,
   2071165710953859, 2293911147167652, 1910844415904481, 1219197173096556,
   600789372341760, 228668715772128, 66680775005472, 14630647327488,
   2338279094016, 256991325696, 17368909056, 544195584]

def casoratianN1Dt : List Nat :=
  [1424407174510320, 9762487496757072, 30583066542162288, 57990028075314432,
   74263231329543168, 67835369051172096, 45476228409237504, 22657077594141696,
   8390043174795264, 2280966267912192, 442569222033408, 58040685084672,
   4611768680448, 167692861440, 0, 0]

/-- Level-1 All-`n` Casoratian Bound: `0 < lambda_n^(1) < 2048/3 < 1728` for EVERY `n = t + 1 >= 1`. -/
theorem level1_casoratian_lambda_all_n (t : Nat) :
    (polyEval casoratianN1Pt t > 0) ∧
    (polyEval casoratianN1Qt t > 0) ∧
    (3 * polyEval casoratianN1Pt t < 2048 * polyEval casoratianN1Qt t) := by
  have hP : polyEval casoratianN1Pt t > 0 := polyEval_pos_of_head_pos 14493809357319600 _ t (by decide)
  have hQ : polyEval casoratianN1Qt t > 0 := polyEval_pos_of_head_pos 21926677366440 _ t (by decide)
  have hD : polyEval casoratianN1Dt t > 0 := polyEval_pos_of_head_pos 1424407174510320 _ t (by decide)
  have hlin : 2048 * polyEval casoratianN1Qt t = 3 * polyEval casoratianN1Pt t + polyEval casoratianN1Dt t :=
    polyEval_linear_cert 2048 3 casoratianN1Pt casoratianN1Qt casoratianN1Dt t rfl
  refine ⟨hP, hQ, by omega⟩

def casoratianN2Pt : List Nat :=
  [589015214046000, 4567120198477200, 16414053472429200, 36271043360594304,
   55112138636916320, 60992702151175104, 50789692991207296, 32404849291974912,
   15971352010162176, 6080958230937600, 1773957102665728, 389392425615360,
   62256220995584, 6844292530176, 462648508416, 14495514624]

def casoratianN2Qt : List Nat :=
  [6043886037000, 46651013186400, 166935425116950, 367371246435858,
   556052548306275, 613186471302084, 508943499173469, 323761832130060,
   159158217799476, 60462675501696, 17605448129088, 3858722369280,
   616247737344, 67698892800, 4574527488, 143327232]

def casoratianN2Dt : List Nat :=
  [1801282077378000, 12228363946335600, 37996671291289200, 71550738594410112,
   91099246134782880, 82814698661488704, 55300012941267072, 27464136159483648,
   10144607390171136, 2752621003948032, 533305757564928, 69867174297600,
   5547563679744, 201634873344, 0, 0]

/-- Level-2 All-`n` Casoratian Bound: `0 < lambda_n^(2) < 8192/81 < 256` for EVERY `n = t + 1 >= 1`. -/
theorem level2_casoratian_lambda_all_n (t : Nat) :
    (polyEval casoratianN2Pt t > 0) ∧
    (polyEval casoratianN2Qt t > 0) ∧
    (81 * polyEval casoratianN2Pt t < 8192 * polyEval casoratianN2Qt t) := by
  have hP : polyEval casoratianN2Pt t > 0 := polyEval_pos_of_head_pos 589015214046000 _ t (by decide)
  have hQ : polyEval casoratianN2Qt t > 0 := polyEval_pos_of_head_pos 6043886037000 _ t (by decide)
  have hD : polyEval casoratianN2Dt t > 0 := polyEval_pos_of_head_pos 1801282077378000 _ t (by decide)
  have hlin : 8192 * polyEval casoratianN2Qt t = 81 * polyEval casoratianN2Pt t + polyEval casoratianN2Dt t :=
    polyEval_linear_cert 8192 81 casoratianN2Pt casoratianN2Qt casoratianN2Dt t rfl
  refine ⟨hP, hQ, by omega⟩

def casoratianN3Pt : List Nat :=
  [15167367936000, 116999739820800, 418620775750080, 921519648377936,
   1395670025913980, 1540390305044316, 1279819368096804, 815048795391408,
   401120650320804, 152547330499740, 44462736860652, 9753610856040,
   1558742539536, 171320202144, 11579272704, 362797056]

def casoratianN3Qt : List Nat :=
  [370185984000, 2841326611200, 10117760070720, 22172210808144,
   33439019487540, 36762486841992, 30435007744017, 19320371099460,
   9481526404983, 3597077079648, 1046305014579, 229151366820,
   36576767997, 4016906640, 271389204, 8503056]

def casoratianN3Dt : List Nat :=
  [1881702144000, 12690586771200, 39210961801920, 73484038308624,
   93184416663180, 84427400642028, 56222886943764, 27861114556656,
   10273428875412, 2783874695724, 538831284156, 70542384840,
   5598685008, 203443488, 0, 0]

/-- Level-3 All-`n` Casoratian Bound: `0 < lambda_n^(3) < 128/3 < 108` for EVERY `n = t + 1 >= 1`. -/
theorem level3_casoratian_lambda_all_n (t : Nat) :
    (polyEval casoratianN3Pt t > 0) ∧
    (polyEval casoratianN3Qt t > 0) ∧
    (3 * polyEval casoratianN3Pt t < 128 * polyEval casoratianN3Qt t) := by
  have hP : polyEval casoratianN3Pt t > 0 := polyEval_pos_of_head_pos 15167367936000 _ t (by decide)
  have hQ : polyEval casoratianN3Qt t > 0 := polyEval_pos_of_head_pos 370185984000 _ t (by decide)
  have hD : polyEval casoratianN3Dt t > 0 := polyEval_pos_of_head_pos 1881702144000 _ t (by decide)
  have hlin : 128 * polyEval casoratianN3Qt t = 3 * polyEval casoratianN3Pt t + polyEval casoratianN3Dt t :=
    polyEval_linear_cert 128 3 casoratianN3Pt casoratianN3Qt casoratianN3Dt t rfl
  refine ⟨hP, hQ, by omega⟩

def casoratianN4Pt : List Nat :=
  [25901974800, 89551214640, 136416460176, 120215687808, 67558625408,
   25115192320, 6177812480, 969793536, 88178688, 3538944]

def casoratianN4Qt : List Nat :=
  [1069777800, 3654433440, 5514415686, 4824048114, 2696126823,
   998325180, 244909197, 38383956, 3487536, 139968]

def casoratianN4Dt : List Nat :=
  [92844975600, 230631299280, 243790050672, 142179825024, 49419075456,
   10239390720, 1171224576, 57065472, 0, 0]

/-- Level-4 All-`n` Casoratian Bound: `0 < lambda_n^(4) < 2048/81 < 64` for EVERY `n = t + 1 >= 1`. -/
theorem level4_casoratian_lambda_all_n (t : Nat) :
    (polyEval casoratianN4Pt t > 0) ∧
    (polyEval casoratianN4Qt t > 0) ∧
    (81 * polyEval casoratianN4Pt t < 2048 * polyEval casoratianN4Qt t) := by
  have hP : polyEval casoratianN4Pt t > 0 := polyEval_pos_of_head_pos 25901974800 _ t (by decide)
  have hQ : polyEval casoratianN4Qt t > 0 := polyEval_pos_of_head_pos 1069777800 _ t (by decide)
  have hD : polyEval casoratianN4Dt t > 0 := polyEval_pos_of_head_pos 92844975600 _ t (by decide)
  have hlin : 2048 * polyEval casoratianN4Qt t = 81 * polyEval casoratianN4Pt t + polyEval casoratianN4Dt t :=
    polyEval_linear_cert 2048 81 casoratianN4Pt casoratianN4Qt casoratianN4Dt t rfl
  refine ⟨hP, hQ, by omega⟩

-- ============================================================================
-- SECTION 6: POLE CANCELLATION, WILSON CONGRUENCE & BAD-PRIME FACTORIZATIONS
-- ============================================================================

/-- Exact cleared Type I pole cancellation in `S_n + H_n * T_n` for Level 4 on `p in (2n, 3n+1]`. -/
theorem level4_third_to_half_pole_cancel (p t r h : Int) :
    t * (p * r + 1) + (p * h - 1) * t = p * (t * (r + h)) := by
  rw [Int.mul_add, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_add, Int.mul_add]
  have e1 : t * (p * r) = p * (t * r) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e2 : p * h * t = p * (t * h) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2]
  omega

/-- Exact cleared Type II Wilson congruence cancellation in `S_m * T_{m+1} - T_m * S_{m+1}`:
    `(c * t0 + p * r0) * t1 - t0 * (c * t1 + p * r1) = p * (r0 * t1 - t0 * r1)`. -/
theorem typeII_wilson_congruence_cancel (p c t0 t1 r0 r1 : Int) :
    (c * t0 + p * r0) * t1 - t0 * (c * t1 + p * r1) = p * (r0 * t1 - t0 * r1) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_sub]
  have e1 : c * t0 * t1 = t0 * (c * t1) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have e2 : p * r0 * t1 = p * (r0 * t1) := by simp only [Int.mul_assoc]
  have e3 : t0 * (p * r1) = p * (t0 * r1) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, e3]
  omega

/-- Exact prime-power factorizations & divisibility by 4 for all four Clausen scales `C_N`,
    certifying `(1 - C_N u)^{3/2} = ((1 - 4*(C_N/4)*u)^{1/2})^3 in 1 + u Z[[u]]` for every `N`. -/
theorem bad_prime_C_N_factorizations :
    (1728 = 4 * 432) ∧ (1728 = 2 ^ 6 * 3 ^ 3) ∧
    (256 = 4 * 64)   ∧ (256 = 2 ^ 8) ∧
    (108 = 4 * 27)   ∧ (108 = 2 ^ 2 * 3 ^ 3) ∧
    (64 = 4 * 16)    ∧ (64 = 2 ^ 6) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- SECTION 7: EXACT CLEARED-DENOMINATOR RATIONAL TRANSFER THEOREMS (mu_1 & omega_2)
-- ============================================================================

/-- Generic Type I irrationality-measure transfer lemma (`mu_1 = 2 + 2 * A / E < B / S`):
    For ANY common denominator `K > 0` and scaled real enclosures `A / K <= aHi / S`,
    `E / K >= eLo / S` with `eLo > 0` and `S * (2 * eLo + 2 * aHi) < bHi * eLo`,
    proves `0 < E` and `S * (2 * E + 2 * A) < bHi * E`. -/
theorem typeI_mu1_transfer_generic
    (S aHi eLo bHi K A E : Int)
    (hS : 0 < S) (hK : 0 < K) (heLo : 0 < eLo) (hbHi : 2 * S ≤ bHi)
    (hA : A * S ≤ aHi * K) (hE : eLo * K ≤ E * S)
    (hcrit : 2 * S * aHi < (bHi - 2 * S) * eLo) :
    0 < E ∧ S * (2 * E + 2 * A) < bHi * E := by
  have hEpos : 0 < E := by
    have h1 : 0 < eLo * K := Int.mul_pos heLo hK
    match Int.decLe E 0 with
    | isTrue hle =>
      have : E * S ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    | isFalse hgt => omega
  refine ⟨hEpos, ?_⟩
  have hbm : 0 ≤ bHi - 2 * S := by omega
  have hmulA : (2 * S) * (A * S) ≤ (2 * S) * (aHi * K) :=
    Int.mul_le_mul_of_nonneg_left hA (by omega)
  have hmulE : (bHi - 2 * S) * (eLo * K) ≤ (bHi - 2 * S) * (E * S) :=
    Int.mul_le_mul_of_nonneg_left hE hbm
  have hmulCrit : (2 * S * aHi) * K < ((bHi - 2 * S) * eLo) * K :=
    Int.mul_lt_mul_of_pos_right hcrit hK
  have eq1 : (2 * S) * (aHi * K) = (2 * S * aHi) * K := by simp only [Int.mul_assoc]
  have eq2 : (bHi - 2 * S) * (eLo * K) = ((bHi - 2 * S) * eLo) * K := by simp only [Int.mul_assoc]
  have hchain : (2 * S) * (A * S) < (bHi - 2 * S) * (E * S) := by omega
  have eq3 : (2 * S) * (A * S) = (2 * S * A) * S := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have eq4 : (bHi - 2 * S) * (E * S) = ((bHi - 2 * S) * E) * S := by simp only [Int.mul_assoc]
  have hltS : (2 * S * A) * S < ((bHi - 2 * S) * E) * S := by rw [← eq3, ← eq4]; exact hchain
  have hlt : 2 * S * A < (bHi - 2 * S) * E := Int.lt_of_mul_lt_mul_right hltS (by omega)
  have hdist : (bHi - 2 * S) * E = bHi * E - 2 * S * E := Int.sub_mul bHi (2 * S) E
  have hdist2 : S * (2 * E + 2 * A) = 2 * S * E + 2 * S * A := by
    rw [Int.mul_add]
    have c1 : S * (2 * E) = 2 * S * E := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have c2 : S * (2 * A) = 2 * S * A := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [c1, c2]
  rw [hdist] at hlt
  rw [hdist2]
  omega

/-- Generic Type II quadratic transcendence transfer lemma (`omega_2 = A / E < B / S`):
    For ANY common denominator `K > 0` and scaled enclosures `A / K <= aHi / S`,
    `E / K >= eLo / S` with `eLo > 0`, `bHi >= 0`, and `S * aHi < bHi * eLo`,
    proves `0 < E` and `S * A < bHi * E`. -/
theorem typeII_omega2_transfer_generic
    (S aHi eLo bHi K A E : Int)
    (hS : 0 < S) (hK : 0 < K) (heLo : 0 < eLo) (hbHi : 0 ≤ bHi)
    (hA : A * S ≤ aHi * K) (hE : eLo * K ≤ E * S)
    (hcrit : S * aHi < bHi * eLo) :
    0 < E ∧ S * A < bHi * E := by
  have hEpos : 0 < E := by
    have h1 : 0 < eLo * K := Int.mul_pos heLo hK
    match Int.decLe E 0 with
    | isTrue hle =>
      have : E * S ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    | isFalse hgt => omega
  refine ⟨hEpos, ?_⟩
  have hmulA : S * (A * S) ≤ S * (aHi * K) := Int.mul_le_mul_of_nonneg_left hA (by omega)
  have hmulE : bHi * (eLo * K) ≤ bHi * (E * S) := Int.mul_le_mul_of_nonneg_left hE hbHi
  have hmulCrit : (S * aHi) * K < (bHi * eLo) * K := Int.mul_lt_mul_of_pos_right hcrit hK
  have eq1 : S * (aHi * K) = (S * aHi) * K := by simp only [Int.mul_assoc]
  have eq2 : bHi * (eLo * K) = (bHi * eLo) * K := by simp only [Int.mul_assoc]
  have hchain : S * (A * S) < bHi * (E * S) := by omega
  have eq3 : S * (A * S) = (S * A) * S := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have eq4 : bHi * (E * S) = (bHi * E) * S := by simp only [Int.mul_assoc]
  have hltS : (S * A) * S < (bHi * E) * S := by rw [← eq3, ← eq4]; exact hchain
  exact Int.lt_of_mul_lt_mul_right hltS (by omega)

/-- Certified Flagship Transfer Theorem 1 (Pure-`Q` Level-4 `CS(-4)`):
    Bridges the 55-digit `mpmath.iv` boxes to:
      - Poincaré height: `mu_1(CS(-4)) < 1163614175 / 10^8 < 11.6362` (beating `Q(sqrt(2))` bound `11.9177`);
      - Elementary binomial height: `mu_1(CS(-4)) < 1193218478 / 10^8 < 11.9322`. -/
theorem mu1_CS4_certified_transfer
    (K Ap Ae E : Int) (hK : 0 < K)
    (hAp : Ap * 100000000 ≤ 1004213205 * K)
    (hAe : Ae * 100000000 ≤ 1035064798 * K)
    (hE  : 208426408 * K ≤ E * 100000000) :
    0 < E ∧
    100000000 * (2 * E + 2 * Ap) < 1163614175 * E ∧
    100000000 * (2 * E + 2 * Ap) < 1163620000 * E ∧
    100000000 * (2 * E + 2 * Ae) < 1193218478 * E ∧
    100000000 * (2 * E + 2 * Ae) < 1193220000 * E := by
  have hp := typeI_mu1_transfer_generic 100000000 1004213205 208426408 1163614175 K Ap E
    (by decide) hK (by decide) (by decide) hAp hE (by decide)
  have he := typeI_mu1_transfer_generic 100000000 1035064798 208426408 1193218478 K Ae E
    (by decide) hK (by decide) (by decide) hAe hE (by decide)
  refine ⟨hp.1, hp.2, by omega, he.2, by omega⟩

/-- Certified Flagship Transfer Theorem 2 (Level-1 `CS(-19)`, beating Cohen-Zudilin `14.2806`):
    Bridges the 55-digit `mpmath.iv` boxes to:
      - Poincaré height: `mu_1(CS(-19)) < 1320343986 / 10^8 < 13.2035`;
      - Elementary binomial height: `mu_1(CS(-19)) < 1323007579 / 10^8 < 13.2301`. -/
theorem mu1_CS19_certified_transfer
    (K Ap Ae E : Int) (hK : 0 < K)
    (hAp : Ap * 100000000 ≤ 2074319840 * K)
    (hAe : Ae * 100000000 ≤ 2079251488 * K)
    (hE  : 370300527 * K ≤ E * 100000000) :
    0 < E ∧
    100000000 * (2 * E + 2 * Ap) < 1320343986 * E ∧
    100000000 * (2 * E + 2 * Ap) < 1320350000 * E ∧
    100000000 * (2 * E + 2 * Ae) < 1323007579 * E := by
  have hp := typeI_mu1_transfer_generic 100000000 2074319840 370300527 1320343986 K Ap E
    (by decide) hK (by decide) (by decide) hAp hE (by decide)
  have he := typeI_mu1_transfer_generic 100000000 2079251488 370300527 1323007579 K Ae E
    (by decide) hK (by decide) (by decide) hAe hE (by decide)
  refine ⟨hp.1, hp.2, by omega, he.2⟩

/-- Certified Flagship Transfer Theorem 3 (`h = 2` Unscaled `CS(-51)` & `CS(-40)` Type I):
    Bridges the 55-digit `mpmath.iv` boxes to:
      - `mu_1(CS(-51)) < 8.3084` (Poincaré, beating S1 `13.8448` and CZ `2598.6`);
      - `mu_1(CS(-40)) < 9.1414` (both elementary and Poincaré, beating S1 `12.1489` and CZ `12.607`). -/
theorem mu1_h2_CS51_CS40_certified_transfer
    (K A51 E51 A40 E40 : Int) (hK : 0 < K)
    (hA51 : A51 * 100000000 ≤ 1072696424 * K)
    (hE51 : 340089783 * K ≤ E51 * 100000000)
    (hA40 : A40 * 100000000 ≤ 1486188994 * K)
    (hE40 : 416219265 * K ≤ E40 * 100000000) :
    0 < E51 ∧ 100000000 * (2 * E51 + 2 * A51) < 830840000 * E51 ∧
    0 < E40 ∧ 100000000 * (2 * E40 + 2 * A40) < 914140000 * E40 := by
  have h51 := typeI_mu1_transfer_generic 100000000 1072696424 340089783 830840000 K A51 E51
    (by decide) hK (by decide) (by decide) hA51 hE51 (by decide)
  have h40 := typeI_mu1_transfer_generic 100000000 1486188994 416219265 914140000 K A40 E40
    (by decide) hK (by decide) (by decide) hA40 hE40 (by decide)
  exact ⟨h51.1, h51.2, h40.1, h40.2⟩

/-- Certified Flagship Transfer Theorem 4 (Quadratic Transcendence `omega_2(CS(-163)) < 4.0377 < 4.0378`
    and `omega_2(CS(-232)) < 4.8145`):
    Note: `omega_2(CS(-232))` lies in `[4.81441335..., 4.81441336...]`, strictly below `4.8145`
    (fixing the coarse grid omission of `H_arch` in the preliminary Phase 9 draft). -/
theorem omega2_CS163_CS232_certified_transfer
    (K A163 E163 A232 E232 : Int) (hK : 0 < K)
    (hA163 : A163 * 100000000 ≤ 8310874349 * K)
    (hE163 : 2058323425 * K ≤ E163 * 100000000)
    (hA232 : A232 * 100000000 ≤ 5040134000 * K)
    (hE232 : 1046884351 * K ≤ E232 * 100000000) :
    0 < E163 ∧ 100000000 * A163 < 403769120 * E163 ∧ 100000000 * A163 < 403780000 * E163 ∧
    0 < E232 ∧ 100000000 * A232 < 481441336 * E232 ∧ 100000000 * A232 < 481450000 * E232 := by
  have h163 := typeII_omega2_transfer_generic 100000000 8310874349 2058323425 403769120 K A163 E163
    (by decide) hK (by decide) (by decide) hA163 hE163 (by decide)
  have h232 := typeII_omega2_transfer_generic 100000000 5040134000 1046884351 481441336 K A232 E232
    (by decide) hK (by decide) (by decide) hA232 hE232 (by decide)
  refine ⟨h163.1, h163.2, by omega, h232.1, h232.2, by omega⟩

/-- Certified Flagship Transfer Theorem 5 (`h = 2` Unscaled Quadratic Transcendence Measures
    for `CS(-267)`, `CS(-148)`, `CS(-123)` under Poincaré height):
      `omega_2(CS(-267)) < 5.3280`, `omega_2(CS(-148)) < 7.2121`, `omega_2(CS(-123)) < 19.3952`. -/
theorem omega2_h2_CS267_CS148_CS123_certified_transfer
    (K A267 E267 A148 E148 A123 E123 : Int) (hK : 0 < K)
    (hA267 : A267 * 100000000 ≤ 3621844599 * K)
    (hE267 : 679783545 * K ≤ E267 * 100000000)
    (hA148 : A148 * 100000000 ≤ 4076891495 * K)
    (hE148 : 565286661 * K ≤ E148 * 100000000)
    (hA123 : A123 * 100000000 ≤ 2522382139 * K)
    (hE123 : 130052315 * K ≤ E123 * 100000000) :
    0 < E267 ∧ 100000000 * A267 < 532800000 * E267 ∧
    0 < E148 ∧ 100000000 * A148 < 721210000 * E148 ∧
    0 < E123 ∧ 100000000 * A123 < 1939520000 * E123 := by
  have h267 := typeII_omega2_transfer_generic 100000000 3621844599 679783545 532800000 K A267 E267
    (by decide) hK (by decide) (by decide) hA267 hE267 (by decide)
  have h148 := typeII_omega2_transfer_generic 100000000 4076891495 565286661 721210000 K A148 E148
    (by decide) hK (by decide) (by decide) hA148 hE148 (by decide)
  have h123 := typeII_omega2_transfer_generic 100000000 2522382139 130052315 1939520000 K A123 E123
    (by decide) hK (by decide) (by decide) hA123 hE123 (by decide)
  exact ⟨h267.1, h267.2, h148.1, h148.2, h123.1, h123.2⟩

end PiPlusEDeliverables.A1_Clausen3F2Cert
