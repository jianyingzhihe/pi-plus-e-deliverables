/-!
  B1_ResonanceQmCert.lean
  Standalone pure-`Init` Lean 4.16.0 algebraic certificate for Paper #6 (B1):
  "Infinite Algebraic q_m -> 1^- Resonance Sequence (q_m^m + q_m - 1 = 0)
   with tr.deg_Q Q(e_{q_m}(1), E_{q_m}(1), zeta_{q_m}^*(2)) = 3
   and Quantitative Nesterenko-Philippon Blowup Theorem"

  Dependencies: PURE `Init` ONLY (zero Mathlib, zero `sorry`, zero `Classical.choice`,
                zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).

  Public Certified Theorems (19):
    Section 2 (Selmer 1956 & Ljunggren 1960):
      1. `selmer_divisibility_all_k`
      2. `ZOmega.selmer_phi6_root_iff`
      3. `ZOmega.ljunggren_trinomial_phi6_iff`
      4. `ZOmega.s2_trinomial_never_phi6`
    Section 3 (Uniqueness of Rational Resonance 1 - q = q^{r/s}):
      5. `unique_rational_resonance_r_ge_s`
      6. `no_rational_resonance_r_lt_s`
    Section 4 (All-m Finite-Product Telescoping Identities, s = 1 & s = 2):
      7. `qPoch_split`
      8. `qPoch_shift_resonance_s1_neg`
      9. `qPoch_shift_resonance_s1_pos`
     10. `qPoch_shift_resonance_s2_neg`
     11. `qPoch_shift_resonance_s2_pos`
     12. `qPoch_even_odd_split`
     13. `qPoch_sign_pair_identity`
    Section 5 (Modular, Jacobi Quintic, s = 2 Weight-0 Dependence, & Resultant Core):
     14. `fricke_level2_cubic_factorization`
     15. `modular_eta_xi_discriminant_identity`
     16. `modular_eta_xi_j_invariant_identity`
     17. `jacobi_quintic_coupling_identity`
     18. `s2_weight0_algebraic_dependence`
     19. `resultant_reduction_shift_all_m`
-/

namespace B1ResonanceQmCert

-- ============================================================================
-- Section 1: Minimal Pure-Init Commutative Ring (`CRing`)
-- ============================================================================

class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRingTheory

variable {R : Type} [CRing R]

local instance : OfNat R 0 := ⟨CRing.zero⟩
local instance : OfNat R 1 := ⟨CRing.one⟩
local instance : Add R := ⟨CRing.add⟩
local instance : Neg R := ⟨CRing.neg⟩
local instance : Sub R := ⟨fun a b => CRing.add a (CRing.neg b)⟩
local instance : Mul R := ⟨CRing.mul⟩

def rpow (x : R) : Nat → R
  | 0 => CRing.one
  | n + 1 => CRing.mul (rpow x n) x

local instance : HPow R Nat R := ⟨rpow⟩

private theorem rzero_add (a : R) : (0 : R) + a = a := CRing.zero_add a
private theorem radd_comm (a b : R) : a + b = b + a := CRing.add_comm a b
private theorem radd_assoc (a b c : R) : a + b + c = a + (b + c) := CRing.add_assoc a b c
private theorem radd_left_neg (a : R) : -a + a = (0 : R) := CRing.add_left_neg a

private theorem radd_zero (a : R) : a + (0 : R) = a := by
  rw [radd_comm, rzero_add]

private theorem radd_right_neg (a : R) : a + -a = (0 : R) := by
  rw [radd_comm, radd_left_neg]

private theorem rsub_eq (a b : R) : a - b = a + -b := rfl
private theorem rmul_comm (a b : R) : a * b = b * a := CRing.mul_comm a b
private theorem rmul_assoc (a b c : R) : a * b * c = a * (b * c) := CRing.mul_assoc a b c
private theorem rone_mul (a : R) : (1 : R) * a = a := CRing.one_mul a

private theorem rmul_one (a : R) : a * (1 : R) = a := by
  rw [rmul_comm, rone_mul]

private theorem rleft_distrib (a b c : R) : a * (b + c) = a * b + a * c :=
  CRing.left_distrib a b c

private theorem rright_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [rmul_comm, rleft_distrib, rmul_comm c a, rmul_comm c b]

private theorem radd_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← radd_assoc, ← radd_assoc, radd_left_neg, rzero_add, rzero_add] at h1
  exact h1

private theorem rmul_zero (a : R) : a * (0 : R) = (0 : R) := by
  have h : a * (0 : R) + a * (0 : R) = a * (0 : R) + (0 : R) := by
    rw [← rleft_distrib, radd_zero, radd_zero]
  exact radd_left_cancel h

private theorem rneg_eq_of_add_eq_zero {a b : R} (h : a + b = (0 : R)) : b = -a := by
  have h1 : a + b = a + -a := by rw [h, radd_right_neg]
  exact radd_left_cancel h1

private theorem rneg_neg (a : R) : -(-a) = a := by
  symm
  exact rneg_eq_of_add_eq_zero (radd_left_neg a)

private theorem rneg_add (a b : R) : -(a + b) = -a + -b := by
  symm
  apply rneg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b)
      = (a + -a) + (b + -b) := by
          rw [radd_assoc, ← radd_assoc b (-a), radd_comm b (-a), radd_assoc (-a) b, ← radd_assoc]
    _ = (0 : R) + (0 : R) := by rw [radd_right_neg, radd_right_neg]
    _ = (0 : R) := radd_zero 0

private theorem rmul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply rneg_eq_of_add_eq_zero
  rw [← rleft_distrib, radd_right_neg, rmul_zero]

private theorem rneg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [rmul_comm, rmul_neg, rmul_comm]

private theorem rleft_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [rsub_eq, rsub_eq, rleft_distrib, rmul_neg]

private theorem rright_sub (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [rsub_eq, rsub_eq, rright_distrib, rneg_mul]

private theorem rpow_zero (x : R) : x ^ 0 = (1 : R) := rfl
private theorem rpow_succ (x : R) (n : Nat) : x ^ (n + 1) = (x ^ n) * x := rfl

private theorem rpow_one (x : R) : x ^ 1 = x := by
  rw [rpow_succ, rpow_zero, rone_mul]

private theorem rpow_add (x : R) (a b : Nat) : x ^ (a + b) = (x ^ a) * (x ^ b) := by
  induction b with
  | zero => rw [Nat.add_zero, rpow_zero, rmul_one]
  | succ b ih =>
    rw [Nat.add_succ, rpow_succ, ih, rpow_succ, rmul_assoc]

private theorem rpow_mul (x : R) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rw [Nat.mul_zero, rpow_zero, rpow_zero]
  | succ b ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow_succ]

private theorem radd_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [rsub_eq, radd_assoc, radd_right_neg, radd_zero]

private theorem r_eq_sub_of_add_eq {a b c : R} (h : a + b = c) : c - b = a := by
  rw [← h, radd_sub_cancel]

-- ============================================================================
-- Section 2: Selmer (1956) Cyclotomic Divisibility Over Any Commutative Ring R
-- ============================================================================

/-- Explicit quotient family Q_k(x) satisfying (x^2 - x + 1) * Q_k(x) = x^{6k+5} + x - 1
    in ANY commutative ring R (including Z[x]). -/
def selmerQuot (x : R) : Nat → R
  | 0 => x ^ 3 + x ^ 2 - 1
  | k + 1 => x ^ 6 * selmerQuot x k + (-(x ^ 5) + x ^ 3 + x ^ 2 - 1)

private theorem selmer_base_identity (x : R) :
    (x ^ 2 - x + 1) * (x ^ 3 + x ^ 2 - 1) = x ^ 5 + x - 1 := by
  have h23 : x ^ 2 * x ^ 3 = x ^ 5 := (rpow_add x 2 3).symm
  have h22 : x ^ 2 * x ^ 2 = x ^ 4 := (rpow_add x 2 2).symm
  have h13 : x * x ^ 3 = x ^ 4 := by
    calc x * x ^ 3 = x ^ 1 * x ^ 3 := by rw [rpow_one]
      _ = x ^ 4 := (rpow_add x 1 3).symm
  have h12 : x * x ^ 2 = x ^ 3 := by
    calc x * x ^ 2 = x ^ 1 * x ^ 2 := by rw [rpow_one]
      _ = x ^ 3 := (rpow_add x 1 2).symm
  rw [rright_distrib, rright_sub, rone_mul]
  rw [rleft_sub, rleft_distrib, rleft_sub, rleft_distrib]
  rw [h23, h22, h13, h12, rmul_one, rmul_one]
  rw [rsub_eq, rsub_eq, rsub_eq, rsub_eq, rsub_eq]
  rw [rneg_add, rneg_add, rneg_neg]
  have hstep1 : (x ^ 5 + x ^ 4 + -(x ^ 2)) + (-(x ^ 4) + -(x ^ 3) + x)
      = x ^ 5 + -(x ^ 2) + -(x ^ 3) + x := by
    calc (x ^ 5 + x ^ 4 + -(x ^ 2)) + (-(x ^ 4) + -(x ^ 3) + x)
        = x ^ 5 + ((x ^ 4 + -(x ^ 2)) + (-(x ^ 4) + (-(x ^ 3) + x))) := by
            rw [radd_assoc, radd_assoc (x^5), ← radd_assoc (x^4) (-(x^2)), radd_assoc (-(x^4))]
      _ = x ^ 5 + ((x ^ 4 + -(x ^ 4)) + (-(x ^ 2) + (-(x ^ 3) + x))) := by
            congr 1
            rw [radd_assoc (x^4), radd_comm (-(x^2)), radd_assoc (-(x^4)),
                radd_comm (-(x^3) + x) (-(x^2)), ← radd_assoc (x^4)]
      _ = x ^ 5 + ((0 : R) + (-(x ^ 2) + (-(x ^ 3) + x))) := by rw [radd_right_neg]
      _ = x ^ 5 + -(x ^ 2) + -(x ^ 3) + x := by
            rw [rzero_add, ← radd_assoc, ← radd_assoc]
  rw [hstep1]
  calc (x ^ 5 + -(x ^ 2) + -(x ^ 3) + x) + (x ^ 3 + x ^ 2 + -(1 : R))
      = (x ^ 5 + x + -(1 : R)) + ((-(x ^ 3) + x ^ 3) + (-(x ^ 2) + x ^ 2)) := by
          rw [radd_assoc (x^5 + -(x^2)) (-(x^3)) x]
          rw [radd_comm (-(x^3)) x]
          rw [← radd_assoc (x^5 + -(x^2)) x (-(x^3))]
          rw [radd_assoc (x^5) (-(x^2)) x, radd_comm (-(x^2)) x, ← radd_assoc (x^5) x (-(x^2))]
          rw [radd_assoc ((x^5 + x) + -(x^2)) (-(x^3)) ((x^3 + x^2) + -(1 : R))]
          rw [← radd_assoc (-(x^3)) (x^3 + x^2) (-(1 : R))]
          rw [← radd_assoc (-(x^3)) (x^3) (x^2)]
          rw [radd_assoc (x^5 + x) (-(x^2)) (((-(x^3) + x^3) + x^2) + -(1 : R))]
          rw [radd_comm (((-(x^3) + x^3) + x^2)) (-(1 : R))]
          rw [← radd_assoc (-(x^2)) (-(1 : R)) ((-(x^3) + x^3) + x^2)]
          rw [radd_comm (-(x^2)) (-(1 : R))]
          rw [radd_assoc (-(1 : R)) (-(x^2)) ((-(x^3) + x^3) + x^2)]
          rw [← radd_assoc (x^5 + x) (-(1 : R))]
          congr 1
          rw [radd_comm (-(x^2)), radd_assoc, radd_comm (x^2) (-(x^2))]
    _ = (x ^ 5 + x + -(1 : R)) + ((0 : R) + (0 : R)) := by rw [radd_left_neg, radd_left_neg]
    _ = x ^ 5 + x + -(1 : R) := by rw [radd_zero, radd_zero]

private theorem selmer_step_identity (x : R) :
    (x ^ 2 - x + 1) * (-(x ^ 5) + x ^ 3 + x ^ 2 - 1) = -(x ^ 7) + x ^ 6 + x - 1 := by
  have h25 : x ^ 2 * x ^ 5 = x ^ 7 := (rpow_add x 2 5).symm
  have h23 : x ^ 2 * x ^ 3 = x ^ 5 := (rpow_add x 2 3).symm
  have h22 : x ^ 2 * x ^ 2 = x ^ 4 := (rpow_add x 2 2).symm
  have h15 : x * x ^ 5 = x ^ 6 := by
    calc x * x ^ 5 = x ^ 1 * x ^ 5 := by rw [rpow_one]
      _ = x ^ 6 := (rpow_add x 1 5).symm
  have h13 : x * x ^ 3 = x ^ 4 := by
    calc x * x ^ 3 = x ^ 1 * x ^ 3 := by rw [rpow_one]
      _ = x ^ 4 := (rpow_add x 1 3).symm
  have h12 : x * x ^ 2 = x ^ 3 := by
    calc x * x ^ 2 = x ^ 1 * x ^ 2 := by rw [rpow_one]
      _ = x ^ 3 := (rpow_add x 1 2).symm
  rw [rright_distrib, rright_sub, rone_mul]
  rw [rleft_sub, rleft_distrib, rleft_distrib, rmul_neg, h25, h23, h22, rmul_one]
  rw [rleft_sub, rleft_distrib, rleft_distrib, rmul_neg, h15, h13, h12, rmul_one]
  rw [rsub_eq, rsub_eq, rsub_eq, rsub_eq, rsub_eq]
  rw [rneg_add, rneg_add, rneg_add, rneg_neg, rneg_neg]
  have h1 : (-(x ^ 7) + x ^ 5 + x ^ 4 + -(x ^ 2)) + (x ^ 6 + -(x ^ 4) + -(x ^ 3) + x)
      = (-(x ^ 7) + x ^ 6 + x) + (x ^ 5 + -(x ^ 3) + -(x ^ 2)) := by
    calc (-(x ^ 7) + x ^ 5 + x ^ 4 + -(x ^ 2)) + (x ^ 6 + -(x ^ 4) + -(x ^ 3) + x)
        = (-(x ^ 7) + x ^ 5 + -(x ^ 2)) + (x ^ 4 + -(x ^ 4)) + (x ^ 6 + -(x ^ 3) + x) := by
            rw [radd_assoc (-(x^7) + x^5) (x^4) (-(x^2)), radd_comm (x^4) (-(x^2)),
                ← radd_assoc (-(x^7) + x^5) (-(x^2)) (x^4)]
            rw [radd_assoc (x^6) (-(x^4)) (-(x^3))]
            rw [radd_comm (x^6) (-(x^4) + -(x^3))]
            rw [radd_assoc (-(x^4)) (-(x^3)) (x^6)]
            rw [radd_assoc (-(x^4)) (-(x^3) + x^6) x]
            rw [radd_assoc (-(x^7) + x^5 + -(x^2)) (x^4)]
            rw [← radd_assoc (x^4) (-(x^4))]
            rw [← radd_assoc (-(x^7) + x^5 + -(x^2)) (x^4 + -(x^4))]
            congr 1
            rw [radd_comm (-(x^3)) (x^6)]
      _ = (-(x ^ 7) + x ^ 5 + -(x ^ 2)) + (x ^ 6 + -(x ^ 3) + x) := by
            rw [radd_right_neg, radd_zero]
      _ = (-(x ^ 7) + x ^ 6 + x) + (x ^ 5 + -(x ^ 3) + -(x ^ 2)) := by
            rw [radd_assoc (-(x^7)) (x^5) (-(x^2))]
            rw [radd_assoc (-(x^7)) (x^5 + -(x^2))]
            rw [radd_comm (x^5 + -(x^2)) (x^6 + -(x^3) + x)]
            rw [radd_assoc (x^6) (-(x^3)) x, radd_comm (-(x^3)) x, ← radd_assoc (x^6) x (-(x^3))]
            rw [radd_assoc (x^6 + x) (-(x^3)) (x^5 + -(x^2))]
            rw [← radd_assoc (-(x^7)) (x^6 + x)]
            rw [← radd_assoc (-(x^7)) (x^6) x]
            congr 1
            rw [radd_comm (-(x^3)) (x^5 + -(x^2))]
            rw [radd_assoc (x^5) (-(x^2)) (-(x^3)), radd_comm (-(x^2)) (-(x^3)),
                ← radd_assoc (x^5) (-(x^3)) (-(x^2))]
  rw [h1]
  calc (-(x ^ 7) + x ^ 6 + x) + (x ^ 5 + -(x ^ 3) + -(x ^ 2)) + (-(x ^ 5) + x ^ 3 + x ^ 2 + -(1 : R))
      = (-(x ^ 7) + x ^ 6 + x + -(1 : R)) +
        ((x ^ 5 + -(x ^ 5)) + ((-(x ^ 3) + x ^ 3) + (-(x ^ 2) + x ^ 2))) := by
          rw [radd_assoc (-(x^7) + x^6 + x)]
          rw [radd_comm (-(x^5) + x^3 + x^2) (-(1 : R))]
          rw [← radd_assoc (x^5 + -(x^3) + -(x^2)) (-(1 : R))]
          rw [radd_comm (x^5 + -(x^3) + -(x^2)) (-(1 : R))]
          rw [radd_assoc (-(1 : R)) (x^5 + -(x^3) + -(x^2))]
          rw [← radd_assoc (-(x^7) + x^6 + x) (-(1 : R))]
          congr 1
          rw [radd_assoc (x^5) (-(x^3)) (-(x^2))]
          rw [radd_assoc (-(x^5)) (x^3) (x^2)]
          rw [radd_assoc (x^5) (-(x^3) + -(x^2)) (-(x^5) + (x^3 + x^2))]
          rw [← radd_assoc (-(x^3) + -(x^2)) (-(x^5)) (x^3 + x^2)]
          rw [radd_comm (-(x^3) + -(x^2)) (-(x^5))]
          rw [radd_assoc (-(x^5)) (-(x^3) + -(x^2)) (x^3 + x^2)]
          rw [← radd_assoc (x^5) (-(x^5))]
          congr 1
          rw [radd_assoc (-(x^3)) (-(x^2)) (x^3 + x^2)]
          rw [← radd_assoc (-(x^2)) (x^3) (x^2)]
          rw [radd_comm (-(x^2)) (x^3)]
          rw [radd_assoc (x^3) (-(x^2)) (x^2)]
          rw [← radd_assoc (-(x^3)) (x^3)]
    _ = (-(x ^ 7) + x ^ 6 + x + -(1 : R)) + ((0 : R) + ((0 : R) + (0 : R))) := by
          rw [radd_right_neg, radd_left_neg, radd_left_neg]
    _ = -(x ^ 7) + x ^ 6 + x + -(1 : R) := by rw [radd_zero, radd_zero, radd_zero]

/-- **Theorem 2.1 (Selmer Divisibility, All k >= 0)**:
    In ANY commutative ring R, (x^2 - x + 1) divides (x^{6k+5} + x - 1) for every k : Nat,
    with explicit witness `selmerQuot x k`. -/
theorem selmer_divisibility_all_k (x : R) (k : Nat) :
    (x ^ 2 - x + 1) * selmerQuot x k = x ^ (6 * k + 5) + x - 1 := by
  induction k with
  | zero =>
    simpa [selmerQuot] using selmer_base_identity x
  | succ k ih =>
    simp only [selmerQuot]
    rw [rleft_distrib, ← rmul_assoc, rmul_comm (x ^ 2 - x + 1) (x ^ 6),
        rmul_assoc (x ^ 6), ih, selmer_step_identity x]
    have hpow1 : x ^ 6 * x ^ (6 * k + 5) = x ^ (6 * (k + 1) + 5) := by
      rw [← rpow_add]
      have heq : 6 + (6 * k + 5) = 6 * (k + 1) + 5 := by omega
      rw [heq]
    have hpow7 : x ^ 6 * x = x ^ 7 := rfl
    rw [rleft_sub, rleft_distrib, hpow1, hpow7, rmul_one]
    rw [rsub_eq, rsub_eq, rsub_eq]
    calc (x ^ (6 * (k + 1) + 5) + x ^ 7 + -(x ^ 6)) + (-(x ^ 7) + x ^ 6 + x + -(1 : R))
        = (x ^ (6 * (k + 1) + 5) + x + -(1 : R)) + ((x ^ 7 + -(x ^ 7)) + (-(x ^ 6) + x ^ 6)) := by
            rw [radd_assoc (-(x^7) + x^6) x (-(1 : R))]
            rw [radd_assoc (-(x^7)) (x^6) (x + -(1 : R))]
            rw [radd_assoc (x ^ (6 * (k + 1) + 5)) (x ^ 7) (-(x ^ 6))]
            rw [radd_assoc (x ^ (6 * (k + 1) + 5)) (x ^ 7 + -(x ^ 6))]
            rw [radd_comm (-(x ^ 7)) (x ^ 6 + (x + -(1 : R)))]
            rw [radd_comm (x ^ 6) (x + -(1 : R))]
            rw [radd_assoc (x + -(1 : R)) (x ^ 6) (-(x ^ 7))]
            rw [← radd_assoc (x ^ 7 + -(x ^ 6)) (x + -(1 : R))]
            rw [radd_comm (x ^ 7 + -(x ^ 6)) (x + -(1 : R))]
            rw [radd_assoc (x + -(1 : R)) (x ^ 7 + -(x ^ 6))]
            rw [← radd_assoc (x ^ (6 * (k + 1) + 5)) (x + -(1 : R))]
            rw [← radd_assoc (x ^ (6 * (k + 1) + 5)) x (-(1 : R))]
            congr 1
            rw [radd_assoc (x ^ 7) (-(x ^ 6)) (x ^ 6 + -(x ^ 7))]
            rw [← radd_assoc (-(x ^ 6)) (x ^ 6) (-(x ^ 7))]
            rw [radd_comm (-(x ^ 6) + x ^ 6) (-(x ^ 7))]
            rw [← radd_assoc (x ^ 7) (-(x ^ 7))]
      _ = (x ^ (6 * (k + 1) + 5) + x + -(1 : R)) + ((0 : R) + (0 : R)) := by
            rw [radd_right_neg, radd_left_neg]
      _ = x ^ (6 * (k + 1) + 5) + x + -(1 : R) := by rw [radd_zero, radd_zero]

-- ============================================================================
-- Section 4 (placed inside CRingTheory): All-m Finite-Product Telescoping
-- ============================================================================

/-- Finite q-Pochhammer symbol (a; q)_N = prod_{k=0}^{N-1} (1 - a * q^k). -/
def qPoch (a q : R) : Nat → R
  | 0 => 1
  | n + 1 => qPoch a q n * (1 - a * q ^ n)

private theorem qPoch_zero (a q : R) : qPoch a q 0 = (1 : R) := rfl
private theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) := rfl

/-- **Theorem 4.0 (Universal q-Pochhammer Splitting)**:
    (a; q)_k * (a * q^k; q)_N = (a; q)_{k+N}. -/
theorem qPoch_split (a q : R) (k N : Nat) :
    qPoch a q k * qPoch (a * q ^ k) q N = qPoch a q (k + N) := by
  induction N with
  | zero =>
    rw [qPoch_zero, rmul_one, Nat.add_zero]
  | succ N ih =>
    rw [qPoch_succ, ← rmul_assoc, ih, Nat.add_succ, qPoch_succ]
    rw [rmul_assoc a (q ^ k) (q ^ N), ← rpow_add]

/-- **Theorem 4.1 (s = 1 Resonance Reduction for e_{q_m}(1), All m >= 1, All N)**:
    If q^m + q = 1, then (q; q)_{m-1} * (1 - q; q)_N = (q; q)_{m-1+N}. -/
theorem qPoch_shift_resonance_s1_neg (q : R) (m N : Nat) (hm : 1 ≤ m)
    (hres : q ^ m + q = 1) :
    qPoch q q (m - 1) * qPoch (1 - q) q N = qPoch q q (m - 1 + N) := by
  have h1q : (1 : R) - q = q * q ^ (m - 1) := by
    have hpow : q * q ^ (m - 1) = q ^ m := by
      calc q * q ^ (m - 1) = q ^ 1 * q ^ (m - 1) := by rw [rpow_one]
        _ = q ^ (1 + (m - 1)) := (rpow_add q 1 (m - 1)).symm
        _ = q ^ m := by congr 1; omega
    rw [hpow]
    exact r_eq_sub_of_add_eq hres
  rw [h1q]
  exact qPoch_split q q (m - 1) N

/-- **Theorem 4.2 (s = 1 Resonance Reduction for E_{q_m}(1), All m >= 1, All N)**:
    If q^m + q = 1, then (-q; q)_{m-1} * (-(1 - q); q)_N = (-q; q)_{m-1+N}. -/
theorem qPoch_shift_resonance_s1_pos (q : R) (m N : Nat) (hm : 1 ≤ m)
    (hres : q ^ m + q = 1) :
    qPoch (-q) q (m - 1) * qPoch (-((1 : R) - q)) q N = qPoch (-q) q (m - 1 + N) := by
  have h1q : -((1 : R) - q) = (-q) * q ^ (m - 1) := by
    have hpow : q * q ^ (m - 1) = q ^ m := by
      calc q * q ^ (m - 1) = q ^ 1 * q ^ (m - 1) := by rw [rpow_one]
        _ = q ^ (1 + (m - 1)) := (rpow_add q 1 (m - 1)).symm
        _ = q ^ m := by congr 1; omega
    rw [rneg_mul, hpow]
    congr 1
    exact r_eq_sub_of_add_eq hres
  rw [h1q]
  exact qPoch_split (-q) q (m - 1) N

/-- **Theorem 4.3 (s = 2 Resonance Reduction for e_q(1), All k >= 0, All N)**:
    If u^{2k+1} + u^2 = 1 and q = u^2, then (u; q)_k * (1 - q; q)_N = (u; q)_{k+N}. -/
theorem qPoch_shift_resonance_s2_neg (u : R) (k N : Nat)
    (hres : u ^ (2 * k + 1) + u ^ 2 = 1) :
    qPoch u (u ^ 2) k * qPoch ((1 : R) - u ^ 2) (u ^ 2) N = qPoch u (u ^ 2) (k + N) := by
  have h1q : (1 : R) - u ^ 2 = u * (u ^ 2) ^ k := by
    have hpow : u * (u ^ 2) ^ k = u ^ (2 * k + 1) := by
      rw [← rpow_mul, rmul_comm u (u ^ (2 * k))]
      rfl
    rw [hpow]
    exact r_eq_sub_of_add_eq hres
  rw [h1q]
  exact qPoch_split u (u ^ 2) k N

/-- **Theorem 4.4 (s = 2 Resonance Reduction for E_q(1), All k >= 0, All N)**:
    If u^{2k+1} + u^2 = 1 and q = u^2, then (-u; q)_k * (-(1 - q); q)_N = (-u; q)_{k+N}. -/
theorem qPoch_shift_resonance_s2_pos (u : R) (k N : Nat)
    (hres : u ^ (2 * k + 1) + u ^ 2 = 1) :
    qPoch (-u) (u ^ 2) k * qPoch (-((1 : R) - u ^ 2)) (u ^ 2) N = qPoch (-u) (u ^ 2) (k + N) := by
  have h1q : -((1 : R) - u ^ 2) = (-u) * (u ^ 2) ^ k := by
    have hpow : u * (u ^ 2) ^ k = u ^ (2 * k + 1) := by
      rw [← rpow_mul, rmul_comm u (u ^ (2 * k))]
      rfl
    rw [rneg_mul, hpow]
    congr 1
    exact r_eq_sub_of_add_eq hres
  rw [h1q]
  exact qPoch_split (-u) (u ^ 2) k N

/-- **Theorem 4.5 (Finite Even-Odd Splitting of (u; u)_{2N})**:
    (u; u^2)_N * (u^2; u^2)_N = (u; u)_{2N} for every N : Nat. -/
theorem qPoch_even_odd_split (u : R) (N : Nat) :
    qPoch u (u ^ 2) N * qPoch (u ^ 2) (u ^ 2) N = qPoch u u (2 * N) := by
  induction N with
  | zero => exact rmul_one (1 : R)
  | succ N ih =>
    have h2 : 2 * (N + 1) = (2 * N + 1) + 1 := by omega
    rw [h2, qPoch_succ u u (2 * N + 1), qPoch_succ u u (2 * N), ← ih]
    rw [qPoch_succ u (u ^ 2) N, qPoch_succ (u ^ 2) (u ^ 2) N]
    have hodd : u * (u ^ 2) ^ N = u * u ^ (2 * N) := by rw [← rpow_mul]
    have heven : u ^ 2 * (u ^ 2) ^ N = u * u ^ (2 * N + 1) := by
      rw [← rpow_mul, ← rpow_add]
      calc u ^ (2 + 2 * N) = u ^ (1 + (2 * N + 1)) := by congr 1; omega
        _ = u ^ 1 * u ^ (2 * N + 1) := rpow_add u 1 (2 * N + 1)
        _ = u * u ^ (2 * N + 1) := by rw [rpow_one]
    rw [hodd, heven]
    calc (qPoch u (u ^ 2) N * (1 - u * u ^ (2 * N))) *
          (qPoch (u ^ 2) (u ^ 2) N * (1 - u * u ^ (2 * N + 1)))
        = (qPoch u (u ^ 2) N * ((1 - u * u ^ (2 * N)) * qPoch (u ^ 2) (u ^ 2) N)) *
          (1 - u * u ^ (2 * N + 1)) := by
            rw [← rmul_assoc (qPoch u (u ^ 2) N * (1 - u * u ^ (2 * N))),
                rmul_assoc (qPoch u (u ^ 2) N)]
      _ = (qPoch u (u ^ 2) N * (qPoch (u ^ 2) (u ^ 2) N * (1 - u * u ^ (2 * N)))) *
          (1 - u * u ^ (2 * N + 1)) := by rw [rmul_comm (1 - u * u ^ (2 * N))]
      _ = (qPoch u (u ^ 2) N * qPoch (u ^ 2) (u ^ 2) N * (1 - u * u ^ (2 * N))) *
          (1 - u * u ^ (2 * N + 1)) := by rw [← rmul_assoc (qPoch u (u ^ 2) N)]

/-- **Theorem 4.6 (Finite Sign-Pairing Identity -> Euler's (-u; u)_inf = (u^2; u^2)_inf / (u; u)_inf)**:
    (u; u)_N * (-u; u)_N = (u^2; u^2)_N for every N : Nat. -/
theorem qPoch_sign_pair_identity (u : R) (N : Nat) :
    qPoch u u N * qPoch (-u) u N = qPoch (u ^ 2) (u ^ 2) N := by
  induction N with
  | zero => exact rmul_one (1 : R)
  | succ N ih =>
    rw [qPoch_succ, qPoch_succ, qPoch_succ, ← ih]
    have hdiff : ((1 : R) - u * u ^ N) * ((1 : R) - (-u) * u ^ N) = (1 : R) - u ^ 2 * (u ^ 2) ^ N := by
      have hsq : (u * u ^ N) * (u * u ^ N) = u ^ 2 * (u ^ 2) ^ N := by
        rw [← rpow_mul, ← rpow_add]
        have h1 : u * u ^ N = u ^ (N + 1) := by rw [rmul_comm]; rfl
        rw [h1, ← rpow_add]
        congr 1; omega
      have hneg : (1 : R) - (-u) * u ^ N = (1 : R) + u * u ^ N := by
        rw [rneg_mul, rsub_eq, rneg_neg]
      rw [hneg, rright_sub, rleft_distrib, rone_mul, rone_mul, rleft_distrib, rmul_one, hsq]
      rw [rsub_eq, rneg_add]
      calc ((1 : R) + u * u ^ N) + (-(u * u ^ N) + -(u ^ 2 * (u ^ 2) ^ N))
          = (1 : R) + ((u * u ^ N + -(u * u ^ N)) + -(u ^ 2 * (u ^ 2) ^ N)) := by
              rw [radd_assoc (1 : R), radd_assoc (u * u ^ N)]
        _ = (1 : R) + ((0 : R) + -(u ^ 2 * (u ^ 2) ^ N)) := by rw [radd_right_neg]
        _ = (1 : R) - u ^ 2 * (u ^ 2) ^ N := by rw [rzero_add, rsub_eq]
    calc (qPoch u u N * (1 - u * u ^ N)) * (qPoch (-u) u N * (1 - (-u) * u ^ N))
        = (qPoch u u N * ((1 - u * u ^ N) * qPoch (-u) u N)) * (1 - (-u) * u ^ N) := by
            rw [← rmul_assoc (qPoch u u N * (1 - u * u ^ N)), rmul_assoc (qPoch u u N)]
      _ = (qPoch u u N * (qPoch (-u) u N * (1 - u * u ^ N))) * (1 - (-u) * u ^ N) := by
            rw [rmul_comm (1 - u * u ^ N)]
      _ = (qPoch u u N * qPoch (-u) u N) * ((1 - u * u ^ N) * (1 - (-u) * u ^ N)) := by
            rw [← rmul_assoc (qPoch u u N), rmul_assoc]
      _ = (qPoch u u N * qPoch (-u) u N) * (1 - u ^ 2 * (u ^ 2) ^ N) := by rw [hdiff]

/-- **Theorem 5.6 (Euclidean Resultant Shift Core for Norm Blowup, All m >= k)**:
    In ANY commutative ring R, if x^{m - k} = 1 (with k <= m), then
    x^m + x - 1 = x^k + x - 1 (in particular for k = 1, x^m + x - 1 = 2x - 1). -/
theorem resultant_reduction_shift_all_m (x : R) (m k : Nat)
    (hkm : k ≤ m) (hroot : x ^ (m - k) = 1) :
    x ^ m + x - 1 = x ^ k + x - 1 := by
  have hm : x ^ m = x ^ k := by
    have heq : m = (m - k) + k := (Nat.sub_add_cancel hkm).symm
    calc x ^ m = x ^ ((m - k) + k) := congrArg (fun n => x ^ n) heq
      _ = x ^ (m - k) * x ^ k := rpow_add x (m - k) k
      _ = (1 : R) * x ^ k := by rw [hroot]
      _ = x ^ k := rone_mul (x ^ k)
  rw [hm]

end CRingTheory

-- ============================================================================
-- Section 2B: Exact Cyclotomic Ring Z[omega] = Z[x]/(x^2 - x + 1)
-- ============================================================================

/-- Exact integer representation of the cyclotomic ring Z[omega] = Z[x]/(x^2 - x + 1),
    where `⟨a, b⟩` represents `a + b * omega` with `omega^2 = omega - 1`. -/
structure ZOmega where
  re : Int
  im : Int
  deriving DecidableEq

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one : ZOmega := ⟨1, 0⟩
def omega : ZOmega := ⟨0, 1⟩

def add (z w : ZOmega) : ZOmega := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : ZOmega) : ZOmega := ⟨-z.re, -z.im⟩
def mul (z w : ZOmega) : ZOmega :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re + z.im * w.im⟩

def pow (z : ZOmega) : Nat → ZOmega
  | 0 => one
  | n + 1 => mul (pow z n) z

private theorem omega_pow6 : pow omega 6 = one := rfl

private theorem mul_one (z : ZOmega) : mul z one = z := by
  cases z with | mk a b => simp [mul, one]

private theorem one_mul (z : ZOmega) : mul one z = z := by
  cases z with | mk a b => simp [mul, one]

private theorem mul_assoc (x y z : ZOmega) : mul (mul x y) z = mul x (mul y z) := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  cases z with | mk e f =>
    simp only [mul]
    congr 1
    · simp [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega
    · simp [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega

private theorem pow_add (z : ZOmega) (a b : Nat) : pow z (a + b) = mul (pow z a) (pow z b) := by
  induction b with
  | zero => simp [pow, mul_one]
  | succ b ih =>
    rw [Nat.add_succ, pow, ih, pow, mul_assoc]

private theorem omega_pow_mod6 (n : Nat) : pow omega n = pow omega (n % 6) := by
  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  have hmul6 : ∀ k : Nat, pow omega (6 * k) = one := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, ih, omega_pow6, one_mul]
  calc pow omega n = pow omega (6 * (n / 6) + n % 6) := congrArg (pow omega) hdiv
    _ = mul (pow omega (6 * (n / 6))) (pow omega (n % 6)) := pow_add omega _ _
    _ = mul one (pow omega (n % 6)) := by rw [hmul6]
    _ = pow omega (n % 6) := one_mul _

/-- **Theorem 2.2 (Exact Selmer Cyclotomic Criterion, All m : Nat)**:
    omega^m + omega - 1 = 0 in Z[omega] if and only if m % 6 = 5. -/
theorem selmer_phi6_root_iff (m : Nat) :
    add (add (pow omega m) omega) (neg one) = zero ↔ m % 6 = 5 := by
  rw [omega_pow_mod6 m]
  have hlt : m % 6 < 6 := Nat.mod_lt m (by decide)
  match hr : m % 6 with
  | 0 => simp [pow, omega, add, neg, one, zero, mul]
  | 1 => simp [pow, omega, add, neg, one, zero, mul]
  | 2 => simp [pow, omega, add, neg, one, zero, mul]
  | 3 => simp [pow, omega, add, neg, one, zero, mul]
  | 4 => simp [pow, omega, add, neg, one, zero, mul]
  | 5 => simp [pow, omega, add, neg, one, zero, mul]
  | _ + 6 => omega

/-- **Theorem 2.3 (Exact Ljunggren Trinomial Cyclotomic Criterion, All r, s : Nat)**:
    omega^r + omega^s - 1 = 0 in Z[omega] if and only if
    (r % 6 = 1 ∧ s % 6 = 5) ∨ (r % 6 = 5 ∧ s % 6 = 1). -/
theorem ljunggren_trinomial_phi6_iff (r s : Nat) :
    add (add (pow omega r) (pow omega s)) (neg one) = zero ↔
    (r % 6 = 1 ∧ s % 6 = 5) ∨ (r % 6 = 5 ∧ s % 6 = 1) := by
  rw [omega_pow_mod6 r, omega_pow_mod6 s]
  have h1 : r % 6 < 6 := Nat.mod_lt r (by decide)
  have h2 : s % 6 < 6 := Nat.mod_lt s (by decide)
  match hr : r % 6, hs : s % 6 with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
    simp [pow, omega, add, neg, one, zero, mul]
  | _ + 6, _ => omega
  | _, _ + 6 => omega

/-- **Corollary 2.4**: The s = 2 family x^{2k+1} + x^2 - 1 NEVER vanishes at Phi_6 roots. -/
theorem s2_trinomial_never_phi6 (k : Nat) :
    add (add (pow omega (2 * k + 1)) (pow omega 2)) (neg one) ≠ zero := by
  intro h
  rw [ljunggren_trinomial_phi6_iff] at h
  omega

end ZOmega

-- ============================================================================
-- Section 3: Uniqueness of Rational Resonance 1 - q = q^{r/s} in (0, 1) cap Q
-- ============================================================================

private theorem nat_mul_eq_one {u v : Nat} (h : u * v = 1) : u = 1 ∧ v = 1 := by
  match u, v, h with
  | 1, 1, _ => exact ⟨rfl, rfl⟩
  | 0, _, h => rw [Nat.zero_mul] at h; exact absurd h (by decide)
  | _, 0, h => rw [Nat.mul_zero] at h; exact absurd h (by decide)
  | u'' + 2, v' + 1, h =>
    have hge : 2 ≤ (u'' + 2) * (v' + 1) := by
      rw [Nat.mul_succ]
      exact Nat.le_trans (Nat.le_add_left 2 u'') (Nat.le_add_left (u'' + 2) ((u'' + 2) * v'))
    rw [h] at hge
    exact absurd hge (by decide)
  | 1, v'' + 2, h =>
    rw [Nat.one_mul] at h
    exact Nat.noConfusion h (fun h' => Nat.noConfusion h')

private theorem gcd_add_self_right_pure (a b : Nat) : Nat.gcd a (b + a) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left a (b + a))
    rcases Nat.gcd_dvd_left a (b + a) with ⟨k1, hk1⟩
    rcases Nat.gcd_dvd_right a (b + a) with ⟨k2, hk2⟩
    refine ⟨k2 - k1, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hk2, ← hk1]
    omega
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left a b)
    exact Nat.dvd_add (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)

private theorem bezout_nat_fuel : ∀ (fuel b a : Nat), b ≤ fuel →
    ∃ u v : Int, (Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v
  | 0, b, a, hle => by
    have hb : b = 0 := by omega
    subst hb
    exact ⟨1, 0, by simp⟩
  | fuel + 1, b, a, hle => by
    match b with
    | 0 => exact ⟨1, 0, by simp⟩
    | b' + 1 =>
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      have hle' : a % (b' + 1) ≤ fuel := by omega
      rcases bezout_nat_fuel fuel (a % (b' + 1)) (b' + 1) hle' with ⟨u, v, huv⟩
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hmod : ((a % (b' + 1) : Nat) : Int) =
          (a : Int) - ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) := by
        have hdm : (b' + 1) * (a / (b' + 1)) + a % (b' + 1) = a := Nat.div_add_mod a (b' + 1)
        have hdmI : (((b' + 1) * (a / (b' + 1)) + a % (b' + 1) : Nat) : Int) = (a : Int) :=
          congrArg Int.ofNat hdm
        simp only [Int.ofNat_add, Int.ofNat_mul] at hdmI
        omega
      refine ⟨v, u - v * ((a / (b' + 1) : Nat) : Int), ?_⟩
      rw [hgcd, huv, hmod, Int.sub_mul, Int.mul_sub]
      have hre : ((b' + 1 : Nat) : Int) * (v * ((a / (b' + 1) : Nat) : Int)) =
          ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) * v := by
        calc ((b' + 1 : Nat) : Int) * (v * ((a / (b' + 1) : Nat) : Int))
            = ((b' + 1 : Nat) : Int) * (((a / (b' + 1) : Nat) : Int) * v) := by rw [Int.mul_comm v]
          _ = ((b' + 1 : Nat) : Int) * ((a / (b' + 1) : Nat) : Int) * v := (Int.mul_assoc _ _ _).symm
      rw [hre]
      omega

private theorem bezout_nat (b a : Nat) :
    ∃ u v : Int, (Nat.gcd a b : Int) = (a : Int) * u + (b : Int) * v :=
  bezout_nat_fuel b b a (Nat.le_refl b)

private theorem ofNat_dvd_one_imp (d : Nat) (h : (d : Int) ∣ (1 : Int)) : d = 1 := by
  rcases h with ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => rfl
  | d'' + 2 =>
    match k with
    | Int.ofNat 0 => simp at hk
    | Int.ofNat (n' + 1) =>
      have hge : ((d'' + 2 : Nat) : Int) * Int.ofNat (n' + 1) ≥ 2 := by
        have hnat : (d'' + 2) * (n' + 1) ≥ 2 := by
          have : (d'' + 2) * (n' + 1) = (d'' + 2) * n' + (d'' + 2) := Nat.mul_succ _ _
          omega
        have hi : (((d'' + 2) * (n' + 1) : Nat) : Int) ≥ (2 : Int) := Int.ofNat_le.mpr hnat
        simpa [Int.ofNat_mul] using hi
      rw [← hk] at hge
      omega
    | Int.negSucc n =>
      have hle : ((d'' + 2 : Nat) : Int) * Int.negSucc n ≤ 0 := by
        have hmul : ((d'' + 2 : Nat) : Int) * (-(n + 1 : Int)) = -(((d'' + 2 : Nat) : Int) * (n + 1 : Int)) :=
          Int.mul_neg _ _
        have hnonneg : (0 : Int) ≤ ((d'' + 2 : Nat) : Int) * (n + 1 : Int) := by
          have hn : 0 ≤ (d'' + 2) * (n + 1) := Nat.zero_le _
          have hi : (0 : Int) ≤ (((d'' + 2) * (n + 1) : Nat) : Int) := Int.ofNat_le.mpr hn
          simpa [Int.ofNat_mul, Int.ofNat_add] using hi
        have hns : Int.negSucc n = -(n + 1 : Int) := rfl
        rw [hns, hmul]
        omega
      rw [← hk] at hle
      omega

private theorem coprime_mul_left_pure {x y z : Nat} (hx : Nat.gcd x z = 1) (hy : Nat.gcd y z = 1) :
    Nat.gcd (x * y) z = 1 := by
  rcases bezout_nat z x with ⟨ux, vx, hbx⟩
  rcases bezout_nat z y with ⟨uy, vy, hby⟩
  rw [hx] at hbx
  rw [hy] at hby
  let d := Nat.gcd (x * y) z
  have hd1 : (d : Int) ∣ ((x * y : Nat) : Int) := by
    rcases Nat.gcd_dvd_left (x * y) z with ⟨k, hk⟩
    exact ⟨(k : Int), by simpa [Int.ofNat_mul] using congrArg Int.ofNat hk⟩
  have hd2 : (d : Int) ∣ (z : Int) := by
    rcases Nat.gcd_dvd_right (x * y) z with ⟨k, hk⟩
    exact ⟨(k : Int), by simpa [Int.ofNat_mul] using congrArg Int.ofNat hk⟩
  have hprod : (1 : Int) =
      ((x * y : Nat) : Int) * (ux * uy) +
      (z : Int) * ((x : Int) * ux * vy + vx * ((y : Int) * uy + (z : Int) * vy)) := by
    have h11 : (1 : Int) =
        ((x : Int) * ux + (z : Int) * vx) * ((y : Int) * uy + (z : Int) * vy) := by
      have hmul1 : ((1 : Nat) : Int) * ((1 : Nat) : Int) =
          ((x : Int) * ux + (z : Int) * vx) * ((y : Int) * uy + (z : Int) * vy) := by
        rw [← hbx, ← hby]
      exact hmul1
    rw [h11, Int.ofNat_mul]
    simp only [Int.add_mul, Int.mul_add]
    have hxy : (x : Int) * ux * ((y : Int) * uy) = (x : Int) * (y : Int) * (ux * uy) := by
      calc (x : Int) * ux * ((y : Int) * uy)
          = (x : Int) * (ux * (y : Int)) * uy := by simp [Int.mul_assoc]
        _ = (x : Int) * ((y : Int) * ux) * uy := by rw [Int.mul_comm ux]
        _ = (x : Int) * (y : Int) * (ux * uy) := by simp [Int.mul_assoc]
    have hz1 : (x : Int) * ux * ((z : Int) * vy) = (z : Int) * ((x : Int) * ux * vy) := by
      calc (x : Int) * ux * ((z : Int) * vy)
          = ((x : Int) * ux * (z : Int)) * vy := by simp [Int.mul_assoc]
        _ = ((z : Int) * ((x : Int) * ux)) * vy := by rw [Int.mul_comm _ (z : Int)]
        _ = (z : Int) * ((x : Int) * ux * vy) := by simp [Int.mul_assoc]
    have hz2 : (z : Int) * vx * ((y : Int) * uy) = (z : Int) * (vx * ((y : Int) * uy)) :=
      Int.mul_assoc _ _ _
    have hz3 : (z : Int) * vx * ((z : Int) * vy) = (z : Int) * (vx * ((z : Int) * vy)) :=
      Int.mul_assoc _ _ _
    rw [hxy, hz1, hz2, hz3]
    omega
  have hd_one_int : (d : Int) ∣ 1 := by
    rcases hd1 with ⟨k1, hk1⟩
    rcases hd2 with ⟨k2, hk2⟩
    refine ⟨k1 * (ux * uy) + k2 * ((x : Int) * ux * vy + vx * ((y : Int) * uy + (z : Int) * vy)), ?_⟩
    rw [hprod, hk1, hk2]
    simp only [Int.mul_add, Int.mul_assoc]
  exact ofNat_dvd_one_imp d hd_one_int

private theorem coprime_mul_right_pure {x y z : Nat} (hy : Nat.gcd x y = 1) (hz : Nat.gcd x z = 1) :
    Nat.gcd x (y * z) = 1 := by
  rw [Nat.gcd_comm] at hy hz ⊢
  exact coprime_mul_left_pure hy hz

private theorem coprime_pow_left {x y : Nat} (h : Nat.gcd x y = 1) (n : Nat) :
    Nat.gcd (x ^ n) y = 1 := by
  induction n with
  | zero => exact Nat.gcd_one_left y
  | succ n ih =>
    rw [Nat.pow_succ]
    exact coprime_mul_left_pure ih h

private theorem coprime_pow_both {x y : Nat} (h : Nat.gcd x y = 1) (m n : Nat) :
    Nat.gcd (x ^ m) (y ^ n) = 1 := by
  have h1 : Nat.gcd (x ^ m) y = 1 := coprime_pow_left h m
  rw [Nat.gcd_comm] at h1 ⊢
  exact coprime_pow_left h1 n

private theorem coprime_sub_left {a b : Nat} (hab : a < b) (h : Nat.gcd a b = 1) :
    Nat.gcd (b - a) a = 1 := by
  have h1 : Nat.gcd a (b - a) = 1 := by
    have heq : b = (b - a) + a := (Nat.sub_add_cancel (Nat.le_of_lt hab)).symm
    have h2 : Nat.gcd a ((b - a) + a) = Nat.gcd a (b - a) := gcd_add_self_right_pure a (b - a)
    rw [← heq] at h2
    rw [← h2, h]
  rw [Nat.gcd_comm]
  exact h1

private theorem coprime_sub_right {a b : Nat} (hab : a < b) (h : Nat.gcd a b = 1) :
    Nat.gcd (b - a) b = 1 := by
  have h1 : Nat.gcd (b - a) a = 1 := coprime_sub_left hab h
  have heq : b = a + (b - a) := (Nat.add_sub_of_le (Nat.le_of_lt hab)).symm
  have h2 : Nat.gcd (b - a) (a + (b - a)) = Nat.gcd (b - a) a := gcd_add_self_right_pure (b - a) a
  rw [← heq] at h2
  rw [h2]
  exact h1

private theorem eq_one_of_eq_coprime {u v : Nat} (heq : u = v) (hcop : Nat.gcd u v = 1) :
    u = 1 := by
  rw [heq, Nat.gcd_self] at hcop
  rw [heq]
  exact hcop

/-- **Theorem 3.1 (Uniqueness of Rational Resonance, Case r >= s)**:
    If q = a/b in (0, 1) with gcd(a, b) = 1 satisfies (1 - q)^s = q^r with r >= s >= 1,
    i.e. (b - a)^s * b^{r - s} = a^r, then a = 1, b = 2, and r = s (so q = 1/2, r/s = 1). -/
theorem unique_rational_resonance_r_ge_s
    (a b r s : Nat) (ha : 1 ≤ a) (hab : a < b) (hcop : Nat.gcd a b = 1)
    (hs : 1 ≤ s) (hrs : s ≤ r)
    (heq : (b - a) ^ s * b ^ (r - s) = a ^ r) :
    a = 1 ∧ b = 2 ∧ r = s := by
  have hca : Nat.gcd (b - a) a = 1 := coprime_sub_left hab hcop
  have hba : Nat.gcd b a = 1 := by rw [Nat.gcd_comm]; exact hcop
  have hc1 : Nat.gcd ((b - a) ^ s) (a ^ r) = 1 := coprime_pow_both hca s r
  have hc2 : Nat.gcd (b ^ (r - s)) (a ^ r) = 1 := coprime_pow_both hba (r - s) r
  have hcprod : Nat.gcd ((b - a) ^ s * b ^ (r - s)) (a ^ r) = 1 :=
    coprime_mul_left_pure hc1 hc2
  have hprod_one : (b - a) ^ s * b ^ (r - s) = 1 := eq_one_of_eq_coprime heq hcprod
  have ha_pow_one : a ^ r = 1 := by rw [← heq, hprod_one]
  have h1 : (b - a) ^ s = 1 := (nat_mul_eq_one hprod_one).1
  have h2 : b ^ (r - s) = 1 := (nat_mul_eq_one hprod_one).2
  have ha1 : a = 1 := by
    rcases Nat.eq_or_lt_of_le ha with rfl | hgt
    · rfl
    · have hrpos : 1 ≤ r := Nat.le_trans hs hrs
      have hpow : 1 < a ^ r := by
        have hstep : a ^ 1 ≤ a ^ r := Nat.pow_le_pow_right (Nat.le_of_lt hgt) hrpos
        rw [Nat.pow_one] at hstep
        exact Nat.lt_of_lt_of_le hgt hstep
      rw [ha_pow_one] at hpow
      exact absurd hpow (by decide)
  have hba1 : b - a = 1 := by
    have hpos : 1 ≤ b - a := Nat.sub_pos_of_lt hab
    rcases Nat.eq_or_lt_of_le hpos with heq1 | hgt
    · exact heq1.symm
    · have hpow : 1 < (b - a) ^ s := by
        have hstep : (b - a) ^ 1 ≤ (b - a) ^ s := Nat.pow_le_pow_right (Nat.le_of_lt hgt) hs
        rw [Nat.pow_one] at hstep
        exact Nat.lt_of_lt_of_le hgt hstep
      rw [h1] at hpow
      exact absurd hpow (by decide)
  have hb2 : b = 2 := by
    have hsum : (b - a) + a = b := Nat.sub_add_cancel (Nat.le_of_lt hab)
    rw [hba1, ha1] at hsum
    exact hsum.symm
  have hrs_eq : r = s := by
    match hzero : r - s with
    | 0 =>
      have hsum : (r - s) + s = r := Nat.sub_add_cancel hrs
      rw [hzero, Nat.zero_add] at hsum
      exact hsum.symm
    | d' + 1 =>
      have hpos : 1 ≤ r - s := by rw [hzero]; exact Nat.succ_le_succ (Nat.zero_le d')
      have hpow : 2 ≤ 2 ^ (r - s) := by
        have hstep : 2 ^ 1 ≤ 2 ^ (r - s) := Nat.pow_le_pow_right (by decide) hpos
        simpa using hstep
      rw [hb2] at h2
      rw [h2] at hpow
      exact absurd hpow (by decide)
  exact ⟨ha1, hb2, hrs_eq⟩

/-- **Theorem 3.2 (No Rational Resonance with r < s)**:
    If 1 <= a < b with gcd(a, b) = 1 and r < s, then (b - a)^s != a^r * b^{s - r}. -/
theorem no_rational_resonance_r_lt_s
    (a b r s : Nat) (ha : 1 ≤ a) (hab : a < b) (hcop : Nat.gcd a b = 1)
    (hrs : r < s) :
    (b - a) ^ s ≠ a ^ r * b ^ (s - r) := by
  intro heq
  have hca : Nat.gcd (b - a) a = 1 := coprime_sub_left hab hcop
  have hcb : Nat.gcd (b - a) b = 1 := coprime_sub_right hab hcop
  have hc1 : Nat.gcd ((b - a) ^ s) (a ^ r) = 1 := coprime_pow_both hca s r
  have hc2 : Nat.gcd ((b - a) ^ s) (b ^ (s - r)) = 1 := coprime_pow_both hcb s (s - r)
  have hcprod : Nat.gcd ((b - a) ^ s) (a ^ r * b ^ (s - r)) = 1 :=
    coprime_mul_right_pure hc1 hc2
  have hba_one : (b - a) ^ s = 1 := eq_one_of_eq_coprime heq hcprod
  have hrhs_one : a ^ r * b ^ (s - r) = 1 := by rw [← heq, hba_one]
  have hb_pow_one : b ^ (s - r) = 1 := (nat_mul_eq_one hrhs_one).2
  have hb2 : 2 ≤ b := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ha hab)
  have hpos : 1 ≤ s - r := Nat.sub_pos_of_lt hrs
  have hpow : 2 ≤ b ^ (s - r) := by
    have hstep : b ^ 1 ≤ b ^ (s - r) := Nat.pow_le_pow_right (Nat.le_trans (by decide) hb2) hpos
    rw [Nat.pow_one] at hstep
    exact Nat.le_trans hb2 hstep
  rw [hb_pow_one] at hpow
  exact absurd hpow (by decide)

-- ============================================================================
-- Section 5: Modular, Jacobi Quintic, and s = 2 Weight-0 Dependence Identities
-- ============================================================================

private theorem ipow_zero (x : Int) : x ^ (0 : Nat) = 1 := rfl
private theorem ipow_succ (x : Int) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

private theorem ipow_add (x : Int) (a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => simp [ipow_zero]
  | succ b ih =>
    rw [Nat.add_succ, ipow_succ, ih, ipow_succ, Int.mul_assoc]

private theorem ipow_mul (x : Int) (a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => simp [ipow_zero]
  | succ b ih =>
    rw [Nat.mul_succ, ipow_add, ih, ipow_succ]

private theorem imul_pow (x y : Int) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp [ipow_zero]
  | succ n ih =>
    rw [ipow_succ, ih, ipow_succ, ipow_succ]
    calc x ^ n * y ^ n * (x * y)
        = x ^ n * (y ^ n * x) * y := by simp [Int.mul_assoc]
      _ = x ^ n * (x * y ^ n) * y := by rw [Int.mul_comm (y ^ n) x]
      _ = x ^ n * x * (y ^ n * y) := by simp [Int.mul_assoc]

/-- **Theorem 5.1 (Exact Level-2 Fricke/Weber Cubic Factorization)**:
    (1 + 256 h)^3 - 1728 h = (1 - 512 h)^2 * (1 + 64 h) identically. -/
theorem fricke_level2_cubic_factorization (h : Int) :
    (1 + 256 * h) ^ 3 - 1728 * h = (1 - 512 * h) ^ 2 * (1 + 64 * h) := by
  have h1 : (1 + 256 * h) ^ 3 = (1 + 256 * h) * (1 + 256 * h) * (1 + 256 * h) := by
    simp [ipow_succ, ipow_zero]
  have h2 : (1 - 512 * h) ^ 2 = (1 - 512 * h) * (1 - 512 * h) := by
    simp [ipow_succ, ipow_zero]
  rw [h1, h2]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have hm1 : 256 * h * (256 * h) = 65536 * (h * h) := by
    calc 256 * h * (256 * h) = 256 * (h * 256) * h := by simp [Int.mul_assoc]
      _ = 256 * (256 * h) * h := by rw [Int.mul_comm h 256]
      _ = (256 * 256) * (h * h) := by rw [← Int.mul_assoc 256 256 h, Int.mul_assoc (256 * 256) h h]
      _ = 65536 * (h * h) := rfl
  have hm2 : 256 * h * (256 * h) * (256 * h) = 16777216 * (h * h * h) := by
    rw [hm1]
    calc 65536 * (h * h) * (256 * h) = 65536 * ((h * h) * 256) * h := by simp [Int.mul_assoc]
      _ = 65536 * (256 * (h * h)) * h := by rw [Int.mul_comm (h * h) 256]
      _ = (65536 * 256) * (h * h * h) := by
          rw [← Int.mul_assoc 65536 256 (h * h), Int.mul_assoc (65536 * 256) (h * h) h]
      _ = 16777216 * (h * h * h) := rfl
  have hm3 : 512 * h * (512 * h) = 262144 * (h * h) := by
    calc 512 * h * (512 * h) = 512 * (h * 512) * h := by simp [Int.mul_assoc]
      _ = 512 * (512 * h) * h := by rw [Int.mul_comm h 512]
      _ = (512 * 512) * (h * h) := by rw [← Int.mul_assoc 512 512 h, Int.mul_assoc (512 * 512) h h]
      _ = 262144 * (h * h) := rfl
  have hm4 : 512 * h * (64 * h) = 32768 * (h * h) := by
    calc 512 * h * (64 * h) = 512 * (h * 64) * h := by simp [Int.mul_assoc]
      _ = 512 * (64 * h) * h := by rw [Int.mul_comm h 64]
      _ = (512 * 64) * (h * h) := by rw [← Int.mul_assoc 512 64 h, Int.mul_assoc (512 * 64) h h]
      _ = 32768 * (h * h) := rfl
  have hm5 : 512 * h * (512 * h) * (64 * h) = 16777216 * (h * h * h) := by
    rw [hm3]
    calc 262144 * (h * h) * (64 * h) = 262144 * ((h * h) * 64) * h := by simp [Int.mul_assoc]
      _ = 262144 * (64 * (h * h)) * h := by rw [Int.mul_comm (h * h) 64]
      _ = (262144 * 64) * (h * h * h) := by
          rw [← Int.mul_assoc 262144 64 (h * h), Int.mul_assoc (262144 * 64) (h * h) h]
      _ = 16777216 * (h * h * h) := rfl
  rw [hm2, hm1, hm5, hm3, hm4]
  omega

/-- **Theorem 5.2 (Cleared-Denominator Discriminant Identity E_4^3 - E_6^2 = 1728 q eta_0^24)**:
    From h = q * xi^24, E_4 * xi^8 = eta_0^8 * (1 + 256 h), and
    E_6^2 * xi^24 = eta_0^24 * (1 - 512 h)^2 * (1 + 64 h),
    deduce (E_4^3 - E_6^2) * xi^24 = 1728 * q * eta_0^24 * xi^24. -/
theorem modular_eta_xi_discriminant_identity
    (q eta0 xi E4 E6 h : Int)
    (hh : h = q * xi ^ 24)
    (hE4 : E4 * xi ^ 8 = eta0 ^ 8 * (1 + 256 * h))
    (hE6 : E6 ^ 2 * xi ^ 24 = eta0 ^ 24 * ((1 - 512 * h) ^ 2 * (1 + 64 * h))) :
    (E4 ^ 3 - E6 ^ 2) * xi ^ 24 = 1728 * q * eta0 ^ 24 * xi ^ 24 := by
  have hE4_3 : E4 ^ 3 * xi ^ 24 = eta0 ^ 24 * (1 + 256 * h) ^ 3 := by
    have hpow : (E4 * xi ^ 8) ^ 3 = (eta0 ^ 8 * (1 + 256 * h)) ^ 3 := congrArg (· ^ 3) hE4
    have hl : (E4 * xi ^ 8) ^ 3 = E4 ^ 3 * xi ^ 24 := by
      rw [imul_pow, ← ipow_mul]
    have hr : (eta0 ^ 8 * (1 + 256 * h)) ^ 3 = eta0 ^ 24 * (1 + 256 * h) ^ 3 := by
      rw [imul_pow, ← ipow_mul]
    rw [hl, hr] at hpow
    exact hpow
  rw [Int.sub_mul, hE4_3, hE6, ← Int.mul_sub, ← fricke_level2_cubic_factorization h]
  have hsimp : (1 + 256 * h) ^ 3 - ((1 + 256 * h) ^ 3 - 1728 * h) = 1728 * h := by omega
  rw [hsimp, hh]
  calc eta0 ^ 24 * (1728 * (q * xi ^ 24))
      = (1728 * q) * (eta0 ^ 24 * xi ^ 24) := by
          rw [← Int.mul_assoc 1728 q, Int.mul_comm (eta0 ^ 24), Int.mul_assoc (1728 * q),
              Int.mul_comm (xi ^ 24) (eta0 ^ 24)]
    _ = 1728 * q * eta0 ^ 24 * xi ^ 24 := by simp [Int.mul_assoc]

/-- **Theorem 5.3 (Cleared-Denominator j-Invariant Identity j(q) = (1 + 256 h)^3 / h)**:
    From the same hypotheses, deduce 1728 * E_4^3 * h * xi^24 = (E_4^3 - E_6^2) * (1 + 256 h)^3 * xi^24. -/
theorem modular_eta_xi_j_invariant_identity
    (q eta0 xi E4 E6 h : Int)
    (hh : h = q * xi ^ 24)
    (hE4 : E4 * xi ^ 8 = eta0 ^ 8 * (1 + 256 * h))
    (hE6 : E6 ^ 2 * xi ^ 24 = eta0 ^ 24 * ((1 - 512 * h) ^ 2 * (1 + 64 * h))) :
    1728 * E4 ^ 3 * h * xi ^ 24 = (E4 ^ 3 - E6 ^ 2) * (1 + 256 * h) ^ 3 * xi ^ 24 := by
  have hdisc := modular_eta_xi_discriminant_identity q eta0 xi E4 E6 h hh hE4 hE6
  have hE4_3 : E4 ^ 3 * xi ^ 24 = eta0 ^ 24 * (1 + 256 * h) ^ 3 := by
    have hpow : (E4 * xi ^ 8) ^ 3 = (eta0 ^ 8 * (1 + 256 * h)) ^ 3 := congrArg (· ^ 3) hE4
    have hl : (E4 * xi ^ 8) ^ 3 = E4 ^ 3 * xi ^ 24 := by rw [imul_pow, ← ipow_mul]
    have hr : (eta0 ^ 8 * (1 + 256 * h)) ^ 3 = eta0 ^ 24 * (1 + 256 * h) ^ 3 := by
      rw [imul_pow, ← ipow_mul]
    rw [hl, hr] at hpow
    exact hpow
  calc 1728 * E4 ^ 3 * h * xi ^ 24
      = 1728 * h * (E4 ^ 3 * xi ^ 24) := by
          rw [Int.mul_assoc 1728 (E4 ^ 3) h, Int.mul_comm (E4 ^ 3) h,
              ← Int.mul_assoc 1728 h (E4 ^ 3), Int.mul_assoc (1728 * h)]
    _ = 1728 * h * (eta0 ^ 24 * (1 + 256 * h) ^ 3) := by rw [hE4_3]
    _ = (1728 * q * eta0 ^ 24 * xi ^ 24) * (1 + 256 * h) ^ 3 := by
          have hh1 : 1728 * h = 1728 * (q * xi ^ 24) := congrArg (1728 * ·) hh
          rw [hh1]
          calc 1728 * (q * xi ^ 24) * (eta0 ^ 24 * (1 + 256 * h) ^ 3)
              = (1728 * q) * (xi ^ 24 * eta0 ^ 24) * (1 + 256 * h) ^ 3 := by
                  simp [Int.mul_assoc]
            _ = (1728 * q) * (eta0 ^ 24 * xi ^ 24) * (1 + 256 * h) ^ 3 := by
                  rw [Int.mul_comm (xi ^ 24) (eta0 ^ 24)]
            _ = 1728 * q * eta0 ^ 24 * xi ^ 24 * (1 + 256 * h) ^ 3 := by
                  simp [Int.mul_assoc]
    _ = ((E4 ^ 3 - E6 ^ 2) * xi ^ 24) * (1 + 256 * h) ^ 3 := by rw [← hdisc]
    _ = (E4 ^ 3 - E6 ^ 2) * (1 + 256 * h) ^ 3 * xi ^ 24 := by
          rw [Int.mul_assoc (E4 ^ 3 - E6 ^ 2), Int.mul_comm (xi ^ 24),
              ← Int.mul_assoc (E4 ^ 3 - E6 ^ 2)]

/-- **Theorem 5.4 (Jacobi Quintic Coupling Identity)**:
    From Jacobi's quartic identity `t2^4 + t4^4 = t3^4`, `t4 * xi = eta0`, and
    the triple-product identity `t2^4 * t3^4 * t4^4 = 16 * q * eta0^12 * xi^12`,
    deduce the exact quintic algebraic relation linking `(eta0, xi, theta_3)`:
        (16 * q * eta0^8 * xi^20 - t3^8 * xi^4 + t3^4 * eta0^4) * eta0^4 = 0. -/
theorem jacobi_quintic_coupling_identity
    (q eta0 xi t2 t3 t4 : Int)
    (hjac : t2 ^ 4 + t4 ^ 4 = t3 ^ 4)
    (ht4 : t4 * xi = eta0)
    (htrip : t2 ^ 4 * t3 ^ 4 * t4 ^ 4 = 16 * q * eta0 ^ 12 * xi ^ 12) :
    (16 * q * eta0 ^ 8 * xi ^ 20 - t3 ^ 8 * xi ^ 4 + t3 ^ 4 * eta0 ^ 4) * eta0 ^ 4 = 0 := by
  have ht4_4 : t4 ^ 4 * xi ^ 4 = eta0 ^ 4 := by
    have h : (t4 * xi) ^ 4 = eta0 ^ 4 := congrArg (· ^ 4) ht4
    rw [imul_pow] at h
    exact h
  have ht2_4 : t2 ^ 4 = t3 ^ 4 - t4 ^ 4 := by omega
  have hlhs : t2 ^ 4 * t3 ^ 4 * t4 ^ 4 * xi ^ 8 = (t3 ^ 8 * xi ^ 4 - t3 ^ 4 * eta0 ^ 4) * eta0 ^ 4 := by
    have hxi8 : xi ^ 8 = xi ^ 4 * xi ^ 4 := ipow_add xi 4 4
    have ht3_8 : t3 ^ 4 * t3 ^ 4 = t3 ^ 8 := (ipow_add t3 4 4).symm
    rw [ht2_4, hxi8]
    calc (t3 ^ 4 - t4 ^ 4) * t3 ^ 4 * t4 ^ 4 * (xi ^ 4 * xi ^ 4)
        = (t3 ^ 4 - t4 ^ 4) * t3 ^ 4 * xi ^ 4 * (t4 ^ 4 * xi ^ 4) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm (t4 ^ 4) (xi ^ 4 * xi ^ 4), Int.mul_assoc (xi ^ 4) (xi ^ 4) (t4 ^ 4),
                Int.mul_comm (xi ^ 4) (t4 ^ 4)]
      _ = (t3 ^ 4 - t4 ^ 4) * t3 ^ 4 * xi ^ 4 * eta0 ^ 4 := by rw [ht4_4]
      _ = (t3 ^ 8 * xi ^ 4 - t3 ^ 4 * eta0 ^ 4) * eta0 ^ 4 := by
            congr 1
            rw [Int.sub_mul, Int.sub_mul, ht3_8]
            congr 1
            calc t4 ^ 4 * t3 ^ 4 * xi ^ 4
                = t3 ^ 4 * (t4 ^ 4 * xi ^ 4) := by
                    rw [Int.mul_comm (t4 ^ 4) (t3 ^ 4), Int.mul_assoc]
              _ = t3 ^ 4 * eta0 ^ 4 := by rw [ht4_4]
  have hrhs : 16 * q * eta0 ^ 12 * xi ^ 12 * xi ^ 8 = 16 * q * eta0 ^ 8 * xi ^ 20 * eta0 ^ 4 := by
    have hxi20 : xi ^ 12 * xi ^ 8 = xi ^ 20 := (ipow_add xi 12 8).symm
    have he12 : eta0 ^ 12 = eta0 ^ 8 * eta0 ^ 4 := ipow_add eta0 8 4
    rw [Int.mul_assoc (16 * q * eta0 ^ 12) (xi ^ 12) (xi ^ 8), hxi20, he12]
    calc 16 * q * (eta0 ^ 8 * eta0 ^ 4) * xi ^ 20
        = 16 * q * eta0 ^ 8 * (eta0 ^ 4 * xi ^ 20) := by simp [Int.mul_assoc]
      _ = 16 * q * eta0 ^ 8 * (xi ^ 20 * eta0 ^ 4) := by rw [Int.mul_comm (eta0 ^ 4) (xi ^ 20)]
      _ = 16 * q * eta0 ^ 8 * xi ^ 20 * eta0 ^ 4 := by simp [Int.mul_assoc]
  have hmul : t2 ^ 4 * t3 ^ 4 * t4 ^ 4 * xi ^ 8 = 16 * q * eta0 ^ 12 * xi ^ 12 * xi ^ 8 :=
    congrArg (· * xi ^ 8) htrip
  rw [hlhs, hrhs] at hmul
  rw [Int.add_mul, Int.sub_mul]
  rw [Int.sub_mul] at hmul
  omega

/-- **Theorem 5.5 (Exact s = 2 Weight-0 Algebraic Dependence Between e_q(1) and E_q(1))**:
    Given the quintic relation `16 * u * eta0^8 * xi^20 - t3^8 * xi^4 + t3^4 * eta0^4 = 0`
    and Jacobi's product `p^2 * eta0 * xi = t3` (where `p = (-u; u^2)_inf`),
    deduce `(xi^8 * p^16 - p^8 - 16 * u * xi^16) * (eta0^8 * xi^4) = 0`. -/
theorem s2_weight0_algebraic_dependence
    (u eta0 xi t3 p : Int)
    (hquint : 16 * u * eta0 ^ 8 * xi ^ 20 - t3 ^ 8 * xi ^ 4 + t3 ^ 4 * eta0 ^ 4 = 0)
    (hp : p ^ 2 * eta0 * xi = t3) :
    (xi ^ 8 * p ^ 16 - p ^ 8 - 16 * u * xi ^ 16) * (eta0 ^ 8 * xi ^ 4) = 0 := by
  have ht3_4 : t3 ^ 4 = p ^ 8 * eta0 ^ 4 * xi ^ 4 := by
    have h : (p ^ 2 * eta0 * xi) ^ 4 = t3 ^ 4 := congrArg (· ^ 4) hp
    rw [imul_pow, imul_pow, ← ipow_mul] at h
    exact h.symm
  have ht3_8 : t3 ^ 8 = p ^ 16 * eta0 ^ 8 * xi ^ 8 := by
    have h : (t3 ^ 4) ^ 2 = (p ^ 8 * eta0 ^ 4 * xi ^ 4) ^ 2 := congrArg (· ^ 2) ht3_4
    have h8 : (t3 ^ 4) ^ 2 = t3 ^ 8 := (ipow_mul t3 4 2).symm
    rw [h8, imul_pow, imul_pow, ← ipow_mul, ← ipow_mul, ← ipow_mul] at h
    exact h
  have h1 : t3 ^ 8 * xi ^ 4 = xi ^ 8 * p ^ 16 * (eta0 ^ 8 * xi ^ 4) := by
    rw [ht3_8]
    calc p ^ 16 * eta0 ^ 8 * xi ^ 8 * xi ^ 4
        = p ^ 16 * (eta0 ^ 8 * xi ^ 8) * xi ^ 4 := by simp [Int.mul_assoc]
      _ = p ^ 16 * (xi ^ 8 * eta0 ^ 8) * xi ^ 4 := by rw [Int.mul_comm (eta0 ^ 8) (xi ^ 8)]
      _ = (p ^ 16 * xi ^ 8) * (eta0 ^ 8 * xi ^ 4) := by simp [Int.mul_assoc]
      _ = xi ^ 8 * p ^ 16 * (eta0 ^ 8 * xi ^ 4) := by rw [Int.mul_comm (p ^ 16) (xi ^ 8)]
  have h2 : t3 ^ 4 * eta0 ^ 4 = p ^ 8 * (eta0 ^ 8 * xi ^ 4) := by
    rw [ht3_4]
    have he8 : eta0 ^ 4 * eta0 ^ 4 = eta0 ^ 8 := (ipow_add eta0 4 4).symm
    calc p ^ 8 * eta0 ^ 4 * xi ^ 4 * eta0 ^ 4
        = p ^ 8 * (eta0 ^ 4 * (xi ^ 4 * eta0 ^ 4)) := by simp [Int.mul_assoc]
      _ = p ^ 8 * (eta0 ^ 4 * (eta0 ^ 4 * xi ^ 4)) := by rw [Int.mul_comm (xi ^ 4) (eta0 ^ 4)]
      _ = p ^ 8 * ((eta0 ^ 4 * eta0 ^ 4) * xi ^ 4) := by rw [← Int.mul_assoc (eta0 ^ 4)]
      _ = p ^ 8 * (eta0 ^ 8 * xi ^ 4) := by rw [he8]
  have h3 : 16 * u * eta0 ^ 8 * xi ^ 20 = 16 * u * xi ^ 16 * (eta0 ^ 8 * xi ^ 4) := by
    have hxi20 : xi ^ 20 = xi ^ 16 * xi ^ 4 := ipow_add xi 16 4
    rw [hxi20]
    calc 16 * u * eta0 ^ 8 * (xi ^ 16 * xi ^ 4)
        = 16 * u * (eta0 ^ 8 * xi ^ 16) * xi ^ 4 := by simp [Int.mul_assoc]
      _ = 16 * u * (xi ^ 16 * eta0 ^ 8) * xi ^ 4 := by rw [Int.mul_comm (eta0 ^ 8) (xi ^ 16)]
      _ = 16 * u * xi ^ 16 * (eta0 ^ 8 * xi ^ 4) := by simp [Int.mul_assoc]
  rw [Int.sub_mul, Int.sub_mul, ← h1, ← h2, ← h3]
  omega

end B1ResonanceQmCert
