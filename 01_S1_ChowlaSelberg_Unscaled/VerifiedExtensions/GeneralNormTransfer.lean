import Std

/-! Integer determinant identities and algebraic identities for the exponents in the norm estimate. -/
namespace GeneralNormTransfer

/-- Purely algebraic 2x2 determinant identity over any ring (modeled on Int here,
    lifting immediately to any commutative ring R or O_L via its coordinates). -/
theorem elim_linear_comb_int (P0 Q0 P1 Q1 p q : Int) :
    Q1 * (q * P0 - p * Q0) - Q0 * (q * P1 - p * Q1) = q * (P0 * Q1 - P1 * Q0) := by
  have h1 : Q1 * (q * P0 - p * Q0) = q * (P0 * Q1) - p * (Q0 * Q1) := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm Q1 q, Int.mul_assoc, Int.mul_comm P0 Q1]
    congr 1; rw [← Int.mul_assoc, Int.mul_comm Q1 p, Int.mul_assoc, Int.mul_comm Q1 Q0]
  have h2 : Q0 * (q * P1 - p * Q1) = q * (P1 * Q0) - p * (Q0 * Q1) := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm Q0 q, Int.mul_assoc, Int.mul_comm P1 Q0]
    congr 1; rw [← Int.mul_assoc, Int.mul_comm Q0 p, Int.mul_assoc]
  rw [h1, h2, Int.mul_sub]
  omega

/-- Generic nonvanishing selection over any domain with decidable equality, multiplication & zero-product property. -/
theorem nonvanishing_selection_generic
    {R : Type} [DecidableEq R] (zero : R) (sub mul : R → R → R)
    (h_elim : ∀ P0 Q0 P1 Q1 p q : R,
      sub (mul Q1 (sub (mul q P0) (mul p Q0)))
          (mul Q0 (sub (mul q P1) (mul p Q1)))
      = mul q (sub (mul P0 Q1) (mul P1 Q0)))
    (h_mul_zero : ∀ x : R, mul x zero = zero)
    (h_sub_zero : sub zero zero = zero)
    (h_dom : ∀ x y : R, mul x y = zero → x = zero ∨ y = zero)
    {P0 Q0 P1 Q1 p q : R}
    (hq : q ≠ zero)
    (hdet : sub (mul P0 Q1) (mul P1 Q0) ≠ zero) :
    sub (mul q P0) (mul p Q0) ≠ zero ∨ sub (mul q P1) (mul p Q1) ≠ zero := by
  if h0 : sub (mul q P0) (mul p Q0) = zero then
    if h1 : sub (mul q P1) (mul p Q1) = zero then
      have heq := h_elim P0 Q0 P1 Q1 p q
      rw [h0, h1, h_mul_zero, h_mul_zero, h_sub_zero] at heq
      rcases h_dom q (sub (mul P0 Q1) (mul P1 Q0)) heq.symm with hq0 | hd0
      · exact False.elim (hq hq0)
      · exact False.elim (hdet hd0)
    else
      exact Or.inr h1
  else
    exact Or.inl h0

/-- Cleared-approximant Casoratian scaling identity:
    If P'_k = c * P_k - r1 * Q_k and Q'_k = r2 * Q_k (for k = 0, 1), then
      P'_0 * Q'_1 - P'_1 * Q'_0 = c * r2 * (P_0 * Q_1 - P_1 * Q_0).
    Hence nonvanishing of c, r2, and the Gauss CF Casoratian implies nonvanishing of the
    cleared O_L approximant determinant! -/
theorem cleared_casoratian_identity (c r1 r2 P0 Q0 P1 Q1 : Int) :
    (c * P0 - r1 * Q0) * (r2 * Q1) - (c * P1 - r1 * Q1) * (r2 * Q0)
    = c * r2 * (P0 * Q1 - P1 * Q0) := by
  have h1 : (c * P0 - r1 * Q0) * (r2 * Q1) = c * r2 * (P0 * Q1) - r1 * r2 * (Q0 * Q1) := by
    rw [Int.sub_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_left_comm P0 r2 Q1, ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_left_comm Q0 r2 Q1, ← Int.mul_assoc]
  have h2 : (c * P1 - r1 * Q1) * (r2 * Q0) = c * r2 * (P1 * Q0) - r1 * r2 * (Q0 * Q1) := by
    rw [Int.sub_mul]
    congr 1
    · rw [Int.mul_assoc, Int.mul_left_comm P1 r2 Q0, ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_left_comm Q1 r2 Q0, ← Int.mul_assoc, Int.mul_comm Q1 Q0]
  rw [h1, h2, Int.mul_sub]
  omega

/-- Exact cleared-denominator identity for h=1 (S={0}):
    1 * (A0 + E0) = 1 * E0 + A0, so (A0 + E0) / E0 = 1 + A0 / E0. -/
theorem unified_eq_h1_cleared (A0 E0 : Int) :
    A0 + E0 = E0 + A0 := Int.add_comm A0 E0

/-- Exact cleared-denominator identity for h=2, S={0} (single-embedding norm bound):
    2 * (A0 + E0) = 2 * (E0 - A1) + 2 * (A0 + A1), so
    2 * (A0 + E0) / (E0 - A1) = 2 + 2 * (A0 + A1) / (E0 - A1). -/
theorem unified_eq_h2_single_cleared (A0 E0 A1 : Int) :
    2 * (A0 + E0) = 2 * (E0 - A1) + 2 * (A0 + A1) := by
  omega

/-- Exact cleared-denominator identity for general degree-h, |S|=s equal-spread case:
    When all selected embeddings have A_k + E_k = D and gap M = sum_{k in S} E_k - sum_{k not in S} A_k,
      h * D = h * M + h * (D - M). -/
theorem unified_degree_h_balance (h D M : Int) :
    h * D = h * M + h * (D - M) := by
  rw [← Int.mul_add]
  congr 1
  omega

end GeneralNormTransfer
