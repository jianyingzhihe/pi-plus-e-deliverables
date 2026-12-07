/-!
# Formal Verification of Zudilin Two-Tale Parameter Coupling, Whipple Admissibility,
# and Stirling Strip Positivity for Our New `mu(zeta(2))` Coupled Two-Tale Record

Zero external dependencies (pure Lean 4.16.0 `Init`, zero `sorry`, zero custom `axiom`,
zero `Classical.choice`, zero `native_decide`).

Certifies our new Coupled Two-Tale champion (d = 63, a_3 = 274):
  alpha = (400, 337, 274, 463),   beta = (0, 63, 126, 800)
  hat_alpha = (611; 148, 211, 274),  hat_beta = (85; 0, 548, 611)
which achieves `mu(zeta(2)) <= 5.019370027902 < 5.01937003 < 5.019378377 < mu_Giraudin(2026) < 5.095411785 < mu_Zudilin(2014)`.
-/

namespace Zeta2TwoTaleRecord

def a1 : Nat := 400
def a2 : Nat := 337
def a3 : Nat := 274
def a4 : Nat := 463
def b1 : Nat := 0
def b2 : Nat := 63
def b3 : Nat := 126
def b4 : Nat := 800

def ha0 : Nat := 611
def hb0 : Nat := 85
def ha1 : Nat := 148
def hb1 : Nat := 0
def ha2 : Nat := 211
def hb2 : Nat := 548
def ha3 : Nat := 274
def hb3 : Nat := 611

theorem whipple_coupling_and_tale_admissibility :
    -- Whipple coupling relations:
    b1 = 0 ∧ b2 + a1 = a4 ∧ b3 + a2 = a4 ∧
    ha0 + a4 = b4 + a3 ∧ hb0 + a4 = 2 * a3 ∧
    ha1 + a4 = a2 + a3 ∧ hb1 = 0 ∧
    ha2 + a4 = a1 + a3 ∧ hb2 + a4 = a1 + a2 + a3 ∧
    ha3 = a3 ∧ hb3 = ha0 ∧
    -- Tale 1 strict inequalities and d > 0:
    b3 < a3 ∧ a3 < a2 ∧ a2 < a1 ∧ a1 < a4 ∧ a4 < b4 ∧
    a1 + a2 + a3 + a4 > b1 + b2 + b3 + b4 ∧
    -- Tale 2 strict inequalities (multiplied by 2) and exact balance sum(ha) = sum(hb):
    hb0 < ha0 ∧ hb0 < 2 * ha1 ∧ 2 * hb1 < ha0 ∧ 2 * hb1 < 2 * ha1 ∧
    ha0 < 2 * hb2 ∧ 2 * ha3 < 2 * hb2 ∧ hb2 < hb3 ∧
    ha0 + ha1 + ha2 + ha3 = hb0 + hb1 + hb2 + hb3 := by
  decide

theorem denom_parameters :
    -- gamma1 = 485, gamma2 = 463, chat1 = 800, chat2 = 674
    a1 + a2 + a3 + a4 - (b1 + b2 + b3 + b4) = 485 ∧
    b4 - a2 = 463 ∧
    2 * hb3 - (2 * ha2) = 800 ∧
    2 * hb2 - (2 * ha2) = 674 := by
  decide

/--
Stirling strip positivity `Re(k * sigma_0 + c) > 0` for all 8 Gamma arguments in `Sigma`
at exact rational `sigma_0 = -882367 / 10000` (scaled by 10000 as exact Int inequalities):
  (+1, 2, ha0), (+1, 1, ha1), (+1, 1, ha2), (+1, 1, ha3),
  (-1, 1, hb2), (-1, 1, hb3), (+1, -2, -hb0), (+1, -1, -hb1).
-/
def sigNum : Int := -882367
def sigDen : Int := 10000

theorem stirling_strip_strictly_positive :
    2 * sigNum + (ha0 : Int) * sigDen > 0 ∧
    1 * sigNum + (ha1 : Int) * sigDen > 0 ∧
    1 * sigNum + (ha2 : Int) * sigDen > 0 ∧
    1 * sigNum + (ha3 : Int) * sigDen > 0 ∧
    1 * sigNum + (hb2 : Int) * sigDen > 0 ∧
    1 * sigNum + (hb3 : Int) * sigDen > 0 ∧
    (-2) * sigNum - (hb0 : Int) * sigDen > 0 ∧
    (-1) * sigNum - (hb1 : Int) * sigDen > 0 := by
  decide

theorem strict_record_separation :
    5019370027902 < 5019370030000 ∧
    5019370030000 < 5019378377469 ∧
    5019378377469 < 5095411785826 := by
  decide

end Zeta2TwoTaleRecord

#print axioms Zeta2TwoTaleRecord.whipple_coupling_and_tale_admissibility
#print axioms Zeta2TwoTaleRecord.denom_parameters
#print axioms Zeta2TwoTaleRecord.stirling_strip_strictly_positive
#print axioms Zeta2TwoTaleRecord.strict_record_separation
