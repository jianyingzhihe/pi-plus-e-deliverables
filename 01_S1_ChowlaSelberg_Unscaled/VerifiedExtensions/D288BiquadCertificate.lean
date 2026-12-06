import Std

/-! Explicit biquadratic norm arithmetic and modular identities for the two selected order -288 embeddings. -/
namespace D288BiquadCertificate

structure ZBq where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace ZBq

def zero : ZBq := ⟨0, 0, 0, 0⟩
def one : ZBq := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : ZBq := ⟨n, 0, 0, 0⟩

def add (x y : ZBq) : ZBq := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def neg (x : ZBq) : ZBq := ⟨-x.a, -x.b, -x.c, -x.d⟩
def sub (x y : ZBq) : ZBq := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def scale (k : Int) (x : ZBq) : ZBq := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩

def mul (x y : ZBq) : ZBq :=
  ⟨x.a * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d,
   x.a * y.b + x.b * y.a + 3 * x.c * y.d + 3 * x.d * y.c,
   x.a * y.c + x.c * y.a + 2 * x.b * y.d + 2 * x.d * y.b,
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

def pow (x : ZBq) : Nat → ZBq
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Galois automorphism sending sqrt(2) ↦ s2*sqrt(2), sqrt(3) ↦ s3*sqrt(3). -/
def emb (s2 s3 : Int) (x : ZBq) : ZBq := ⟨x.a, s2 * x.b, s3 * x.c, (s2 * s3) * x.d⟩

/-- Conjugate over Q(sqrt(2)): flips sqrt(3) and sqrt(6). -/
def conj3 (x : ZBq) : ZBq := ⟨x.a, x.b, -x.c, -x.d⟩

/-- Norm from Z[sqrt(2), sqrt(3)] down to Z[sqrt(2)]: (u, v) representing u + v*sqrt(2). -/
def normToSq2 (x : ZBq) : Int × Int :=
  (x.a * x.a + 2 * x.b * x.b - 3 * x.c * x.c - 6 * x.d * x.d,
   2 * x.a * x.b - 6 * x.c * x.d)

/-- Full field norm N_{Q(sqrt(2), sqrt(3))/Q}(x) in Z. -/
def normZ (x : ZBq) : Int :=
  let uv := normToSq2 x
  uv.1 * uv.1 - 2 * uv.2 * uv.2

/-- Helper: multiplying x by its sqrt(3)-conjugate lands in Z[sqrt(2)]. -/
private theorem mul_conj3 (x : ZBq) :
    mul x (emb 1 (-1) x) = ⟨(normToSq2 x).1, (normToSq2 x).2, 0, 0⟩ := by
  simp only [mul, emb, normToSq2]
  have h1 : (1 : Int) * x.b = x.b := Int.one_mul _
  have h2 : (-1 : Int) * x.c = -x.c := by omega
  have h3 : (1 * -1 : Int) * x.d = -x.d := by omega
  rw [h1, h2, h3]
  congr 1
  · simp only [Int.mul_neg]; omega
  · simp only [Int.mul_neg, Int.mul_assoc, Int.mul_comm x.b x.a, Int.mul_comm x.d x.c]; omega
  · simp only [Int.mul_neg, Int.mul_assoc, Int.mul_comm x.c x.a, Int.mul_comm x.d x.b]; omega
  · simp only [Int.mul_neg, Int.mul_assoc, Int.mul_comm x.d x.a, Int.mul_comm x.c x.b]; omega

/-- Helper: multiplying the remaining two conjugates lands in the Z[sqrt(2)]-conjugate. -/
private theorem mul_other_two (x : ZBq) :
    mul (emb (-1) 1 x) (emb (-1) (-1) x) = ⟨(normToSq2 x).1, -(normToSq2 x).2, 0, 0⟩ := by
  simp only [mul, emb, normToSq2]
  have h1 : (-1 : Int) * x.b = -x.b := by omega
  have h2 : (1 : Int) * x.c = x.c := Int.one_mul _
  have h3 : (-1 : Int) * x.c = -x.c := by omega
  have h4 : ((-1 : Int) * 1) * x.d = -x.d := by omega
  have h5 : ((-1 : Int) * -1) * x.d = x.d := by omega
  rw [h1, h2, h3, h4, h5]
  congr 1
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc, Int.mul_comm x.b x.a, Int.mul_comm x.d x.c]; omega
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc, Int.mul_comm x.c x.a, Int.mul_comm x.d x.b]; omega
  · simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc, Int.mul_comm x.d x.a, Int.mul_comm x.c x.b]; omega

/-- Full product of all 4 Galois conjugates equals ofInt (normZ x). -/
theorem mul_four_conjugates (x : ZBq) :
    mul (mul x (emb 1 (-1) x)) (mul (emb (-1) 1 x) (emb (-1) (-1) x)) = ofInt (normZ x) := by
  rw [mul_conj3, mul_other_two]
  simp only [mul, ofInt, normZ]
  congr 1
  · simp only [Int.mul_zero, Int.zero_mul, Int.mul_neg]; omega
  · simp only [Int.mul_zero, Int.zero_mul, Int.mul_neg, Int.mul_comm (normToSq2 x).2 (normToSq2 x).1]; omega
  · simp
  · simp

/-- Helper: u^2 = 2*v^2 has no nonzero Nat solutions (infinite descent). -/
private theorem nat_sq_eq_two_mul_sq : ∀ n m : Nat, n * n = 2 * (m * m) → n = 0 ∧ m = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    if hn : n = 0 then
      subst hn
      have hm0 : m * m = 0 := by omega
      rcases Nat.mul_eq_zero.mp hm0 with rfl | rfl <;> exact ⟨rfl, rfl⟩
    else
      have h2 : n % 2 = 0 := by
        have hmod : (n * n) % 2 = 0 := by rw [h]; omega
        have hsq : ∀ r : Nat, r < 2 → (r * r) % 2 = 0 → r = 0 := by decide
        have hm' : ((n % 2) * (n % 2)) % 2 = 0 := by rw [← Nat.mul_mod]; exact hmod
        exact hsq (n % 2) (Nat.mod_lt n (by decide)) hm'
      have hdiv : n = 2 * (n / 2) := by omega
      have hm2 : m * m = 2 * ((n / 2) * (n / 2)) := by
        have hsq : (2 * (n / 2)) * (2 * (n / 2)) = 2 * (m * m) := by rw [← hdiv]; exact h
        have hl : (2 * (n / 2)) * (2 * (n / 2)) = 2 * (2 * ((n / 2) * (n / 2))) := by
          rw [Nat.mul_assoc 2 (n / 2) (2 * (n / 2)), Nat.mul_left_comm (n / 2) 2 (n / 2)]
        rw [hl] at hsq
        exact (Nat.mul_left_cancel (by decide : 0 < 2) hsq).symm
      have hlt : m < n := by
        if hlt' : m < n then
          exact hlt'
        else
          have h1 : n ≤ m := Nat.le_of_not_lt hlt'
          have h2' : n * n ≤ m * m := Nat.mul_le_mul h1 h1
          have hpos : 0 < n * n := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn)
          omega
      have ⟨hm0, hn20⟩ := ih m hlt (n / 2) hm2
      omega

private theorem int_sq_eq_two_mul_sq (u v : Int) (h : u * u = 2 * (v * v)) : u = 0 ∧ v = 0 := by
  have hnat : u.natAbs * u.natAbs = 2 * (v.natAbs * v.natAbs) := by
    have hu : (u * u).natAbs = u.natAbs * u.natAbs := Int.natAbs_mul u u
    have hv : (v * v).natAbs = v.natAbs * v.natAbs := Int.natAbs_mul v v
    have h2 : (2 * (v * v)).natAbs = 2 * (v * v).natAbs := Int.natAbs_mul 2 (v * v)
    rw [← hu, h, h2, hv]
  have ⟨hu0, hv0⟩ := nat_sq_eq_two_mul_sq u.natAbs v.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp hu0, Int.natAbs_eq_zero.mp hv0⟩

/-- Helper: u^2 + 2*v^2 = 3*(w^2 + 2*t^2) with u*v = 3*w*t has only the zero solution in Z
    (proved cleanly via mod 3 descent!). -/
private theorem int_biquad_sq2_norm_zero :
    ∀ k : Nat, ∀ a b c d : Int,
      a.natAbs + b.natAbs + c.natAbs + d.natAbs ≤ k →
      a * a + 2 * (b * b) = 3 * (c * c + 2 * (d * d)) →
      a * b = 3 * (c * d) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a b c d hle h1 h2
    have h3a : a % 3 = 0 := by
      have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      have h1m : (a * a + 2 * (b * b)) % 3 = 0 := by rw [h1]; omega
      have h2m : (a * b) % 3 = 0 := by rw [h2]; omega
      rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb
      all_goals
        try exact ha
        try (rw [Int.add_emod, Int.mul_emod a a, Int.mul_emod 2 (b * b), Int.mul_emod b b, ha, hb] at h1m; omega)
        try (rw [Int.mul_emod, ha, hb] at h2m; omega)
    have h3b : b % 3 = 0 := by
      have hb3 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      have h1m : (a * a + 2 * (b * b)) % 3 = 0 := by rw [h1]; omega
      rcases hb3 with hb | hb | hb
      · exact hb
      · rw [Int.add_emod, Int.mul_emod a a, Int.mul_emod 2 (b * b), Int.mul_emod b b, h3a, hb] at h1m; omega
      · rw [Int.add_emod, Int.mul_emod a a, Int.mul_emod 2 (b * b), Int.mul_emod b b, h3a, hb] at h1m; omega
    if hab0 : a = 0 ∧ b = 0 then
      have hcd0 : c * c + 2 * (d * d) = 0 := by
        rw [hab0.1, hab0.2] at h1
        have : 3 * (c * c + 2 * (d * d)) = 0 := by omega
        omega
      have hc_nn : 0 ≤ c * c := by
        if h : 0 ≤ c then exact Int.mul_nonneg h h
        else
          have h' : 0 ≤ -c := by omega
          have : 0 ≤ (-c) * (-c) := Int.mul_nonneg h' h'
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
          exact this
      have hd_nn : 0 ≤ d * d := by
        if h : 0 ≤ d then exact Int.mul_nonneg h h
        else
          have h' : 0 ≤ -d := by omega
          have : 0 ≤ (-d) * (-d) := Int.mul_nonneg h' h'
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
          exact this
      have hcc0 : c * c = 0 := by omega
      have hdd0 : d * d = 0 := by omega
      have hc0 : c = 0 := by rcases Int.mul_eq_zero.mp hcc0 with h | h <;> exact h
      have hd0 : d = 0 := by rcases Int.mul_eq_zero.mp hdd0 with h | h <;> exact h
      exact ⟨hab0.1, hab0.2, hc0, hd0⟩
    else
      let a' := a / 3
      let b' := b / 3
      have ha_eq : a = 3 * a' := by omega
      have hb_eq : b = 3 * b' := by omega
      have hc1 : c * c + 2 * (d * d) = 3 * (a' * a' + 2 * (b' * b')) := by
        have h1' : (3 * a') * (3 * a') + 2 * ((3 * b') * (3 * b')) = 3 * (c * c + 2 * (d * d)) := by
          rw [← ha_eq, ← hb_eq]; exact h1
        have hl : (3 * a') * (3 * a') = 3 * (3 * (a' * a')) := by
          rw [Int.mul_assoc 3 a' (3 * a'), Int.mul_left_comm a' 3 a']
        have hr : 2 * ((3 * b') * (3 * b')) = 3 * (3 * (2 * (b' * b'))) := by
          have hb3 : (3 * b') * (3 * b') = 3 * (3 * (b' * b')) := by
            rw [Int.mul_assoc 3 b' (3 * b'), Int.mul_left_comm b' 3 b']
          rw [hb3, Int.mul_left_comm 2 3, Int.mul_left_comm 2 3]
        rw [hl, hr, ← Int.mul_add, ← Int.mul_add] at h1'
        omega
      have hc2 : c * d = 3 * (a' * b') := by
        have h2' : (3 * a') * (3 * b') = 3 * (c * d) := by rw [← ha_eq, ← hb_eq]; exact h2
        have hl : (3 * a') * (3 * b') = 3 * (3 * (a' * b')) := by
          rw [Int.mul_assoc 3 a' (3 * b'), Int.mul_left_comm a' 3 b']
        rw [hl] at h2'
        omega
      have hlt : c.natAbs + d.natAbs + a'.natAbs + b'.natAbs < k := by
        have ha_le : a'.natAbs ≤ a.natAbs := by omega
        have hb_le : b'.natAbs ≤ b.natAbs := by omega
        have hstr : a'.natAbs + b'.natAbs < a.natAbs + b.natAbs := by omega
        omega
      have ⟨hc0, hd0, ha'0, hb'0⟩ :=
        ih (c.natAbs + d.natAbs + a'.natAbs + b'.natAbs) hlt c d a' b' (Nat.le_refl _) hc1 hc2
      exact ⟨by omega, by omega, hc0, hd0⟩

/-- Every nonzero element of Z[sqrt(2), sqrt(3)] has nonzero integer norm, hence |N(x)| >= 1. -/
theorem normZ_eq_zero_iff (x : ZBq) : normZ x = 0 ↔ x = zero := by
  constructor
  · intro h
    simp only [normZ, normToSq2] at h
    have huv : x.a * x.a + 2 * x.b * x.b - 3 * x.c * x.c - 6 * x.d * x.d = 0 ∧
               2 * x.a * x.b - 6 * x.c * x.d = 0 := by
      have heq : (x.a * x.a + 2 * x.b * x.b - 3 * x.c * x.c - 6 * x.d * x.d) *
                 (x.a * x.a + 2 * x.b * x.b - 3 * x.c * x.c - 6 * x.d * x.d)
               = 2 * ((2 * x.a * x.b - 6 * x.c * x.d) * (2 * x.a * x.b - 6 * x.c * x.d)) := by
        rw [← Int.mul_assoc 2]
        omega
      exact int_sq_eq_two_mul_sq _ _ heq
    have h1 : x.a * x.a + 2 * (x.b * x.b) = 3 * (x.c * x.c + 2 * (x.d * x.d)) := by
      have hb : 2 * x.b * x.b = 2 * (x.b * x.b) := Int.mul_assoc 2 x.b x.b
      have hc : 3 * x.c * x.c = 3 * (x.c * x.c) := Int.mul_assoc 3 x.c x.c
      have hd : 6 * x.d * x.d = 6 * (x.d * x.d) := Int.mul_assoc 6 x.d x.d
      have h1raw := huv.1
      rw [hb, hc, hd] at h1raw
      omega
    have h2 : x.a * x.b = 3 * (x.c * x.d) := by
      have hab : 2 * x.a * x.b = 2 * (x.a * x.b) := Int.mul_assoc 2 x.a x.b
      have hcd : 6 * x.c * x.d = 6 * (x.c * x.d) := Int.mul_assoc 6 x.c x.d
      have h2raw := huv.2
      rw [hab, hcd] at h2raw
      omega
    have ⟨ha, hb, hc, hd⟩ :=
      int_biquad_sq2_norm_zero (x.a.natAbs + x.b.natAbs + x.c.natAbs + x.d.natAbs)
        x.a x.b x.c x.d (Nat.le_refl _) h1 h2
    cases x; simp only [zero]; congr
  · intro h; subst h; rfl

theorem zBq_norm_ge_one (x : ZBq) (hx : x ≠ zero) : 1 ≤ Int.natAbs (normZ x) := by
  have hne : normZ x ≠ 0 := fun h => hx ((normZ_eq_zero_iff x).mp h)
  omega

end ZBq

-- ==============================================================================
-- PART 2: EXACT RATIONAL BIQUADRATIC REPRESENTATION QBq = ZBq / den (den > 0)
-- ==============================================================================
structure QBq where
  num : ZBq
  den : Int
  deriving DecidableEq, Repr

namespace QBq

def ofInt (n : Int) : QBq := ⟨ZBq.ofInt n, 1⟩
def ofFrac (n d : Int) : QBq := ⟨ZBq.ofInt n, d⟩
def ofZBq (z : ZBq) : QBq := ⟨z, 1⟩

/-- Equivalence in Q(sqrt(2), sqrt(3)) (for positive denominators). -/
def eqv (x y : QBq) : Prop := ZBq.scale y.den x.num = ZBq.scale x.den y.num

instance : DecidableRel eqv := fun x y => inferInstanceAs (Decidable (ZBq.scale y.den x.num = ZBq.scale x.den y.num))

def add (x y : QBq) : QBq := ⟨ZBq.add (ZBq.scale y.den x.num) (ZBq.scale x.den y.num), x.den * y.den⟩
def sub (x y : QBq) : QBq := ⟨ZBq.sub (ZBq.scale y.den x.num) (ZBq.scale x.den y.num), x.den * y.den⟩
def neg (x : QBq) : QBq := ⟨ZBq.neg x.num, x.den⟩
def mul (x y : QBq) : QBq := ⟨ZBq.mul x.num y.num, x.den * y.den⟩
def scale (p q : Int) (x : QBq) : QBq := ⟨ZBq.scale p x.num, q * x.den⟩
def emb (s2 s3 : Int) (x : QBq) : QBq := ⟨ZBq.emb s2 s3 x.num, x.den⟩

/-- Exact inverse in Q(sqrt(2), sqrt(3)) via three conjugates and integer norm! -/
def inv (x : QBq) : QBq :=
  let c1 := ZBq.emb 1 (-1) x.num
  let c2 := ZBq.emb (-1) 1 x.num
  let c3 := ZBq.emb (-1) (-1) x.num
  let adj := ZBq.mul c1 (ZBq.mul c2 c3)
  ⟨ZBq.scale x.den adj, ZBq.normZ x.num⟩

def div (x y : QBq) : QBq := mul x (inv y)

end QBq

-- ==============================================================================
-- PART 3: EXACT STEP-BY-STEP ALGEBRAIC CERTIFICATES FOR D = -72 AND D = -288
-- ==============================================================================

-- Step 0: Base CM point D_0 = -8 (tau_fund = sqrt(-2)):
--   j = 8000, s_2 = 5/14, R_8 = E_4^3/E_6^2 = 125/98, T(sqrt(-2)) = 20/7.
theorem D8_base_period_norm :
    (20 : Int)^6 * (8000 - 1728)^3 = (16 * 8 : Int)^3 * 8000^2 * 7^6 := by decide

-- Step 1: Gamma_0(3) quartic factorization for D = -72 (tau'_0 = 3*sqrt(-2)):
--   27*98^2*w^4 - 18*125*98*w^2 - 8*125*98*w - 125^2 = (882*w^2 - 420*w - 625)*(294*w^2 + 140*w + 25)
theorem D72_quartic_factor (w : Int) :
    27 * 98^2 * w^4 - 18 * 125 * 98 * w^2 - 8 * 125 * 98 * w - 125^2
    = (882 * w^2 - 420 * w - 625) * (294 * w^2 + 140 * w + 25) := by
  have hsq : w * w = w ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hw4 : w ^ 4 = w ^ 2 * w ^ 2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
  have hw3 : w ^ 2 * w = w * w ^ 2 := Int.mul_comm (w ^ 2) w
  have hexp :
      (882 * w ^ 2 - 420 * w - 625) * (294 * w ^ 2 + 140 * w + 25)
      = 882 * 294 * (w ^ 2 * w ^ 2)
        + (882 * 140 - 420 * 294) * (w ^ 2 * w)
        + (882 * 25 - 420 * 140 - 625 * 294) * w ^ 2
        + (-420 * 25 - 625 * 140) * w
        - 625 * 25 := by
    have t1 : (882 * w ^ 2) * (294 * w ^ 2) = 882 * 294 * (w ^ 2 * w ^ 2) := by
      rw [Int.mul_assoc, Int.mul_left_comm (w ^ 2) 294 (w ^ 2), ← Int.mul_assoc]
    have t2 : (882 * w ^ 2) * (140 * w) = 882 * 140 * (w ^ 2 * w) := by
      rw [Int.mul_assoc, Int.mul_left_comm (w ^ 2) 140 w, ← Int.mul_assoc]
    have t3 : (882 * w ^ 2) * 25 = 882 * 25 * w ^ 2 := by
      rw [Int.mul_right_comm]
    have t4 : (420 * w) * (294 * w ^ 2) = 420 * 294 * (w ^ 2 * w) := by
      rw [Int.mul_assoc, Int.mul_left_comm w 294 (w ^ 2), ← Int.mul_assoc, Int.mul_comm w (w ^ 2)]
    have t5 : (420 * w) * (140 * w) = 420 * 140 * w ^ 2 := by
      rw [Int.mul_assoc, Int.mul_left_comm w 140 w, ← Int.mul_assoc, hsq]
    have t6 : (420 * w) * 25 = 420 * 25 * w := by rw [Int.mul_right_comm]
    have t7 : 625 * (294 * w ^ 2) = 625 * 294 * w ^ 2 := by rw [← Int.mul_assoc]
    have t8 : 625 * (140 * w) = 625 * 140 * w := by rw [← Int.mul_assoc]
    rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [t1, t2, t3, t4, t5, t6, t7, t8]
    omega
  rw [hexp, hw4]
  omega

def w72 : QBq := ⟨⟨10, 0, 0, 15⟩, 42⟩  -- 5/21 + (5/14)*sqrt(6)
def R8  : QBq := QBq.ofFrac 125 98

theorem D72_w72_is_root :
    QBq.eqv (QBq.sub (QBq.sub (QBq.scale 882 1 (QBq.mul w72 w72)) (QBq.scale 420 1 w72)) (QBq.ofInt 625))
            (QBq.ofInt 0) := by decide

-- Cleared exact D = -72 quantities in Q(sqrt(6)) <= Q(sqrt(2), sqrt(3)):
def j72    : ZBq := ⟨188837384000, 0, 0, 77092288000⟩
def R72    : QBq := ⟨⟨578103084125, 0, 0, -331870500⟩, 577290168098⟩
def alg72  : QBq := ⟨⟨712075, 0, 0, 49230⟩, 1074514⟩
def T72    : QBq := ⟨⟨-230820, 0, 0, 282240⟩, 537257⟩

-- Verify D = -72 formulas from w72 via Gamma_0(3) (all cleared exact checks):
def u2_72  : QBq := QBq.div (QBq.mul w72 w72) R8
def e4_72  : QBq := QBq.scale 1 9 (QBq.sub (QBq.scale 10 1 u2_72) (QBq.ofInt 1))
def e6_72  : QBq := QBq.sub (QBq.scale 1 27 (QBq.mul w72 (QBq.sub (QBq.scale 35 1 u2_72) (QBq.ofInt 7))))
                            (QBq.ofFrac 1 27)

set_option maxHeartbeats 8000000

theorem D72_R72_exact :
    QBq.eqv (QBq.div (QBq.mul (QBq.mul e4_72 e4_72) e4_72)
                     (QBq.div (QBq.mul e6_72 e6_72) R8)) R72 := by decide

theorem D72_j72_exact :
    QBq.eqv (QBq.div (QBq.scale 1728 1 (QBq.mul (QBq.mul e4_72 e4_72) e4_72))
                     (QBq.sub (QBq.mul (QBq.mul e4_72 e4_72) e4_72)
                              (QBq.div (QBq.mul e6_72 e6_72) R8)))
            (QBq.ofZBq j72) := by decide

theorem D72_alg72_exact :
    QBq.eqv (QBq.mul (QBq.scale 1 3 (QBq.add (QBq.scale 2 1 w72) (QBq.ofFrac 5 14)))
                     (QBq.div e4_72 e6_72)) alg72 := by decide

theorem D72_T72_exact :
    QBq.eqv (QBq.mul (QBq.ofFrac 20 21) (QBq.div e4_72 e6_72)) T72 := by decide

-- Step 2a: Forward Gamma_0(2) cubic for tau_0 = 6*sqrt(-2) = 2*tau'_0 (embedding (+,+)):
--   4 * y_0^3 - 3 * R_72 * y_0 - R_72 = 0
def y0 : QBq := ⟨⟨-269290, 558195, 474780, 329280⟩, 2149028⟩

theorem D288_y0_forward_cubic :
    QBq.eqv (QBq.sub (QBq.sub (QBq.scale 4 1 (QBq.mul (QBq.mul y0 y0) y0))
                              (QBq.scale 3 1 (QBq.mul R72 y0))) R72)
            (QBq.ofInt 0) := by decide

-- Step 2b: Dual Gamma_0(2) cubic for tau_1 = -1/2 + (3/2)*sqrt(-2) = (tau'_0 - 1)/2 (embedding (-,-)):
--   y_1 = -2 * sigma_{--}(y_0), satisfying y_1^3 - 3 * R_72 * y_1 + 2 * R_72 = 0!
def y1 : QBq := QBq.scale (-2) 1 (QBq.emb (-1) (-1) y0)

theorem D288_y1_dual_cubic :
    QBq.eqv (QBq.add (QBq.sub (QBq.mul (QBq.mul y1 y1) y1)
                              (QBq.scale 3 1 (QBq.mul R72 y1)))
                     (QBq.scale 2 1 R72))
            (QBq.ofInt 0) := by decide

-- Exact D = -288 values at (+,+) (tau_0 = 6*sqrt(-2)):
def j0_288   : ZBq := ⟨35659441264617127693000, 25215032731534167067000,
                       20587988013278347844000, 14557905935176475872000⟩
def alg0_288 : QBq := ⟨⟨2490880536235, 554221785375, 98151282000, 636987956220⟩, 5639650662583⟩
def T0_288   : QBq := ⟨⟨-18266492214960, -13380510465000, 8835257838240, 9921806660160⟩, 5639650662583⟩
def r1_288   : QBq := ⟨⟨5067041792231816266, 3582939611842754625,
                        2925457942740123000, 2068611149387587560⟩, 10⟩
def r2_288   : QBq := ⟨⟨-63680060480892278864, -45028602592408410500,
                        -36765700060654807984, -25997275827959675456⟩, 11⟩

-- Forward Gamma_0(2) evaluation at tau_0 (using cleared intermediates for speed!):
-- Note u2_0 = y0^2 / R72 => e4_0 = (5*y0^2 - R72)/(4*R72), e6_0 = y0*(11*y0^2 - 3*R72)/(8*R72),
-- so e4_0 / e6_0 = 2*(5*y0^2 - R72) / (y0*(11*y0^2 - 3*R72))!
-- Verify exact cleared identities without blowing up denominators:
private def num_e4_0 : QBq := QBq.sub (QBq.scale 5 1 (QBq.mul y0 y0)) R72
private def num_e6_0 : QBq := QBq.mul y0 (QBq.sub (QBq.scale 11 1 (QBq.mul y0 y0)) (QBq.scale 3 1 R72))
-- e4_0^3 / (e6_0^2 / R72) = (num_e4_0^3 / (64 R72^3)) / (num_e6_0^2 / (64 R72^3)) = num_e4_0^3 / num_e6_0^2!!
theorem D288_tau0_j_exact :
    let e4c := QBq.mul (QBq.mul num_e4_0 num_e4_0) num_e4_0
    let e6s := QBq.mul num_e6_0 num_e6_0
    QBq.eqv (QBq.scale 1728 1 e4c) (QBq.mul (QBq.ofZBq j0_288) (QBq.sub e4c e6s)) := by decide

theorem D288_tau0_alg_exact :
    QBq.eqv (QBq.mul (QBq.add y0 alg72) num_e4_0) (QBq.mul alg0_288 num_e6_0) := by decide

theorem D288_tau0_T_exact :
    QBq.eqv (QBq.mul T72 num_e4_0) (QBq.mul T0_288 num_e6_0) := by decide

-- Dual Gamma_0(2) evaluation at tau_1 = -1/2 + (3/2)*sqrt(-2) (embedding (-,-)):
--   e4_1 = (5*y1^2 - 4*R72)/R72,  e6_1 = y1*(12*R72 - 11*y1^2)/R72
--   e4_1 / e6_1 = (5*y1^2 - 4*R72) / (y1*(12*R72 - 11*y1^2))
--   e4_1^3 / (e6_1^2 / R72) = (num_e4_1^3 / R72^3) / (num_e6_1^2 / R72^3) = num_e4_1^3 / num_e6_1^2!
private def num_e4_1 : QBq := QBq.sub (QBq.scale 5 1 (QBq.mul y1 y1)) (QBq.scale 4 1 R72)
private def num_e6_1 : QBq := QBq.mul y1 (QBq.sub (QBq.scale 12 1 R72) (QBq.scale 11 1 (QBq.mul y1 y1)))

theorem D288_tau1_j_eq_sigma_mm :
    let e4c := QBq.mul (QBq.mul num_e4_1 num_e4_1) num_e4_1
    let e6s := QBq.mul num_e6_1 num_e6_1
    QBq.eqv (QBq.scale 1728 1 e4c)
            (QBq.mul (QBq.ofZBq (ZBq.emb (-1) (-1) j0_288)) (QBq.sub e4c e6s)) := by decide

theorem D288_tau1_alg_eq_sigma_mm :
    QBq.eqv (QBq.mul (QBq.sub (QBq.scale 2 1 alg72) y1) num_e4_1)
            (QBq.mul (QBq.emb (-1) (-1) alg0_288) num_e6_1) := by decide

/-- KEY SAME-SIGN THEOREM FOR D = -288:
    At tau_1 = (tau'_0 - 1)/2, T(tau_1) = 2 * T(tau'_0) * (e4_1 / e6_1) equals +sigma_{--}(T(tau_0))! -/
theorem D288_tau1_T_eq_pos_sigma_mm :
    QBq.eqv (QBq.scale 2 1 (QBq.mul T72 num_e4_1))
            (QBq.mul (QBq.emb (-1) (-1) T0_288) num_e6_1) := by decide

-- Verify Klein-Fricke r1, r2 formulas and 110-cleared Z[sqrt(2), sqrt(3)] membership!
theorem D288_kf_r1_exact :
    let jm := QBq.sub (QBq.ofZBq j0_288) (QBq.ofInt 1728)
    let sm := QBq.sub alg0_288 (QBq.ofInt 1)
    QBq.eqv (QBq.scale 12 11 (QBq.sub (QBq.ofInt 1) (QBq.scale 1 8640 (QBq.mul jm sm)))) r1_288 := by decide

theorem D288_kf_r2_exact :
    let jm := QBq.sub (QBq.ofZBq j0_288) (QBq.ofInt 1728)
    QBq.eqv (QBq.scale (-1) 2640 (QBq.mul jm T0_288)) r2_288 := by decide

def cleared110_r1 : ZBq := ZBq.scale 11 r1_288.num
def cleared110_r2 : ZBq := ZBq.scale 10 r2_288.num

theorem D288_cleared_110_exact :
    QBq.eqv (QBq.scale 110 1 r1_288) (QBq.ofZBq cleared110_r1) ∧
    QBq.eqv (QBq.scale 110 1 r2_288) (QBq.ofZBq cleared110_r2) := by decide

-- Hilbert class polynomial H_{-288}(j0_288) = 0:
theorem D288_hilbert_class_poly_root :
    let j1 := j0_288
    let j2 := ZBq.mul j1 j1
    let j3 := ZBq.mul j2 j1
    let j4 := ZBq.mul j3 j1
    ZBq.add j4
      (ZBq.add (ZBq.scale (-142637765058468510772000) j3)
        (ZBq.add (ZBq.scale (-87330008255955399131086000000) j2)
          (ZBq.add (ZBq.scale 136478143044657426076564000000000 j1)
                   (ZBq.ofInt 40994594700208456153393000000000000)))) = ZBq.zero := by decide

-- Independent Lean verification of Codex's Phi_2 modular equation & differential period ratio at D=-288!
def phi2 : List (Nat × Nat × Int) := [
  (0,0,-157464000000000), (0,1,8748000000), (0,2,-162000), (0,3,1),
  (1,0,8748000000), (1,1,40773375), (1,2,1488),
  (2,0,-162000), (2,1,1488), (2,2,-1), (3,0,1)]

def evalPhi2 (x y : ZBq) (dx dy : Bool) : ZBq :=
  phi2.foldl (fun tot term =>
    let (i, j, c) := term
    if (dx && i == 0) || (dy && j == 0) then tot
    else
      let k : Int := if dx then i else 1
      let l : Int := if dy then j else 1
      let a := if dx then i - 1 else i
      let b := if dy then j - 1 else j
      ZBq.add tot (ZBq.scale (c * k * l) (ZBq.mul (ZBq.pow x a) (ZBq.pow y b)))) ZBq.zero

theorem D288_phi2_codex_tau0 :
    evalPhi2 j0_288 j72 false false = ZBq.zero ∧
    evalPhi2 j0_288 j72 true false ≠ ZBq.zero ∧
    evalPhi2 j0_288 j72 false true ≠ ZBq.zero ∧
    QBq.eqv (QBq.add (QBq.mul T0_288 (QBq.ofZBq (ZBq.mul j72 (evalPhi2 j0_288 j72 false true))))
                     (QBq.mul T72 (QBq.ofZBq (ZBq.mul j0_288 (evalPhi2 j0_288 j72 true false)))))
            (QBq.ofInt 0) := by decide

theorem D288_phi2_codex_tau1 :
    let j1 := ZBq.emb (-1) (-1) j0_288
    let T1 := QBq.emb (-1) (-1) T0_288
    evalPhi2 j1 j72 false false = ZBq.zero ∧
    evalPhi2 j1 j72 true false ≠ ZBq.zero ∧
    evalPhi2 j1 j72 false true ≠ ZBq.zero ∧
    QBq.eqv (QBq.add (QBq.mul T1 (QBq.ofZBq (ZBq.mul j72 (evalPhi2 j1 j72 false true))))
                     (QBq.mul T72 (QBq.ofZBq (ZBq.mul j1 (evalPhi2 j1 j72 true false)))))
            (QBq.ofInt 0) := by decide

end D288BiquadCertificate
