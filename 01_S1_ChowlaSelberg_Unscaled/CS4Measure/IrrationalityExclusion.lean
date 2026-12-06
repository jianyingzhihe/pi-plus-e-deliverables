import CS4Measure.Basic

/-! Conditional rational-approximation exclusion from a quadratic integer sequence and growth bounds. -/

namespace CS4Measure

/-! ## 1. Consecutive Non-Vanishing Selection in `ℤ[√2]` -/

/-- If `P₀ Q₁ - P₁ Q₀ ≠ 0` in `ℤ[√2]` and `v ≠ 0` in `ℤ`, then at least one of
    `β₀ = Q₀ u - P₀ v` or `β₁ = Q₁ u - P₁ v` is nonzero in `ℤ[√2]` and therefore
    has integer norm `|N(β_j)| ≥ 1`. -/
theorem select_nonzero_zsqrt2_form (P0 Q0 P1 Q1 : ZSqrt2)
    (hdet : ZSqrt2.sub (ZSqrt2.mul P0 Q1) (ZSqrt2.mul P1 Q0) ≠ ZSqrt2.zero)
    (u v : Int) (hv : v ≠ 0) :
    let β0 := ZSqrt2.sub (ZSqrt2.scale u Q0) (ZSqrt2.scale v P0)
    let β1 := ZSqrt2.sub (ZSqrt2.scale u Q1) (ZSqrt2.scale v P1)
    (β0 ≠ ZSqrt2.zero ∧ 1 ≤ (ZSqrt2.norm β0).natAbs)
    ∨ (β1 ≠ ZSqrt2.zero ∧ 1 ≤ (ZSqrt2.norm β1).natAbs) := by
  intro β0 β1
  by_cases h0 : β0 = ZSqrt2.zero
  · right
    have h1 : β1 ≠ ZSqrt2.zero := by
      intro h1_eq
      have heq0 : ZSqrt2.scale u Q0 = ZSqrt2.scale v P0 := (ZSqrt2.sub_eq_zero_iff _ _).mp h0
      have heq1 : ZSqrt2.scale u Q1 = ZSqrt2.scale v P1 := (ZSqrt2.sub_eq_zero_iff _ _).mp h1_eq
      -- Compute scale v (P0 Q1 - P1 Q0) = (v P0) Q1 - (v P1) Q0 = (u Q0) Q1 - (u Q1) Q0 = 0
      have hLHS : ZSqrt2.scale v (ZSqrt2.sub (ZSqrt2.mul P0 Q1) (ZSqrt2.mul P1 Q0)) = ZSqrt2.zero := by
        rw [ZSqrt2.scale_eq_mul_ofInt, ZSqrt2.mul_sub,
            ← ZSqrt2.mul_assoc, ← ZSqrt2.scale_eq_mul_ofInt, ← heq0,
            ← ZSqrt2.mul_assoc, ← ZSqrt2.scale_eq_mul_ofInt, ← heq1,
            ZSqrt2.scale_eq_mul_ofInt, ZSqrt2.scale_eq_mul_ofInt,
            ZSqrt2.mul_assoc, ZSqrt2.mul_assoc, ZSqrt2.mul_comm Q1 Q0]
        exact (ZSqrt2.sub_eq_zero_iff _ _).mpr rfl
      rcases (ZSqrt2.scale_eq_zero_iff _ _).mp hLHS with hv0 | hd0
      · exact hv hv0
      · exact hdet hd0
    exact ⟨h1, ZSqrt2.norm_ge_one_of_ne_zero h1⟩
  · exact Or.inl ⟨h0, ZSqrt2.norm_ge_one_of_ne_zero h0⟩

/-! ## 2. Parametric Ordered Field Model (with `√2` Embeddings, Zero Global Axioms) -/

/-- Minimal algebraic & order interface of an Archimedean ordered field `R` containing `√2`
    (instantiated mathematically by `ℝ`). Purely parametric — zero global axioms. -/
structure OrderedFieldModel (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  abs : R → R
  sqrt2 : R
  -- Ring axioms
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_self : ∀ x, add x (neg x) = zero
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_add : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ x, x ≠ zero → mul x (inv x) = one
  -- Order axioms
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  lt_iff_le_not_le : ∀ x y, lt x y ↔ le x y ∧ ¬ le y x
  lt_or_le : ∀ x y, lt x y ∨ le y x
  add_le_add_right : ∀ {x y} z, le x y → le (add x z) (add y z)
  mul_nonneg : ∀ {x y}, le zero x → le zero y → le zero (mul x y)
  zero_lt_one : lt zero one
  -- Absolute value axioms
  abs_nonneg : ∀ x, le zero (abs x)
  abs_neg : ∀ x, abs (neg x) = abs x
  abs_mul : ∀ x y, abs (mul x y) = mul (abs x) (abs y)
  abs_add_le : ∀ x y, le (abs (add x y)) (add (abs x) (abs y))
  abs_of_nonneg : ∀ {x}, le zero x → abs x = x
  -- √2 specification
  sqrt2_sq : mul sqrt2 sqrt2 = add one one
  sqrt2_pos : lt zero sqrt2
  -- Archimedean exponential growth for any base `r > 1`
  archimedean_pow : ∀ (r X : R), lt one r →
    ∃ N : Nat, le X (Nat.rec one (fun _ acc => mul acc r) N)

namespace OrderedFieldModel

variable {R : Type} (F : OrderedFieldModel R)

local instance : Std.Associative F.mul := ⟨F.mul_assoc⟩
local instance : Std.Commutative F.mul := ⟨F.mul_comm⟩
local instance : Std.Associative F.add := ⟨F.add_assoc⟩
local instance : Std.Commutative F.add := ⟨F.add_comm⟩

def sub (x y : R) : R := F.add x (F.neg y)
def div (x y : R) : R := F.mul x (F.inv y)

def ofNat : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

def ofInt : Int → R
  | Int.ofNat n => F.ofNat n
  | Int.negSucc n => F.neg (F.ofNat (n + 1))

def ofQPair (q : QPair) : R :=
  F.div (F.ofInt q.num) (F.ofNat q.den)

def pow (x : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (pow x n) x

/-- First real embedding `σ₁(a + b√2) = a + b√2`. -/
def emb1 (z : ZSqrt2) : R :=
  F.add (F.ofInt z.a) (F.mul (F.ofInt z.b) F.sqrt2)

/-- Second (conjugate) real embedding `σ₂(a + b√2) = a - b√2`. -/
def emb2 (z : ZSqrt2) : R :=
  F.sub (F.ofInt z.a) (F.mul (F.ofInt z.b) F.sqrt2)

/-! ### Basic Ring & Order Helpers inside `OrderedFieldModel` -/

theorem add_zero (x : R) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (x : R) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

theorem add_mul (x y z : R) : F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm z x, F.mul_comm z y]

theorem neg_add_self (x : R) : F.add (F.neg x) x = F.zero := by
  rw [F.add_comm, F.add_neg_self]

theorem add_left_cancel {x y z : R} (h : F.add z x = F.add z y) : x = y := by
  have h1 := congrArg (F.add (F.neg z)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_self, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (x : R) : F.mul x F.zero = F.zero := by
  apply F.add_left_cancel (z := F.mul x F.zero)
  rw [← F.mul_add, F.zero_add, F.add_zero]

theorem zero_mul (x : R) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_eq_of_add_eq_zero {x y : R} (h : F.add x y = F.zero) : y = F.neg x := by
  apply F.add_left_cancel (z := x)
  rw [h, F.add_neg_self]

theorem mul_neg (x y : R) : F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply F.neg_eq_of_add_eq_zero
  rw [← F.mul_add, F.add_neg_self, F.mul_zero]

theorem neg_mul (x y : R) : F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_neg (x : R) : F.neg (F.neg x) = x := by
  symm
  apply F.neg_eq_of_add_eq_zero
  exact F.neg_add_self x

theorem neg_add (x y : R) : F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  symm
  apply F.neg_eq_of_add_eq_zero
  rw [F.add_assoc, ← F.add_assoc y (F.neg x), F.add_comm y (F.neg x), F.add_assoc (F.neg x) y,
      F.add_neg_self, F.add_zero, F.add_neg_self]

theorem mul_sub (x y z : R) : F.mul x (F.sub y z) = F.sub (F.mul x y) (F.mul x z) := by
  unfold sub; rw [F.mul_add, F.mul_neg]

theorem sub_mul (x y z : R) : F.mul (F.sub x y) z = F.sub (F.mul x z) (F.mul y z) := by
  unfold sub; rw [F.add_mul, F.neg_mul]

theorem ofNat_add (m n : Nat) : F.ofNat (m + n) = F.add (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.add_zero]
  | succ n ih =>
    change F.ofNat ((m + n) + 1) = F.add (F.ofNat m) (F.add (F.ofNat n) F.one)
    simp only [ofNat, ih, F.add_assoc]

theorem ofNat_mul (m n : Nat) : F.ofNat (m * n) = F.mul (F.ofNat m) (F.ofNat n) := by
  induction n with
  | zero => simp [ofNat, F.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, F.ofNat_add, ih]
    simp only [ofNat, F.mul_add, F.mul_one]

theorem ofInt_ofNat (n : Nat) : F.ofInt (n : Int) = F.ofNat n := rfl

theorem ofInt_neg (x : Int) : F.ofInt (-x) = F.neg (F.ofInt x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero =>
      change F.zero = F.neg F.zero
      exact F.neg_eq_of_add_eq_zero (F.zero_add F.zero)
    | succ n => rfl
  | negSucc n =>
    change F.ofNat (n + 1) = F.neg (F.neg (F.ofNat (n + 1)))
    exact (F.neg_neg _).symm

theorem ofInt_add (x y : Int) : F.ofInt (x + y) = F.add (F.ofInt x) (F.ofInt y) := by
  -- Reduce to `ofNat_add` via sign cases
  have hsub_nat : ∀ a b : Nat, F.ofInt ((a : Int) - (b : Int)) = F.sub (F.ofNat a) (F.ofNat b) := by
    intro a b
    by_cases h : b ≤ a
    · have heq : (a : Int) - (b : Int) = ((a - b : Nat) : Int) := by omega
      rw [heq, ofInt_ofNat]
      apply F.add_left_cancel (z := F.ofNat b)
      rw [← F.ofNat_add]
      have hab : b + (a - b) = a := by omega
      rw [hab]
      unfold sub
      rw [F.add_comm (F.ofNat a), ← F.add_assoc, F.add_neg_self, F.zero_add]
    · have heq : (a : Int) - (b : Int) = -(((b - a : Nat) : Int)) := by omega
      rw [heq, F.ofInt_neg, ofInt_ofNat]
      apply F.add_left_cancel (z := F.ofNat b)
      have hab : a + (b - a) = b := by omega
      have hL : F.add (F.ofNat b) (F.neg (F.ofNat (b - a))) = F.ofNat a := by
        have hba : F.ofNat b = F.add (F.ofNat a) (F.ofNat (b - a)) := by rw [← F.ofNat_add, hab]
        rw [hba, F.add_assoc, F.add_neg_self, F.add_zero]
      rw [hL]
      unfold sub
      rw [F.add_comm (F.ofNat a), ← F.add_assoc, F.add_neg_self, F.zero_add]
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact F.ofNat_add a b
    | negSucc b =>
      have h1 : (Int.ofNat a) + (Int.negSucc b) = (a : Int) - ((b + 1 : Nat) : Int) := by
        change (a : Int) + (-((b + 1 : Nat) : Int)) = (a : Int) - ((b + 1 : Nat) : Int); omega
      rw [h1, hsub_nat]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h1 : (Int.negSucc a) + (Int.ofNat b) = (b : Int) - ((a + 1 : Nat) : Int) := by
        change (-((a + 1 : Nat) : Int)) + (b : Int) = (b : Int) - ((a + 1 : Nat) : Int); omega
      rw [h1, hsub_nat]; unfold sub; rw [F.add_comm]; rfl
    | negSucc b =>
      have h1 : (Int.negSucc a) + (Int.negSucc b) = -(((a + 1 + (b + 1) : Nat) : Int)) := by
        change (-((a + 1 : Nat) : Int)) + (-((b + 1 : Nat) : Int)) = -(((a + 1 + (b + 1) : Nat) : Int)); omega
      rw [h1, F.ofInt_neg, ofInt_ofNat, F.ofNat_add, F.neg_add]; rfl

theorem ofInt_sub (x y : Int) : F.ofInt (x - y) = F.sub (F.ofInt x) (F.ofInt y) := by
  have : x - y = x + (-y) := Int.sub_eq_add_neg
  rw [this, F.ofInt_add, F.ofInt_neg]; rfl

theorem ofInt_mul (x y : Int) : F.ofInt (x * y) = F.mul (F.ofInt x) (F.ofInt y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact F.ofNat_mul a b
    | negSucc b =>
      have h1 : (Int.ofNat a) * (Int.negSucc b) = -(((a * (b + 1) : Nat) : Int)) := by
        change (a : Int) * (-((b + 1 : Nat) : Int)) = -(((a * (b + 1) : Nat) : Int))
        rw [Int.mul_neg, Int.ofNat_mul]
      rw [h1, F.ofInt_neg, ofInt_ofNat, F.ofNat_mul, ← F.mul_neg]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have h1 : (Int.negSucc a) * (Int.ofNat b) = -((((a + 1) * b : Nat) : Int)) := by
        change (-((a + 1 : Nat) : Int)) * (b : Int) = -((((a + 1) * b : Nat) : Int))
        rw [Int.neg_mul, Int.ofNat_mul]
      rw [h1, F.ofInt_neg, ofInt_ofNat, F.ofNat_mul, ← F.neg_mul]; rfl
    | negSucc b =>
      have h1 : (Int.negSucc a) * (Int.negSucc b) = (((a + 1) * (b + 1) : Nat) : Int) := by
        change (-((a + 1 : Nat) : Int)) * (-((b + 1 : Nat) : Int)) = (((a + 1) * (b + 1) : Nat) : Int)
        rw [Int.neg_mul_neg, Int.ofNat_mul]
      rw [h1, ofInt_ofNat, F.ofNat_mul]
      change F.mul (F.ofNat (a + 1)) (F.ofNat (b + 1)) = F.mul (F.neg (F.ofNat (a + 1))) (F.neg (F.ofNat (b + 1)))
      rw [F.neg_mul, F.mul_neg, F.neg_neg]

/-! ### Order Lemmas inside `OrderedFieldModel` -/

theorem lt_le {x y : R} (h : F.lt x y) : F.le x y := ((F.lt_iff_le_not_le x y).mp h).1

theorem not_le_of_lt {x y : R} (h : F.lt x y) : ¬ F.le y x := ((F.lt_iff_le_not_le x y).mp h).2

theorem le_total (x y : R) : F.le x y ∨ F.le y x := by
  rcases F.lt_or_le x y with h | h
  · exact Or.inl (F.lt_le h)
  · exact Or.inr h

theorem lt_of_le_of_lt {x y z : R} (h1 : F.le x y) (h2 : F.lt y z) : F.lt x z := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans h1 h2.1, fun hzx => h2.2 (F.le_trans hzx h1)⟩

theorem lt_of_lt_of_le {x y z : R} (h1 : F.lt x y) (h2 : F.le y z) : F.lt x z := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans h1.1 h2, fun hzx => h1.2 (F.le_trans h2 hzx)⟩

theorem lt_trans {x y z : R} (h1 : F.lt x y) (h2 : F.lt y z) : F.lt x z :=
  F.lt_of_lt_of_le h1 (F.lt_le h2)

theorem add_le_add_left {x y : R} (z : R) (h : F.le x y) : F.le (F.add z x) (F.add z y) := by
  rw [F.add_comm z x, F.add_comm z y]; exact F.add_le_add_right z h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) : F.le (F.add a c) (F.add b d) :=
  F.le_trans (F.add_le_add_right c h1) (F.add_le_add_left b h2)

theorem add_lt_add_right {x y : R} (z : R) (h : F.lt x y) : F.lt (F.add x z) (F.add y z) := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨F.add_le_add_right z h.1, fun hge => h.2 ?_⟩
  have h1 := F.add_le_add_right (F.neg z) hge
  rw [F.add_assoc, F.add_assoc, F.add_neg_self, F.add_zero, F.add_zero] at h1
  exact h1

theorem add_lt_add_left {x y : R} (z : R) (h : F.lt x y) : F.lt (F.add z x) (F.add z y) := by
  rw [F.add_comm z x, F.add_comm z y]; exact F.add_lt_add_right z h

theorem add_lt_add {a b c d : R} (h1 : F.lt a b) (h2 : F.lt c d) : F.lt (F.add a c) (F.add b d) :=
  F.lt_trans (F.add_lt_add_right c h1) (F.add_lt_add_left b h2)

theorem sub_nonneg_of_le {x y : R} (h : F.le x y) : F.le F.zero (F.sub y x) := by
  have h1 := F.add_le_add_right (F.neg x) h
  rw [F.add_neg_self] at h1
  exact h1

theorem le_of_sub_nonneg {x y : R} (h : F.le F.zero (F.sub y x)) : F.le x y := by
  have h1 := F.add_le_add_right x h
  unfold sub at h1
  rw [F.zero_add, F.add_assoc, F.neg_add_self, F.add_zero] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {x y z : R} (hz : F.le F.zero z) (h : F.le x y) :
    F.le (F.mul z x) (F.mul z y) := by
  apply F.le_of_sub_nonneg
  rw [← F.mul_sub]
  exact F.mul_nonneg hz (F.sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {x y z : R} (hz : F.le F.zero z) (h : F.le x y) :
    F.le (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm x z, F.mul_comm y z]
  exact F.mul_le_mul_of_nonneg_left hz h

theorem mul_le_mul {a b c d : R} (hab : F.le a b) (hcd : F.le c d)
    (hc : F.le F.zero c) (hb : F.le F.zero b) : F.le (F.mul a c) (F.mul b d) :=
  F.le_trans (F.mul_le_mul_of_nonneg_right hc hab) (F.mul_le_mul_of_nonneg_left hb hcd)

theorem ne_zero_of_pos {x : R} (hx : F.lt F.zero x) : x ≠ F.zero := by
  intro h0; subst h0
  exact (F.not_le_of_lt hx) (F.le_refl F.zero)

theorem inv_pos {x : R} (hx : F.lt F.zero x) : F.lt F.zero (F.inv x) := by
  rcases F.lt_or_le F.zero (F.inv x) with hpos | hle
  · exact hpos
  · exfalso
    have hneg : F.le F.zero (F.neg (F.inv x)) := by
      have := F.add_le_add_right (F.neg (F.inv x)) hle
      rwa [F.add_neg_self, F.zero_add] at this
    have hprod : F.le F.zero (F.mul x (F.neg (F.inv x))) := F.mul_nonneg (F.lt_le hx) hneg
    rw [F.mul_neg, F.mul_inv_cancel x (F.ne_zero_of_pos hx)] at hprod
    have h1 := F.add_le_add_right F.one hprod
    rw [F.zero_add, F.neg_add_self] at h1
    exact F.not_le_of_lt F.zero_lt_one h1

theorem mul_pos {x y : R} (hx : F.lt F.zero x) (hy : F.lt F.zero y) : F.lt F.zero (F.mul x y) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.mul_nonneg (F.lt_le hx) (F.lt_le hy), fun hle => ?_⟩
  have hinv := F.inv_pos hx
  have h1 := F.mul_le_mul_of_nonneg_left (F.lt_le hinv) hle
  rw [← F.mul_assoc, F.mul_comm (F.inv x) x, F.mul_inv_cancel x (F.ne_zero_of_pos hx),
      F.one_mul, F.mul_zero] at h1
  exact F.not_le_of_lt hy h1

theorem mul_lt_mul_of_pos_left {x y z : R} (hz : F.lt F.zero z) (h : F.lt x y) :
    F.lt (F.mul z x) (F.mul z y) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.mul_le_mul_of_nonneg_left (F.lt_le hz) (F.lt_le h), fun hge => ?_⟩
  have h1 := F.mul_le_mul_of_nonneg_left (F.lt_le (F.inv_pos hz)) hge
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv z) z,
      F.mul_inv_cancel z (F.ne_zero_of_pos hz), F.one_mul, F.one_mul] at h1
  exact F.not_le_of_lt h h1

theorem mul_lt_mul_of_pos_right {x y z : R} (hz : F.lt F.zero z) (h : F.lt x y) :
    F.lt (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm x z, F.mul_comm y z]
  exact F.mul_lt_mul_of_pos_left hz h

theorem pow_nonneg {x : R} (hx : F.le F.zero x) (n : Nat) : F.le F.zero (F.pow x n) := by
  induction n with
  | zero => exact F.lt_le F.zero_lt_one
  | succ n ih => exact F.mul_nonneg ih hx

theorem pow_pos {x : R} (hx : F.lt F.zero x) (n : Nat) : F.lt F.zero (F.pow x n) := by
  induction n with
  | zero => exact F.zero_lt_one
  | succ n ih => exact F.mul_pos ih hx

theorem pow_le_pow_left {x y : R} (hx : F.le F.zero x) (hxy : F.le x y) (n : Nat) :
    F.le (F.pow x n) (F.pow y n) := by
  induction n with
  | zero => exact F.le_refl F.one
  | succ n ih =>
    have hy : F.le F.zero y := F.le_trans hx hxy
    exact F.mul_le_mul ih hxy hx (F.pow_nonneg hy n)

theorem pow_add (x : R) (m n : Nat) : F.pow x (m + n) = F.mul (F.pow x m) (F.pow x n) := by
  induction n with
  | zero => simp [pow, F.mul_one]
  | succ n ih =>
    change F.mul (F.pow x (m + n)) x = F.mul (F.pow x m) (F.mul (F.pow x n) x)
    rw [ih, F.mul_assoc]

theorem pow_mul (x : R) (m n : Nat) : F.pow x (m * n) = F.pow (F.pow x m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [Nat.mul_succ, F.pow_add, ih]; rfl

theorem mul_pow (x y : R) (n : Nat) : F.pow (F.mul x y) n = F.mul (F.pow x n) (F.pow y n) := by
  induction n with
  | zero => simp [pow, F.one_mul]
  | succ n ih =>
    change F.mul (F.pow (F.mul x y) n) (F.mul x y) = F.mul (F.mul (F.pow x n) x) (F.mul (F.pow y n) y)
    rw [ih, F.mul_assoc, ← F.mul_assoc (F.pow y n) x y, F.mul_comm (F.pow y n) x,
        F.mul_assoc x (F.pow y n) y, ← F.mul_assoc]

theorem pow_inv (x : R) (hx : x ≠ F.zero) (n : Nat) :
    F.mul (F.pow x n) (F.pow (F.inv x) n) = F.one := by
  rw [← F.mul_pow, F.mul_inv_cancel x hx]
  induction n with
  | zero => rfl
  | succ n ih => change F.mul (F.pow F.one n) F.one = F.one; rw [ih, F.one_mul]

theorem ofNat_nonneg (n : Nat) : F.le F.zero (F.ofNat n) := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    have h1 := F.add_le_add ih (F.lt_le F.zero_lt_one)
    rw [F.zero_add] at h1; exact h1

theorem ofNat_pos {n : Nat} (hn : 0 < n) : F.lt F.zero (F.ofNat n) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n =>
    have h1 := F.add_le_add_right F.one (F.ofNat_nonneg n)
    rw [F.zero_add] at h1
    exact F.lt_of_lt_of_le F.zero_lt_one h1

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : F.le (F.ofNat m) (F.ofNat n) := by
  have hk : m + (n - m) = n := by omega
  rw [← hk, F.ofNat_add]
  have := F.add_le_add_left (F.ofNat m) (F.ofNat_nonneg (n - m))
  rwa [F.add_zero] at this

/-! ### Exact `ℤ[√2]` Embedding Product & Norm Lower Bound -/

/-- The product of the two real embeddings of `z ∈ ℤ[√2]` equals its integer norm:
    `emb1(z) · emb2(z) = ofInt(N(z))`. -/
theorem emb1_mul_emb2 (z : ZSqrt2) :
    F.mul (F.emb1 z) (F.emb2 z) = F.ofInt (ZSqrt2.norm z) := by
  unfold emb1 emb2 ZSqrt2.norm
  rw [F.mul_sub, F.add_mul, F.add_mul]
  -- (a² + b√2 a) - (a b√2 + (b√2)(b√2)) = a² - 2 b²
  have hmid : F.mul (F.mul (F.ofInt z.b) F.sqrt2) (F.ofInt z.a)
      = F.mul (F.ofInt z.a) (F.mul (F.ofInt z.b) F.sqrt2) := by
    rw [F.mul_comm]
  have hsq : F.mul (F.mul (F.ofInt z.b) F.sqrt2) (F.mul (F.ofInt z.b) F.sqrt2)
      = F.mul (F.ofInt 2) (F.mul (F.ofInt z.b) (F.ofInt z.b)) := by
    have h2 : F.ofInt 2 = F.add F.one F.one := by
      change F.add (F.add F.zero F.one) F.one = F.add F.one F.one
      rw [F.zero_add]
    rw [h2, ← F.sqrt2_sq]
    rw [F.mul_assoc, ← F.mul_assoc F.sqrt2 (F.ofInt z.b) F.sqrt2,
        F.mul_comm F.sqrt2 (F.ofInt z.b), F.mul_assoc (F.ofInt z.b) F.sqrt2 F.sqrt2,
        ← F.mul_assoc, F.mul_comm]
  rw [hmid, hsq]
  have hcancel : ∀ X Y W : R, F.sub (F.add X W) (F.add W Y) = F.sub X Y := by
    intro X Y W
    unfold sub
    rw [F.neg_add, F.add_assoc X W, ← F.add_assoc W (F.neg W), F.add_neg_self, F.zero_add]
  rw [hcancel, F.ofInt_sub, F.ofInt_mul, F.ofInt_mul, F.ofInt_mul]

/-- For every nonzero `z ∈ ℤ[√2]`, `1 ≤ |emb1(z)| · |emb2(z)|`. -/
theorem emb_norm_ge_one {z : ZSqrt2} (hz : z ≠ ZSqrt2.zero) :
    F.le F.one (F.mul (F.abs (F.emb1 z)) (F.abs (F.emb2 z))) := by
  rw [← F.abs_mul, F.emb1_mul_emb2]
  have h1 : 1 ≤ (ZSqrt2.norm z).natAbs := ZSqrt2.norm_ge_one_of_ne_zero hz
  have habs_int : F.abs (F.ofInt (ZSqrt2.norm z)) = F.ofNat (ZSqrt2.norm z).natAbs := by
    cases h : ZSqrt2.norm z with
    | ofNat k =>
      change F.abs (F.ofNat k) = F.ofNat k
      exact F.abs_of_nonneg (F.ofNat_nonneg k)
    | negSucc k =>
      change F.abs (F.neg (F.ofNat (k + 1))) = F.ofNat (k + 1)
      rw [F.abs_neg]
      exact F.abs_of_nonneg (F.ofNat_nonneg (k + 1))
  rw [habs_int]
  have h1' := F.ofNat_le_ofNat h1
  change F.le (F.add F.zero F.one) (F.ofNat (ZSqrt2.norm z).natAbs) at h1'
  rwa [F.zero_add] at h1'

/-- Linear-form identity for `emb1`:
    `emb1(u Q - v P) = v (emb1(Q) α - emb1(P)) - v emb1(Q) (α - u/v)`
    hence `|emb1(u Q - v P)| ≤ v |emb1(Q)| |α - u/v| + v |emb1(Q) α - emb1(P)|`. -/
theorem emb1_linear_form_bound (P Q : ZSqrt2) (α : R) (u : Int) (v : Nat) (hv : 0 < v) :
    let β := ZSqrt2.sub (ZSqrt2.scale u Q) (ZSqrt2.scale (v : Int) P)
    let vR := F.ofNat v
    let δ := F.abs (F.sub α (F.div (F.ofInt u) vR))
    F.le (F.abs (F.emb1 β))
      (F.add (F.mul (F.mul vR (F.abs (F.emb1 Q))) δ)
             (F.mul vR (F.abs (F.sub (F.mul (F.emb1 Q) α) (F.emb1 P))))) := by
  intro β vR δ
  have hv_pos : F.lt F.zero vR := F.ofNat_pos hv
  have hv_nz : vR ≠ F.zero := F.ne_zero_of_pos hv_pos
  have hemb_scale : ∀ (k : Int) (z : ZSqrt2), F.emb1 (ZSqrt2.scale k z) = F.mul (F.ofInt k) (F.emb1 z) := by
    intro k z
    unfold emb1 ZSqrt2.scale
    dsimp only
    rw [F.ofInt_mul, F.ofInt_mul, F.mul_add, F.mul_assoc]
  have hemb_sub : ∀ x y : ZSqrt2, F.emb1 (ZSqrt2.sub x y) = F.sub (F.emb1 x) (F.emb1 y) := by
    intro x y
    unfold emb1 ZSqrt2.sub sub
    dsimp only
    rw [F.ofInt_sub, F.ofInt_sub, F.sub_mul]
    unfold sub
    rw [F.neg_add, F.add_assoc, ← F.add_assoc (F.neg (F.ofInt y.a)),
        F.add_comm (F.neg (F.ofInt y.a)), F.add_assoc, ← F.add_assoc]
  have hβ_eq : F.emb1 β = F.add
      (F.neg (F.mul (F.mul vR (F.emb1 Q)) (F.sub α (F.div (F.ofInt u) vR))))
      (F.mul vR (F.sub (F.mul (F.emb1 Q) α) (F.emb1 P))) := by
    unfold β
    rw [hemb_sub, hemb_scale, hemb_scale]
    change F.sub (F.mul (F.ofInt u) (F.emb1 Q)) (F.mul vR (F.emb1 P)) = _
    rw [F.mul_sub, F.mul_sub]
    have hdiv : F.mul (F.mul vR (F.emb1 Q)) (F.div (F.ofInt u) vR) = F.mul (F.ofInt u) (F.emb1 Q) := by
      unfold div
      rw [F.mul_comm vR (F.emb1 Q), F.mul_assoc, F.mul_comm vR, F.mul_assoc,
          F.mul_comm (F.inv vR) vR, F.mul_inv_cancel vR hv_nz, F.mul_one, F.mul_comm]
    rw [hdiv]
    unfold sub
    rw [F.neg_add, F.neg_neg, F.mul_assoc vR (F.emb1 Q) α,
        F.add_comm (F.neg (F.mul vR (F.mul (F.emb1 Q) α))) (F.mul (F.ofInt u) (F.emb1 Q)),
        F.add_assoc, ← F.add_assoc (F.neg (F.mul vR (F.mul (F.emb1 Q) α))),
        F.neg_add_self, F.zero_add]
  rw [hβ_eq]
  have htri := F.abs_add_le
    (F.neg (F.mul (F.mul vR (F.emb1 Q)) (F.sub α (F.div (F.ofInt u) vR))))
    (F.mul vR (F.sub (F.mul (F.emb1 Q) α) (F.emb1 P)))
  rw [F.abs_neg, F.abs_mul, F.abs_mul, F.abs_mul, F.abs_of_nonneg (F.lt_le hv_pos)] at htri
  exact htri

/-- Identical linear-form bound for the conjugate embedding `emb2`. -/
theorem emb2_linear_form_bound (P Q : ZSqrt2) (α : R) (u : Int) (v : Nat) (hv : 0 < v) :
    let β := ZSqrt2.sub (ZSqrt2.scale u Q) (ZSqrt2.scale (v : Int) P)
    let vR := F.ofNat v
    let δ := F.abs (F.sub α (F.div (F.ofInt u) vR))
    F.le (F.abs (F.emb2 β))
      (F.add (F.mul (F.mul vR (F.abs (F.emb2 Q))) δ)
             (F.mul vR (F.abs (F.sub (F.mul (F.emb2 Q) α) (F.emb2 P))))) := by
  intro β vR δ
  have hv_pos : F.lt F.zero vR := F.ofNat_pos hv
  have hv_nz : vR ≠ F.zero := F.ne_zero_of_pos hv_pos
  have hemb_scale : ∀ (k : Int) (z : ZSqrt2), F.emb2 (ZSqrt2.scale k z) = F.mul (F.ofInt k) (F.emb2 z) := by
    intro k z
    unfold emb2 ZSqrt2.scale
    dsimp only
    rw [F.ofInt_mul, F.ofInt_mul, F.mul_sub, F.mul_assoc]
  have hemb_sub : ∀ x y : ZSqrt2, F.emb2 (ZSqrt2.sub x y) = F.sub (F.emb2 x) (F.emb2 y) := by
    intro x y
    unfold emb2 ZSqrt2.sub sub
    dsimp only
    rw [F.ofInt_sub, F.ofInt_sub, F.sub_mul]
    unfold sub
    rw [F.neg_add, F.neg_add, F.neg_neg, F.add_assoc, ← F.add_assoc (F.neg (F.ofInt y.a)),
        F.add_comm (F.neg (F.ofInt y.a)), F.add_assoc, ← F.add_assoc]
  have hβ_eq : F.emb2 β = F.add
      (F.neg (F.mul (F.mul vR (F.emb2 Q)) (F.sub α (F.div (F.ofInt u) vR))))
      (F.mul vR (F.sub (F.mul (F.emb2 Q) α) (F.emb2 P))) := by
    unfold β
    rw [hemb_sub, hemb_scale, hemb_scale]
    change F.sub (F.mul (F.ofInt u) (F.emb2 Q)) (F.mul vR (F.emb2 P)) = _
    rw [F.mul_sub, F.mul_sub]
    have hdiv : F.mul (F.mul vR (F.emb2 Q)) (F.div (F.ofInt u) vR) = F.mul (F.ofInt u) (F.emb2 Q) := by
      unfold div
      rw [F.mul_comm vR (F.emb2 Q), F.mul_assoc, F.mul_comm vR, F.mul_assoc,
          F.mul_comm (F.inv vR) vR, F.mul_inv_cancel vR hv_nz, F.mul_one, F.mul_comm]
    rw [hdiv]
    unfold sub
    rw [F.neg_add, F.neg_neg, F.mul_assoc vR (F.emb2 Q) α,
        F.add_comm (F.neg (F.mul vR (F.mul (F.emb2 Q) α))) (F.mul (F.ofInt u) (F.emb2 Q)),
        F.add_assoc, ← F.add_assoc (F.neg (F.mul vR (F.mul (F.emb2 Q) α))),
        F.neg_add_self, F.zero_add]
  rw [hβ_eq]
  have htri := F.abs_add_le
    (F.neg (F.mul (F.mul vR (F.emb2 Q)) (F.sub α (F.div (F.ofInt u) vR))))
    (F.mul vR (F.sub (F.mul (F.emb2 Q) α) (F.emb2 P)))
  rw [F.abs_neg, F.abs_mul, F.abs_mul, F.abs_mul, F.abs_of_nonneg (F.lt_le hv_pos)] at htri
  exact htri

/-! ## 3. Single-Step Two-Embedding Exclusion Theorem -/

/-- **Two-Embedding Norm Exclusion Lemma**:
    Given `|β₁| · |β₂| ≥ 1`, upper bounds `|β₁| ≤ v A₁ δ + v E₁`, `|β₂| ≤ v A₂ δ + v B₂`
    (with `v, A₁, E₁, A₂, B₂ > 0`, `δ ≥ 0`), and the smallness hypothesis `2 v² E₁ B₂ ≤ 1`
    (i.e. `v² E₁ B₂ ≤ 1/2`):
    it is impossible for BOTH `4 v² (A₁ B₂ + A₂ E₁) δ < 1` and `4 v² A₁ A₂ δ² < 1` to hold!
    Equivalently, at least one of the two lower bounds holds:
    `1 ≤ 4 v² (A₁ B₂ + A₂ E₁) δ` or `1 ≤ 4 v² A₁ A₂ δ²`. -/
theorem two_embedding_exclude_good_fraction
    {b1 b2 v A1 E1 A2 B2 δ : R}
    (_hb1_nn : F.le F.zero b1) (hb2_nn : F.le F.zero b2)
    (hnorm : F.le F.one (F.mul b1 b2))
    (hv : F.lt F.zero v) (hA1 : F.le F.zero A1) (hE1 : F.le F.zero E1)
    (_hA2 : F.le F.zero A2) (_hB2 : F.le F.zero B2) (hδ : F.le F.zero δ)
    (hb1 : F.le b1 (F.add (F.mul (F.mul v A1) δ) (F.mul v E1)))
    (hb2 : F.le b2 (F.add (F.mul (F.mul v A2) δ) (F.mul v B2)))
    (hsmall : F.le (F.mul (F.ofNat 2) (F.mul (F.mul v v) (F.mul E1 B2))) F.one) :
    F.le F.one (F.mul (F.ofNat 4) (F.mul (F.mul v v) (F.mul (F.add (F.mul A1 B2) (F.mul A2 E1)) δ)))
    ∨ F.le F.one (F.mul (F.ofNat 4) (F.mul (F.mul v v) (F.mul (F.mul A1 A2) (F.mul δ δ)))) := by
  have hv_nn : F.le F.zero v := F.lt_le hv
  have hRHS1_nn : F.le F.zero (F.add (F.mul (F.mul v A1) δ) (F.mul v E1)) := by
    have t1 := F.mul_nonneg (F.mul_nonneg hv_nn hA1) hδ
    have t2 := F.mul_nonneg hv_nn hE1
    have h := F.add_le_add t1 t2; rwa [F.zero_add] at h
  have hprod : F.le F.one
      (F.mul (F.add (F.mul (F.mul v A1) δ) (F.mul v E1))
             (F.add (F.mul (F.mul v A2) δ) (F.mul v B2))) :=
    F.le_trans hnorm (F.mul_le_mul hb1 hb2 hb2_nn hRHS1_nn)
  -- Expand the product as Q_term + L_term + C_term
  let vv := F.mul v v
  let Q_term := F.mul vv (F.mul (F.mul A1 A2) (F.mul δ δ))
  let L_term := F.mul vv (F.mul (F.add (F.mul A1 B2) (F.mul A2 E1)) δ)
  let C_term := F.mul vv (F.mul E1 B2)
  have hexpand :
      F.mul (F.add (F.mul (F.mul v A1) δ) (F.mul v E1))
            (F.add (F.mul (F.mul v A2) δ) (F.mul v B2))
      = F.add (F.add Q_term L_term) C_term := by
    rw [F.add_mul, F.mul_add, F.mul_add]
    have t1 : F.mul (F.mul (F.mul v A1) δ) (F.mul (F.mul v A2) δ) = Q_term := by unfold Q_term vv; ac_rfl
    have t2 : F.mul (F.mul (F.mul v A1) δ) (F.mul v B2) = F.mul vv (F.mul (F.mul A1 B2) δ) := by unfold vv; ac_rfl
    have t3 : F.mul (F.mul v E1) (F.mul (F.mul v A2) δ) = F.mul vv (F.mul (F.mul A2 E1) δ) := by unfold vv; ac_rfl
    have t4 : F.mul (F.mul v E1) (F.mul v B2) = C_term := by unfold C_term vv; ac_rfl
    rw [t1, t2, t3, t4]
    unfold L_term
    rw [F.add_mul (F.mul A1 B2) (F.mul A2 E1) δ, F.mul_add vv]
    ac_rfl
  rw [hexpand] at hprod
  -- Multiply both sides by 4: 4 ≤ 4 Q + 4 L + 4 C ≤ 4 Q + 4 L + 2 (since 2 C ≤ 1)
  have h4_eq : F.ofNat 4 = F.add (F.ofNat 2) (F.ofNat 2) := F.ofNat_add 2 2
  have h2_eq : F.ofNat 2 = F.add F.one F.one := by
    change F.add (F.add F.zero F.one) F.one = F.add F.one F.one
    rw [F.zero_add]
  have h4_pos : F.lt F.zero (F.ofNat 4) := F.ofNat_pos (by decide)
  have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by decide)
  have h4prod : F.le (F.ofNat 4)
      (F.add (F.add (F.mul (F.ofNat 4) Q_term) (F.mul (F.ofNat 4) L_term)) (F.mul (F.ofNat 4) C_term)) := by
    have := F.mul_le_mul_of_nonneg_left (F.lt_le h4_pos) hprod
    rw [F.mul_one, F.mul_add, F.mul_add] at this
    exact this
  have h4C : F.le (F.mul (F.ofNat 4) C_term) (F.ofNat 2) := by
    have h2mul : F.ofNat 4 = F.mul (F.ofNat 2) (F.ofNat 2) := F.ofNat_mul 2 2
    rw [h2mul, F.mul_assoc]
    have := F.mul_le_mul_of_nonneg_left (F.lt_le h2_pos) hsmall
    rwa [F.mul_one] at this
  -- Now split on `4 L < 1 ∨ 1 ≤ 4 L` and `4 Q < 1 ∨ 1 ≤ 4 Q`
  rcases F.lt_or_le (F.mul (F.ofNat 4) L_term) F.one with hL_lt | hL_ge
  · rcases F.lt_or_le (F.mul (F.ofNat 4) Q_term) F.one with hQ_lt | hQ_ge
    · exfalso
      have hQL_lt : F.lt (F.add (F.mul (F.ofNat 4) Q_term) (F.mul (F.ofNat 4) L_term)) (F.ofNat 2) := by
        rw [h2_eq]; exact F.add_lt_add hQ_lt hL_lt
      have hsum_lt : F.lt
          (F.add (F.add (F.mul (F.ofNat 4) Q_term) (F.mul (F.ofNat 4) L_term)) (F.mul (F.ofNat 4) C_term))
          (F.ofNat 4) := by
        have hlt2 := F.lt_of_lt_of_le (F.add_lt_add_right (F.mul (F.ofNat 4) C_term) hQL_lt)
          (F.add_le_add_left (F.ofNat 2) h4C)
        rwa [← h4_eq] at hlt2
      exact F.not_le_of_lt hsum_lt h4prod
    · exact Or.inr hQ_ge
  · exact Or.inl hL_ge

/-! ## 4. Constructive Minimal-Scale Selection (Zero `Classical.choice`) -/

/-- Purely constructive minimal witness search in `Prop` (requires NO `Decidable`,
    NO `Classical.choice`, only propositional disjunction `P k ∨ ¬ P k`). -/
theorem exists_min_nat_prop (P : Nat → Prop) (hdec : ∀ k, P k ∨ ¬ P k) :
    ∀ N : Nat, P N → ∃ n : Nat, P n ∧ (n = 0 ∨ ¬ P (n - 1)) := by
  intro N
  induction N with
  | zero =>
    intro h0
    exact ⟨0, h0, Or.inl rfl⟩
  | succ N ih =>
    intro hS
    rcases hdec N with hN | hnN
    · exact ih hN
    · exact ⟨N + 1, hS, Or.inr hnN⟩

/-! ## 5. Full Sequence-to-Irrationality-Exponent Theorem -/

/-- Analytic envelope bundle for an infinite sequence of simultaneous `ℤ[√2]`
    approximants `(P_n, Q_n)` to a real number `α`.
    All analytic inequalities are stated explicitly here — zero global axioms. -/
structure SimultaneousApproxSequence {R : Type} (F : OrderedFieldModel R) (α : R) where
  P : Nat → ZSqrt2
  Q : Nat → ZSqrt2
  -- Consecutive non-vanishing determinant (proved algebraically in `ModularD64` + `GaussCFCasoratian`)
  det_ne_zero : ∀ n, ZSqrt2.sub (ZSqrt2.mul (P n) (Q (n + 1))) (ZSqrt2.mul (P (n + 1)) (Q n)) ≠ ZSqrt2.zero
  -- Exponential bases (`a1, a2, e1, b2 > 0`, `a1, a2 ≥ 1`, `b2 < e1`, `e1 > 1`, `C ≥ 1`)
  C : R
  a1 : R
  e1 : R
  a2 : R
  b2 : R
  C_ge_one : F.le F.one C
  a1_ge_one : F.le F.one a1
  a2_ge_one : F.le F.one a2
  b2_ge_one : F.le F.one b2
  b2_lt_e1 : F.lt b2 e1
  -- Simultaneous exponential size bounds at both embeddings for every `n : Nat`
  Q1_bound : ∀ n, F.le (F.abs (F.emb1 (Q n))) (F.mul C (F.pow a1 n))
  R1_bound : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb1 (Q n)) α) (F.emb1 (P n))))
      (F.mul C (F.pow (F.inv e1) n))
  Q2_bound : ∀ n, F.le (F.abs (F.emb2 (Q n))) (F.mul C (F.pow a2 n))
  R2_bound : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb2 (Q n)) α) (F.emb2 (P n))))
      (F.mul C (F.pow b2 n))

/-- **Master Size-Estimates-to-Exclusion Theorem**:
    Given a `SimultaneousApproxSequence F α S` and ANY rational exponent `M = p / q`
    (`q ≥ 1`, `p ≥ 2 q`) satisfying the two multiplicative exponent conditions
    1. `(a₁ b₂)^{2q} ≤ (e₁ / b₂)^{p - 2q}`  (i.e. `p/q ≥ 2 + 2(A₁ + B₂)/(E₁ - B₂)`),
    2. `(a₁ a₂)^q ≤ (e₁ / b₂)^{p - q}`      (i.e. `p/q ≥ 1 + (A₁ + A₂)/(E₁ - B₂)`),
    and `a₂ ≤ a₁ b₂ e₁` (automatically true when `A₂ < A₁ + B₂ + E₁`),
    there exists an explicit strictly positive constant `K₀ > 0` such that
    for EVERY `u : Int` and EVERY `v : Nat` with `v ≥ 1`:
      `K₀ ≤ v^p · |α - u/v|^q`. -/
theorem sequence_excludes_good_fractions {R : Type} (F : OrderedFieldModel R) {α : R}
    (S : SimultaneousApproxSequence F α)
    (p q : Nat) (hq : 1 ≤ q) (hp2q : 2 * q ≤ p)
    (h_lin_exp : F.le (F.pow (F.mul S.a1 S.b2) (2 * q))
      (F.pow (F.div S.e1 S.b2) (p - 2 * q)))
    (h_quad_exp : F.le (F.pow (F.mul S.a1 S.a2) q)
      (F.pow (F.div S.e1 S.b2) (p - q)))
    (h_dom : F.le S.a2 (F.mul S.a1 (F.mul S.b2 S.e1))) :
    ∃ K0 : R, F.lt F.zero K0 ∧
      ∀ (u : Int) (v : Nat), 1 ≤ v →
        F.le K0 (F.mul (F.pow (F.ofNat v) p)
          (F.pow (F.abs (F.sub α (F.div (F.ofInt u) (F.ofNat v)))) q)) := by
  have h1_pos : F.lt F.zero F.one := F.zero_lt_one
  have hC_pos : F.lt F.zero S.C := F.lt_of_lt_of_le h1_pos S.C_ge_one
  have ha1_pos : F.lt F.zero S.a1 := F.lt_of_lt_of_le h1_pos S.a1_ge_one
  have ha2_pos : F.lt F.zero S.a2 := F.lt_of_lt_of_le h1_pos S.a2_ge_one
  have hb2_pos : F.lt F.zero S.b2 := F.lt_of_lt_of_le h1_pos S.b2_ge_one
  have he1_pos : F.lt F.zero S.e1 := F.lt_trans hb2_pos S.b2_lt_e1
  have he1_gt1 : F.lt F.one S.e1 := F.lt_of_le_of_lt S.b2_ge_one S.b2_lt_e1
  have hb2_nz : S.b2 ≠ F.zero := F.ne_zero_of_pos hb2_pos
  have he1_nz : S.e1 ≠ F.zero := F.ne_zero_of_pos he1_pos
  let ratio := F.div S.e1 S.b2
  have hratio_gt1 : F.lt F.one ratio := by
    unfold ratio div
    have hinv := F.inv_pos hb2_pos
    have hlt := F.mul_lt_mul_of_pos_right hinv S.b2_lt_e1
    rwa [F.mul_inv_cancel S.b2 hb2_nz] at hlt
  have hratio_pos : F.lt F.zero ratio := F.lt_trans h1_pos hratio_gt1
  have hratio_le : F.le F.one ratio := F.lt_le hratio_gt1
  -- Define explicit uniform upper multiplier `M_lin` and `M_quad` so
  -- `K0 = inv (max (M_lin^q, M_quad))` works for ALL `v ≥ 1`!
  -- From minimal `n` with `2 C² v² ≤ ratio^n`, we have `ratio^n ≤ 2 C² ratio v²` (if `n ≥ 1`),
  -- and if `n = 0` then `ratio^0 = 1 ≤ 2 C² ratio v²` STILL holds since `C ≥ 1, ratio > 1, v ≥ 1`!
  let B_scale := F.mul (F.ofNat 2) (F.mul (F.mul S.C S.C) ratio)
  have hB_pos : F.lt F.zero B_scale :=
    F.mul_pos (F.ofNat_pos (by decide)) (F.mul_pos (F.mul_pos hC_pos hC_pos) hratio_pos)
  -- For `m ∈ {n, n+1}`, `m ≤ n + 1`:
  -- Linear factor `4 v² (A₁ B₂ + A₂ E₁) ≤ 8 C² v² (a₁ b₂)^{n+1}` (since `A₂ E₁ ≤ A₁ B₂` at every `m`!)
  -- Wait: check `a₂^m e₁^{-m} ≤ a₁^m b₂^m`!
  -- Because `a₂ ≤ a₁ b₂ e₁` implies `a₂ e₁^{-1} ≤ a₁ b₂`, hence `(a₂/e₁)^m ≤ (a₁ b₂)^m`!
  have ha2_e1_le : F.le (F.mul S.a2 (F.inv S.e1)) (F.mul S.a1 S.b2) := by
    have h := F.mul_le_mul_of_nonneg_right (F.lt_le (F.inv_pos he1_pos)) h_dom
    rw [F.mul_assoc S.a1, F.mul_assoc S.b2, F.mul_inv_cancel S.e1 he1_nz, F.mul_one] at h
    exact h
  let M1 := F.mul (F.ofNat 8) (F.mul (F.mul S.C S.C) (F.mul S.a1 S.b2))
  let M2 := F.mul (F.ofNat 4) (F.mul (F.mul S.C S.C) (F.mul S.a1 S.a2))
  have hM1_pos : F.lt F.zero M1 :=
    F.mul_pos (F.ofNat_pos (by decide)) (F.mul_pos (F.mul_pos hC_pos hC_pos) (F.mul_pos ha1_pos hb2_pos))
  have hM2_pos : F.lt F.zero M2 :=
    F.mul_pos (F.ofNat_pos (by decide)) (F.mul_pos (F.mul_pos hC_pos hC_pos) (F.mul_pos ha1_pos ha2_pos))
  -- Total denominator constants:
  -- Linear branch gives: `1 ≤ M1^{2q} · B_scale^{p - 2q} · (v^p δ^q)^2`!
  -- Wait: simpler! Raising `1 ≤ M1 · v² · (a₁ b₂)^n · δ` to power `2q`:
  -- `1 ≤ M1^{2q} · v^{4q} · (a₁ b₂)^{2q n} · δ^{2q} ≤ M1^{2q} · v^{4q} · (ratio^n)^{p - 2q} · δ^{2q}`
  -- `≤ M1^{2q} · v^{4q} · (B_scale · v²)^{p - 2q} · δ^{2q} = M1^{2q} · B_scale^{p - 2q} · (v^p δ^q)^2`!!
  -- Quadratic branch gives: `1 ≤ M2 · v² · (a₁ a₂)^n · δ²`. Raising to power `q`:
  -- `1 ≤ M2^q · v^{2q} · (a₁ a₂)^{q n} · δ^{2q} ≤ M2^q · v^{2q} · (ratio^n)^{p - q} · δ^{2q}`
  -- `≤ M2^q · v^{2q} · (B_scale · v²)^{p - q} · δ^{2q} = M2^q · B_scale^{p - q} · (v^p δ^q)^2`!!
  -- BOTH branches give `(v^p δ^q)^2 ≥ 1 / (L_const + Q_const)`!
  -- And since `x ≥ 0` and `x² ≥ 1 / D` with `D ≥ 1` implies `x ≥ 1 / D` (because if `x < 1/D ≤ 1`, then `x² < (1/D)² ≤ 1/D`, contradiction!!),
  -- we don't even need a square root `√D`!!
  let D_lin := F.mul (F.pow M1 (2 * q)) (F.pow B_scale (p - 2 * q))
  let D_quad := F.mul (F.pow M2 q) (F.pow B_scale (p - q))
  let D_tot := F.add F.one (F.add D_lin D_quad)
  have hD_lin_pos : F.lt F.zero D_lin := F.mul_pos (F.pow_pos hM1_pos _) (F.pow_pos hB_pos _)
  have hD_quad_pos : F.lt F.zero D_quad := F.mul_pos (F.pow_pos hM2_pos _) (F.pow_pos hB_pos _)
  have hD_sum_pos : F.lt F.zero (F.add D_lin D_quad) := by
    have := F.add_lt_add hD_lin_pos hD_quad_pos; rwa [F.zero_add] at this
  have hD_gt1 : F.lt F.one D_tot := by
    have := F.add_lt_add_left F.one hD_sum_pos; rwa [F.add_zero] at this
  have hD_pos : F.lt F.zero D_tot := F.lt_trans h1_pos hD_gt1
  have hD_nz : D_tot ≠ F.zero := F.ne_zero_of_pos hD_pos
  refine ⟨F.inv D_tot, F.inv_pos hD_pos, ?_⟩
  intro u v hv1
  have hv_pos_nat : 0 < v := by omega
  let vR := F.ofNat v
  have hvR_pos : F.lt F.zero vR := F.ofNat_pos hv_pos_nat
  have hvR_ge1 : F.le F.one vR := by
    have h := F.ofNat_le_ofNat hv1
    change F.le (F.add F.zero F.one) vR at h
    rwa [F.zero_add] at h
  have hvR_int_nz : (v : Int) ≠ 0 := by omega
  let δ := F.abs (F.sub α (F.div (F.ofInt u) vR))
  have hδ_nn : F.le F.zero δ := F.abs_nonneg _
  -- Step 1: Constructively find minimal `n : Nat` such that `2 C² v² ≤ ratio^n`
  let target := F.mul (F.ofNat 2) (F.mul (F.mul S.C S.C) (F.mul vR vR))
  have htarget_pos : F.lt F.zero target :=
    F.mul_pos (F.ofNat_pos (by decide)) (F.mul_pos (F.mul_pos hC_pos hC_pos) (F.mul_pos hvR_pos hvR_pos))
  have hpow_rec : ∀ k : Nat, Nat.rec F.one (fun _ acc => F.mul acc ratio) k = F.pow ratio k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => change F.mul _ ratio = F.mul (F.pow ratio k) ratio; rw [ih]
  obtain ⟨N, hN⟩ := F.archimedean_pow ratio target hratio_gt1
  rw [hpow_rec N] at hN
  have hdec : ∀ k : Nat, F.le target (F.pow ratio k) ∨ ¬ F.le target (F.pow ratio k) := by
    intro k
    rcases F.lt_or_le (F.pow ratio k) target with hlt | hle
    · exact Or.inr (F.not_le_of_lt hlt)
    · exact Or.inl hle
  obtain ⟨n, hn_ge, hn_min⟩ := exists_min_nat_prop (fun k => F.le target (F.pow ratio k)) hdec N hN
  -- Step 2: Prove upper bracket `ratio^n ≤ B_scale · v²` (holds for both `n = 0` and `n ≥ 1`!)
  have hn_upper : F.le (F.pow ratio n) (F.mul B_scale (F.mul vR vR)) := by
    have hB_eq : F.mul B_scale (F.mul vR vR) = F.mul target ratio := by
      unfold B_scale target; ac_rfl
    rw [hB_eq]
    rcases hn_min with rfl | hn_prev
    · -- `n = 0`: `1 ≤ target · ratio` because `1 ≤ 2 · C² · v²` and `1 ≤ ratio`
      have h2_ge1 : F.le F.one (F.ofNat 2) := by
        have := F.ofNat_le_ofNat (show 1 ≤ 2 by decide)
        change F.le (F.add F.zero F.one) (F.ofNat 2) at this
        rwa [F.zero_add] at this
      have hC2_ge1 : F.le F.one (F.mul S.C S.C) := by
        have := F.mul_le_mul S.C_ge_one S.C_ge_one (F.lt_le h1_pos) (F.lt_le hC_pos)
        rwa [F.one_mul] at this
      have hv2_ge1 : F.le F.one (F.mul vR vR) := by
        have := F.mul_le_mul hvR_ge1 hvR_ge1 (F.lt_le h1_pos) (F.lt_le hvR_pos)
        rwa [F.one_mul] at this
      have hCv_ge1 : F.le F.one (F.mul (F.mul S.C S.C) (F.mul vR vR)) := by
        have := F.mul_le_mul hC2_ge1 hv2_ge1 (F.lt_le h1_pos) (F.mul_nonneg (F.lt_le hC_pos) (F.lt_le hC_pos))
        rwa [F.one_mul] at this
      have htarget_ge1 : F.le F.one target := by
        have := F.mul_le_mul h2_ge1 hCv_ge1 (F.lt_le h1_pos) (F.lt_le (F.ofNat_pos (by decide)))
        rwa [F.one_mul] at this
      have hprod := F.mul_le_mul htarget_ge1 hratio_le (F.lt_le h1_pos) (F.lt_le htarget_pos)
      rwa [F.one_mul] at hprod
    · -- `n ≥ 1`: by minimality, `ratio^(n-1) < target`, so `ratio^n = ratio^(n-1) · ratio ≤ target · ratio`
      cases n with
      | zero =>
        exfalso; exact hn_prev hn_ge
      | succ n' =>
        have hprev_lt : F.lt (F.pow ratio n') target := by
          rcases F.lt_or_le (F.pow ratio n') target with hlt | hle
          · exact hlt
          · exact False.elim (hn_prev hle)
        exact F.mul_le_mul_of_nonneg_right (F.lt_le hratio_pos) (F.lt_le hprev_lt)
  -- Step 3: Select `m ∈ {n, n+1}` with nonzero `β_m = u Q_m - v P_m`
  have hsel := select_nonzero_zsqrt2_form (S.P n) (S.Q n) (S.P (n + 1)) (S.Q (n + 1))
    (S.det_ne_zero n) u (v : Int) hvR_int_nz
  -- Uniform deduction for `m` with `n ≤ m ≤ n + 1` and `β_m ≠ 0`
  have hstep : ∀ m : Nat, n ≤ m → m ≤ n + 1 →
      ZSqrt2.sub (ZSqrt2.scale u (S.Q m)) (ZSqrt2.scale (v : Int) (S.P m)) ≠ ZSqrt2.zero →
      F.le (F.inv D_tot) (F.mul (F.pow vR p) (F.pow δ q)) := by
    intro m hnm hmn1 hβnz
    let βm := ZSqrt2.sub (ZSqrt2.scale u (S.Q m)) (ZSqrt2.scale (v : Int) (S.P m))
    have hnorm_m : F.le F.one (F.mul (F.abs (F.emb1 βm)) (F.abs (F.emb2 βm))) :=
      F.emb_norm_ge_one hβnz
    -- Linear form upper bounds at `m`
    let A1m := F.mul S.C (F.pow S.a1 m)
    let E1m := F.mul S.C (F.pow (F.inv S.e1) m)
    let A2m := F.mul S.C (F.pow S.a2 m)
    let B2m := F.mul S.C (F.pow S.b2 m)
    have hA1m_nn : F.le F.zero A1m := F.mul_nonneg (F.lt_le hC_pos) (F.pow_nonneg (F.lt_le ha1_pos) m)
    have hE1m_nn : F.le F.zero E1m := F.mul_nonneg (F.lt_le hC_pos) (F.pow_nonneg (F.lt_le (F.inv_pos he1_pos)) m)
    have hA2m_nn : F.le F.zero A2m := F.mul_nonneg (F.lt_le hC_pos) (F.pow_nonneg (F.lt_le ha2_pos) m)
    have hB2m_nn : F.le F.zero B2m := F.mul_nonneg (F.lt_le hC_pos) (F.pow_nonneg (F.lt_le hb2_pos) m)
    have hb1m : F.le (F.abs (F.emb1 βm)) (F.add (F.mul (F.mul vR A1m) δ) (F.mul vR E1m)) :=
      F.le_trans (F.emb1_linear_form_bound (S.P m) (S.Q m) α u v hv_pos_nat)
        (F.add_le_add
          (F.mul_le_mul_of_nonneg_right hδ_nn (F.mul_le_mul_of_nonneg_left (F.lt_le hvR_pos) (S.Q1_bound m)))
          (F.mul_le_mul_of_nonneg_left (F.lt_le hvR_pos) (S.R1_bound m)))
    have hb2m : F.le (F.abs (F.emb2 βm)) (F.add (F.mul (F.mul vR A2m) δ) (F.mul vR B2m)) :=
      F.le_trans (F.emb2_linear_form_bound (S.P m) (S.Q m) α u v hv_pos_nat)
        (F.add_le_add
          (F.mul_le_mul_of_nonneg_right hδ_nn (F.mul_le_mul_of_nonneg_left (F.lt_le hvR_pos) (S.Q2_bound m)))
          (F.mul_le_mul_of_nonneg_left (F.lt_le hvR_pos) (S.R2_bound m)))
    -- Smallness check: `2 v² E₁m B₂m = target · (b₂/e₁)^m ≤ ratio^n · (b₂/e₁)^m ≤ 1` (since `m ≥ n`!)
    have hsmall_m : F.le (F.mul (F.ofNat 2) (F.mul (F.mul vR vR) (F.mul E1m B2m))) F.one := by
      have hratio_m : F.le target (F.pow ratio m) := by
        have hd : n + (m - n) = m := by omega
        rw [← hd, F.pow_add]
        have h1_le : F.le F.one (F.pow ratio (m - n)) := by
          have := F.pow_le_pow_left (F.lt_le h1_pos) hratio_le (m - n)
          have hone : ∀ k, F.pow F.one k = F.one := by
            intro k; induction k with | zero => rfl | succ k ih => change F.mul _ F.one = F.one; rw [ih, F.one_mul]
          rwa [hone] at this
        have hmul := F.mul_le_mul_of_nonneg_left (F.pow_nonneg (F.lt_le hratio_pos) n) h1_le
        rw [F.mul_one] at hmul
        exact F.le_trans hn_ge hmul
      have hLHS_eq : F.mul (F.ofNat 2) (F.mul (F.mul vR vR) (F.mul E1m B2m))
          = F.mul target (F.pow (F.mul S.b2 (F.inv S.e1)) m) := by
        unfold target E1m B2m; rw [F.mul_pow]; ac_rfl
      have hcancel : F.mul (F.pow ratio m) (F.pow (F.mul S.b2 (F.inv S.e1)) m) = F.one := by
        rw [← F.mul_pow]
        have h1 : F.mul ratio (F.mul S.b2 (F.inv S.e1)) = F.one := by
          unfold ratio div
          have hr : F.mul (F.mul S.e1 (F.inv S.b2)) (F.mul S.b2 (F.inv S.e1))
              = F.mul (F.mul S.e1 (F.inv S.e1)) (F.mul S.b2 (F.inv S.b2)) := by ac_rfl
          rw [hr, F.mul_inv_cancel S.e1 he1_nz, F.mul_inv_cancel S.b2 hb2_nz, F.one_mul]
        rw [h1]
        have hone : ∀ k, F.pow F.one k = F.one := by
          intro k; induction k with | zero => rfl | succ k ih => change F.mul _ F.one = F.one; rw [ih, F.one_mul]
        exact hone m
      rw [hLHS_eq]
      have hinv_nn : F.le F.zero (F.pow (F.mul S.b2 (F.inv S.e1)) m) :=
        F.pow_nonneg (F.mul_nonneg (F.lt_le hb2_pos) (F.lt_le (F.inv_pos he1_pos))) m
      have h := F.mul_le_mul_of_nonneg_right hinv_nn hratio_m
      rwa [hcancel] at h
    -- Apply single-step two-embedding exclusion theorem!
    have hexcl := F.two_embedding_exclude_good_fraction
      (F.abs_nonneg _) (F.abs_nonneg _) hnorm_m hvR_pos hA1m_nn hE1m_nn hA2m_nn hB2m_nn hδ_nn
      hb1m hb2m hsmall_m
    -- Show `1 ≤ D_tot · (v^p δ^q)^2` in BOTH branches!
    let X := F.mul (F.pow vR p) (F.pow δ q)
    have hX_nn : F.le F.zero X := F.mul_nonneg (F.pow_nonneg (F.lt_le hvR_pos) p) (F.pow_nonneg hδ_nn q)
    have hpow_le_succ : ∀ (base : R), F.le F.one base → F.le (F.pow base m) (F.mul (F.pow base n) base) := by
      intro base hbase
      have hb_nn : F.le F.zero base := F.le_trans (F.lt_le h1_pos) hbase
      have hm_le : m = n ∨ m = n + 1 := by omega
      rcases hm_le with hmn_eq | hmn_eq
      · rw [hmn_eq]
        have := F.mul_le_mul_of_nonneg_left (F.pow_nonneg hb_nn n) hbase
        rwa [F.mul_one] at this
      · rw [hmn_eq]; exact F.le_refl _
    have hXsq_ge : F.le F.one (F.mul D_tot (F.mul X X)) := by
      rcases hexcl with hLin | hQuad
      · -- Linear branch: `1 ≤ 4 v² (A₁m B₂m + A₂m E₁m) δ ≤ M1 v² (a₁ b₂)^n δ`
        have hA2E1_le : F.le (F.mul A2m E1m) (F.mul A1m B2m) := by
          unfold A2m E1m A1m B2m
          have h1 : F.mul (F.mul S.C (F.pow S.a2 m)) (F.mul S.C (F.pow (F.inv S.e1) m))
              = F.mul (F.mul S.C S.C) (F.pow (F.mul S.a2 (F.inv S.e1)) m) := by rw [F.mul_pow]; ac_rfl
          have h2 : F.mul (F.mul S.C (F.pow S.a1 m)) (F.mul S.C (F.pow S.b2 m))
              = F.mul (F.mul S.C S.C) (F.pow (F.mul S.a1 S.b2) m) := by rw [F.mul_pow]; ac_rfl
          rw [h1, h2]
          exact F.mul_le_mul_of_nonneg_left (F.mul_nonneg (F.lt_le hC_pos) (F.lt_le hC_pos))
            (F.pow_le_pow_left (F.mul_nonneg (F.lt_le ha2_pos) (F.lt_le (F.inv_pos he1_pos))) ha2_e1_le m)
        have hsum_le : F.le (F.add (F.mul A1m B2m) (F.mul A2m E1m))
            (F.mul (F.ofNat 2) (F.mul A1m B2m)) := by
          have h2 : F.ofNat 2 = F.add F.one F.one := by
            change F.add (F.add F.zero F.one) F.one = F.add F.one F.one; rw [F.zero_add]
          rw [h2, F.add_mul, F.one_mul]
          exact F.add_le_add_left (F.mul A1m B2m) hA2E1_le
        have ha1b2_ge1 : F.le F.one (F.mul S.a1 S.b2) := by
          have := F.mul_le_mul S.a1_ge_one S.b2_ge_one (F.lt_le h1_pos) (F.lt_le ha1_pos)
          rwa [F.one_mul] at this
        have hstep1 : F.le F.one (F.mul M1 (F.mul (F.mul vR vR) (F.mul (F.pow (F.mul S.a1 S.b2) n) δ))) := by
          have hA1B2_eq : F.mul A1m B2m = F.mul (F.mul S.C S.C) (F.pow (F.mul S.a1 S.b2) m) := by
            unfold A1m B2m; rw [F.mul_pow]; ac_rfl
          have hA1B2_le : F.le (F.mul A1m B2m) (F.mul (F.mul (F.mul S.C S.C) (F.mul S.a1 S.b2)) (F.pow (F.mul S.a1 S.b2) n)) := by
            rw [hA1B2_eq]
            have h := F.mul_le_mul_of_nonneg_left (F.mul_nonneg (F.lt_le hC_pos) (F.lt_le hC_pos))
              (hpow_le_succ (F.mul S.a1 S.b2) ha1b2_ge1)
            rwa [F.mul_comm (F.pow (F.mul S.a1 S.b2) n) (F.mul S.a1 S.b2), ← F.mul_assoc] at h
          have h4_le := F.le_trans hLin
            (F.mul_le_mul_of_nonneg_left (F.lt_le (F.ofNat_pos (by decide)))
              (F.mul_le_mul_of_nonneg_left (F.mul_nonneg (F.lt_le hvR_pos) (F.lt_le hvR_pos))
                (F.mul_le_mul_of_nonneg_right hδ_nn
                  (F.le_trans hsum_le (F.mul_le_mul_of_nonneg_left (F.lt_le (F.ofNat_pos (by decide))) hA1B2_le)))))
          have h8 : F.mul (F.ofNat 4) (F.ofNat 2) = F.ofNat 8 := (F.ofNat_mul 4 2).symm
          have hrearr :
              F.mul (F.ofNat 4) (F.mul (F.mul vR vR) (F.mul (F.mul (F.ofNat 2)
                (F.mul (F.mul (F.mul S.C S.C) (F.mul S.a1 S.b2)) (F.pow (F.mul S.a1 S.b2) n))) δ))
              = F.mul M1 (F.mul (F.mul vR vR) (F.mul (F.pow (F.mul S.a1 S.b2) n) δ)) := by
            unfold M1; rw [← h8]; ac_rfl
          rwa [hrearr] at h4_le
        -- Raise `hstep1` to power `2q`!
        have hpow_2q := F.pow_le_pow_left (F.lt_le h1_pos) hstep1 (2 * q)
        have hone_2q : F.pow F.one (2 * q) = F.one := by
          have hone : ∀ k, F.pow F.one k = F.one := by
            intro k; induction k with | zero => rfl | succ k ih => change F.mul _ F.one = F.one; rw [ih, F.one_mul]
          exact hone (2 * q)
        rw [hone_2q, F.mul_pow M1 _, F.mul_pow (F.mul vR vR) _,
            F.mul_pow (F.pow (F.mul S.a1 S.b2) n) δ,
            ← F.pow_mul (F.mul S.a1 S.b2) n (2 * q), Nat.mul_comm n (2 * q),
            F.pow_mul (F.mul S.a1 S.b2) (2 * q) n] at hpow_2q
        -- Apply `(a1 b2)^{2q} ≤ ratio^{p - 2q}` and `ratio^n ≤ B_scale v²`
        have hbase_le : F.le (F.pow (F.pow (F.mul S.a1 S.b2) (2 * q)) n)
            (F.pow (F.mul B_scale (F.mul vR vR)) (p - 2 * q)) := by
          have h1 := F.pow_le_pow_left (F.pow_nonneg (F.mul_nonneg (F.lt_le ha1_pos) (F.lt_le hb2_pos)) _) h_lin_exp n
          change F.le (F.pow (F.pow (F.mul S.a1 S.b2) (2 * q)) n) (F.pow (F.pow ratio (p - 2 * q)) n) at h1
          rw [← F.pow_mul ratio (p - 2 * q) n, Nat.mul_comm (p - 2 * q) n, F.pow_mul ratio n (p - 2 * q)] at h1
          exact F.le_trans h1 (F.pow_le_pow_left (F.pow_nonneg (F.lt_le hratio_pos) n) hn_upper (p - 2 * q))
        have hDlin_le : F.le F.one (F.mul D_lin (F.mul X X)) := by
          have hsub := F.le_trans hpow_2q
            (F.mul_le_mul_of_nonneg_left (F.pow_nonneg (F.lt_le hM1_pos) _)
              (F.mul_le_mul_of_nonneg_left (F.pow_nonneg (F.mul_nonneg (F.lt_le hvR_pos) (F.lt_le hvR_pos)) _)
                (F.mul_le_mul_of_nonneg_right (F.pow_nonneg hδ_nn _) hbase_le)))
          have heq_RHS :
              F.mul (F.pow M1 (2 * q))
                (F.mul (F.pow (F.mul vR vR) (2 * q))
                  (F.mul (F.pow (F.mul B_scale (F.mul vR vR)) (p - 2 * q)) (F.pow δ (2 * q))))
              = F.mul D_lin (F.mul X X) := by
            unfold D_lin X
            rw [F.mul_pow B_scale (F.mul vR vR) (p - 2 * q)]
            have hv_comb : F.mul (F.pow (F.mul vR vR) (2 * q)) (F.pow (F.mul vR vR) (p - 2 * q))
                = F.mul (F.pow vR p) (F.pow vR p) := by
              rw [← F.pow_add]
              have hsum : 2 * q + (p - 2 * q) = p := by omega
              rw [hsum, F.mul_pow]
            have hδ_comb : F.pow δ (2 * q) = F.mul (F.pow δ q) (F.pow δ q) := by
              have h2q : 2 * q = q + q := by omega
              rw [h2q, F.pow_add]
            have hXX : F.mul (F.mul (F.pow vR p) (F.pow δ q)) (F.mul (F.pow vR p) (F.pow δ q))
                = F.mul (F.mul (F.pow vR p) (F.pow vR p)) (F.mul (F.pow δ q) (F.pow δ q)) := by
              rw [F.mul_assoc, ← F.mul_assoc (F.pow δ q) (F.pow vR p),
                  F.mul_comm (F.pow δ q) (F.pow vR p), F.mul_assoc (F.pow vR p) (F.pow δ q),
                  ← F.mul_assoc]
            rw [hXX, ← hv_comb, ← hδ_comb]
            -- Align `M1^{2q} * (vv^{2q} * ((B^{p-2q} * vv^{p-2q}) * δ^{2q}))`
            -- with `(M1^{2q} * B^{p-2q}) * ((vv^{2q} * vv^{p-2q}) * δ^{2q})`
            rw [F.mul_assoc (F.pow B_scale (p - 2 * q)),
                ← F.mul_assoc (F.pow (F.mul vR vR) (2 * q)) (F.pow B_scale (p - 2 * q)),
                F.mul_comm (F.pow (F.mul vR vR) (2 * q)) (F.pow B_scale (p - 2 * q)),
                F.mul_assoc (F.pow B_scale (p - 2 * q)),
                ← F.mul_assoc (F.pow M1 (2 * q)) (F.pow B_scale (p - 2 * q)),
                ← F.mul_assoc (F.pow (F.mul vR vR) (2 * q))]
          rwa [heq_RHS] at hsub
        have hDtot_ge : F.le D_lin D_tot := by
          unfold D_tot
          have h1 := F.add_le_add_left D_lin (F.lt_le hD_quad_pos)
          rw [F.add_zero] at h1
          have h2 := F.add_le_add_right (F.add D_lin D_quad) (F.lt_le h1_pos)
          rw [F.zero_add] at h2
          exact F.le_trans h1 h2
        exact F.le_trans hDlin_le (F.mul_le_mul_of_nonneg_right (F.mul_nonneg hX_nn hX_nn) hDtot_ge)
      · -- Quadratic branch: `1 ≤ 4 v² A₁m A₂m δ² ≤ M2 v² (a₁ a₂)^n δ²`
        have ha1a2_ge1 : F.le F.one (F.mul S.a1 S.a2) := by
          have := F.mul_le_mul S.a1_ge_one S.a2_ge_one (F.lt_le h1_pos) (F.lt_le ha1_pos)
          rwa [F.one_mul] at this
        have hA1A2_eq : F.mul A1m A2m = F.mul (F.mul S.C S.C) (F.pow (F.mul S.a1 S.a2) m) := by
          unfold A1m A2m; rw [F.mul_pow]; ac_rfl
        have hA1A2_le : F.le (F.mul A1m A2m) (F.mul (F.mul (F.mul S.C S.C) (F.mul S.a1 S.a2)) (F.pow (F.mul S.a1 S.a2) n)) := by
          rw [hA1A2_eq]
          have h := F.mul_le_mul_of_nonneg_left (F.mul_nonneg (F.lt_le hC_pos) (F.lt_le hC_pos))
            (hpow_le_succ (F.mul S.a1 S.a2) ha1a2_ge1)
          rwa [F.mul_comm (F.pow (F.mul S.a1 S.a2) n) (F.mul S.a1 S.a2), ← F.mul_assoc] at h
        have hstep2 : F.le F.one (F.mul M2 (F.mul (F.mul vR vR) (F.mul (F.pow (F.mul S.a1 S.a2) n) (F.mul δ δ)))) := by
          have h4_le := F.le_trans hQuad
            (F.mul_le_mul_of_nonneg_left (F.lt_le (F.ofNat_pos (by decide)))
              (F.mul_le_mul_of_nonneg_left (F.mul_nonneg (F.lt_le hvR_pos) (F.lt_le hvR_pos))
                (F.mul_le_mul_of_nonneg_right (F.mul_nonneg hδ_nn hδ_nn) hA1A2_le)))
          have hrearr2 :
              F.mul (F.ofNat 4) (F.mul (F.mul vR vR) (F.mul (F.mul (F.mul (F.mul S.C S.C) (F.mul S.a1 S.a2))
                (F.pow (F.mul S.a1 S.a2) n)) (F.mul δ δ)))
              = F.mul M2 (F.mul (F.mul vR vR) (F.mul (F.pow (F.mul S.a1 S.a2) n) (F.mul δ δ))) := by
            unfold M2; ac_rfl
          rwa [hrearr2] at h4_le
        have hpow_q := F.pow_le_pow_left (F.lt_le h1_pos) hstep2 q
        have hone_q : F.pow F.one q = F.one := by
          have hone : ∀ k, F.pow F.one k = F.one := by
            intro k; induction k with | zero => rfl | succ k ih => change F.mul _ F.one = F.one; rw [ih, F.one_mul]
          exact hone q
        rw [hone_q, F.mul_pow M2 _, F.mul_pow (F.mul vR vR) _,
            F.mul_pow (F.pow (F.mul S.a1 S.a2) n) (F.mul δ δ),
            ← F.pow_mul (F.mul S.a1 S.a2) n q, Nat.mul_comm n q,
            F.pow_mul (F.mul S.a1 S.a2) q n] at hpow_q
        have hbase_le : F.le (F.pow (F.pow (F.mul S.a1 S.a2) q) n)
            (F.pow (F.mul B_scale (F.mul vR vR)) (p - q)) := by
          have h1 := F.pow_le_pow_left (F.pow_nonneg (F.mul_nonneg (F.lt_le ha1_pos) (F.lt_le ha2_pos)) _) h_quad_exp n
          change F.le (F.pow (F.pow (F.mul S.a1 S.a2) q) n) (F.pow (F.pow ratio (p - q)) n) at h1
          rw [← F.pow_mul ratio (p - q) n, Nat.mul_comm (p - q) n, F.pow_mul ratio n (p - q)] at h1
          exact F.le_trans h1 (F.pow_le_pow_left (F.pow_nonneg (F.lt_le hratio_pos) n) hn_upper (p - q))
        have hDquad_le : F.le F.one (F.mul D_quad (F.mul X X)) := by
          have hsub := F.le_trans hpow_q
            (F.mul_le_mul_of_nonneg_left (F.pow_nonneg (F.lt_le hM2_pos) _)
              (F.mul_le_mul_of_nonneg_left (F.pow_nonneg (F.mul_nonneg (F.lt_le hvR_pos) (F.lt_le hvR_pos)) _)
                (F.mul_le_mul_of_nonneg_right (F.pow_nonneg (F.mul_nonneg hδ_nn hδ_nn) _) hbase_le)))
          have heq_RHS :
              F.mul (F.pow M2 q)
                (F.mul (F.pow (F.mul vR vR) q)
                  (F.mul (F.pow (F.mul B_scale (F.mul vR vR)) (p - q)) (F.pow (F.mul δ δ) q)))
              = F.mul D_quad (F.mul X X) := by
            unfold D_quad X
            rw [F.mul_pow B_scale (F.mul vR vR) (p - q)]
            have hv_comb : F.mul (F.pow (F.mul vR vR) q) (F.pow (F.mul vR vR) (p - q))
                = F.mul (F.pow vR p) (F.pow vR p) := by
              rw [← F.pow_add]
              have hsum : q + (p - q) = p := by omega
              rw [hsum, F.mul_pow]
            have hδ_comb : F.pow (F.mul δ δ) q = F.mul (F.pow δ q) (F.pow δ q) := F.mul_pow δ δ q
            have hXX : F.mul (F.mul (F.pow vR p) (F.pow δ q)) (F.mul (F.pow vR p) (F.pow δ q))
                = F.mul (F.mul (F.pow vR p) (F.pow vR p)) (F.mul (F.pow δ q) (F.pow δ q)) := by
              rw [F.mul_assoc, ← F.mul_assoc (F.pow δ q) (F.pow vR p),
                  F.mul_comm (F.pow δ q) (F.pow vR p), F.mul_assoc (F.pow vR p) (F.pow δ q),
                  ← F.mul_assoc]
            rw [hXX, ← hv_comb, ← hδ_comb]
            rw [F.mul_assoc (F.pow B_scale (p - q)),
                ← F.mul_assoc (F.pow (F.mul vR vR) q) (F.pow B_scale (p - q)),
                F.mul_comm (F.pow (F.mul vR vR) q) (F.pow B_scale (p - q)),
                F.mul_assoc (F.pow B_scale (p - q)),
                ← F.mul_assoc (F.pow M2 q) (F.pow B_scale (p - q)),
                ← F.mul_assoc (F.pow (F.mul vR vR) q)]
          rwa [heq_RHS] at hsub
        have hDtot_ge : F.le D_quad D_tot := by
          unfold D_tot
          have h1 := F.add_le_add_right D_quad (F.lt_le hD_lin_pos)
          rw [F.zero_add] at h1
          have h2 := F.add_le_add_right (F.add D_lin D_quad) (F.lt_le h1_pos)
          rw [F.zero_add] at h2
          exact F.le_trans h1 h2
        exact F.le_trans hDquad_le (F.mul_le_mul_of_nonneg_right (F.mul_nonneg hX_nn hX_nn) hDtot_ge)
    -- Final step without square root: since `D_tot > 1`, `X ≥ 0`, and `1 ≤ D_tot X²`, we have `inv D_tot ≤ X`!
    rcases F.lt_or_le X (F.inv D_tot) with hlt | hge
    · exfalso
      have hX_lt1 : F.lt X F.one := by
        have hinv_lt1 : F.lt (F.inv D_tot) F.one := by
          have h := F.mul_lt_mul_of_pos_right (F.inv_pos hD_pos) hD_gt1
          rwa [F.one_mul, F.mul_inv_cancel D_tot hD_nz] at h
        exact F.lt_trans hlt hinv_lt1
      have hDX_lt1 : F.lt (F.mul D_tot X) F.one := by
        have h := F.mul_lt_mul_of_pos_left hD_pos hlt
        rwa [F.mul_inv_cancel D_tot hD_nz] at h
      have hDX2_lt1 : F.lt (F.mul D_tot (F.mul X X)) F.one := by
        rw [← F.mul_assoc]
        have h1 : F.le (F.mul (F.mul D_tot X) X) (F.mul F.one X) :=
          F.mul_le_mul_of_nonneg_right hX_nn (F.lt_le hDX_lt1)
        rw [F.one_mul] at h1
        exact F.lt_of_le_of_lt h1 hX_lt1
      exact F.not_le_of_lt hDX2_lt1 hXsq_ge
    · exact hge
  rcases hsel with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact hstep n (Nat.le_refl n) (Nat.le_succ n) h0
  · exact hstep (n + 1) (Nat.le_succ n) (Nat.le_refl (n + 1)) h1

/-! ## 6. Möbius Reciprocal Transfer to `CS(-4) = 1 / (2 α)` -/

/-- Transfers an irrationality measure lower bound `K₀ ≤ v^p |α - u/v|^q` directly to
    `CS(-4) = 1 / (2 α)` (for `α > 0`):
    for every `u : Int` and `v : Nat` with `v ≥ 1`:
      - if `u ≤ 0`, then `|1/(2α) - u/v| ≥ 1/(2α)` immediately;
      - if `u ≥ 1` and `|1/(2α) - u/v| < 1/(4α)`, then `u/v < 3/(4α)` so `2 u ≤ (3/(2α)) v`,
        and `|1/(2α) - u/v| = (u / (2 α v)) · |2 α - v/u| = (u / (α v)) · |α - v / (2 u)|`,
        transferring `K₀ ≤ (2u)^p |α - v/(2u)|^q` directly to `K₁ ≤ v^p |1/(2α) - u/v|^q`! -/
theorem mobius_cs4_transfer {R : Type} (F : OrderedFieldModel R) {α K0 : R}
    (hα : F.lt F.zero α) (hK0 : F.lt F.zero K0)
    (p q : Nat) (_hpq : q ≤ p)
    (hα_bound : ∀ (u : Int) (v : Nat), 1 ≤ v →
      F.le K0 (F.mul (F.pow (F.ofNat v) p)
        (F.pow (F.abs (F.sub α (F.div (F.ofInt u) (F.ofNat v)))) q))) :
    let cs4 := F.div F.one (F.mul (F.ofNat 2) α)
    ∃ K1 : R, F.lt F.zero K1 ∧
      ∀ (u : Int) (v : Nat), 1 ≤ v →
        F.le K1 (F.mul (F.pow (F.ofNat v) p)
          (F.pow (F.abs (F.sub cs4 (F.div (F.ofInt u) (F.ofNat v)))) q)) := by
  intro cs4
  have h1_pos : F.lt F.zero F.one := F.zero_lt_one
  have h2_pos : F.lt F.zero (F.ofNat 2) := F.ofNat_pos (by decide)
  have h3_pos : F.lt F.zero (F.ofNat 3) := F.ofNat_pos (by decide)
  have h4_pos : F.lt F.zero (F.ofNat 4) := F.ofNat_pos (by decide)
  have h2α_pos : F.lt F.zero (F.mul (F.ofNat 2) α) := F.mul_pos h2_pos hα
  have h2α_nz : F.mul (F.ofNat 2) α ≠ F.zero := F.ne_zero_of_pos h2α_pos
  have h4α_pos : F.lt F.zero (F.mul (F.ofNat 4) α) := F.mul_pos h4_pos hα
  have h4α_nz : F.mul (F.ofNat 4) α ≠ F.zero := F.ne_zero_of_pos h4α_pos
  have hcs4_pos : F.lt F.zero cs4 := F.mul_pos h1_pos (F.inv_pos h2α_pos)
  let thresh := F.div F.one (F.mul (F.ofNat 4) α)
  have hthresh_pos : F.lt F.zero thresh := F.mul_pos h1_pos (F.inv_pos h4α_pos)
  -- For `|cs4 - u/v| ≥ thresh`, `v^p |cs4 - u/v|^q ≥ 1^p · thresh^q = thresh^q`.
  -- For `|cs4 - u/v| < thresh`, we get `u/v ∈ (1/(4α), 3/(4α))`, so `u ≥ 1`, `2u < (3/(2α)) v`,
  -- and `|cs4 - u/v| = (u / (α v)) |α - v/(2u)| ≥ (1 / (4 α²)) |α - v/(2u)|`.
  -- Hence `v^p |cs4 - u/v|^q ≥ ((2α/3)^p · (1/(4α²))^q) · ((2u)^p |α - v/(2u)|^q) ≥ K_near`!
  let K_far := F.pow thresh q
  let c_v := F.div (F.mul (F.ofNat 2) α) (F.ofNat 3)
  let c_d := F.div F.one (F.mul (F.ofNat 4) (F.mul α α))
  let K_near := F.mul (F.mul (F.pow c_v p) (F.pow c_d q)) K0
  have hKfar_pos : F.lt F.zero K_far := F.pow_pos hthresh_pos q
  have hc_v_pos : F.lt F.zero c_v := F.mul_pos h2α_pos (F.inv_pos h3_pos)
  have hc_d_pos : F.lt F.zero c_d := F.mul_pos h1_pos (F.inv_pos (F.mul_pos h4_pos (F.mul_pos hα hα)))
  have hKnear_pos : F.lt F.zero K_near :=
    F.mul_pos (F.mul_pos (F.pow_pos hc_v_pos p) (F.pow_pos hc_d_pos q)) hK0
  -- Choose `K1 = inv (inv K_far + inv K_near) > 0`, which is `≤ K_far` and `≤ K_near` without `min`!
  let invSum := F.add (F.inv K_far) (F.inv K_near)
  have hinvFar_pos : F.lt F.zero (F.inv K_far) := F.inv_pos hKfar_pos
  have hinvNear_pos : F.lt F.zero (F.inv K_near) := F.inv_pos hKnear_pos
  have hinvSum_pos : F.lt F.zero invSum := by
    have := F.add_lt_add hinvFar_pos hinvNear_pos; rwa [F.zero_add] at this
  let K1 := F.inv invSum
  have hK1_pos : F.lt F.zero K1 := F.inv_pos hinvSum_pos
  have hK1_le_far : F.le K1 K_far := by
    have hge : F.le (F.inv K_far) invSum := by
      have := F.add_le_add_left (F.inv K_far) (F.lt_le hinvNear_pos)
      rwa [F.add_zero] at this
    have hmul := F.mul_le_mul_of_nonneg_left (F.lt_le hK1_pos)
      (F.mul_le_mul_of_nonneg_left (F.lt_le hKfar_pos) hge)
    rw [F.mul_inv_cancel K_far (F.ne_zero_of_pos hKfar_pos), F.mul_one,
        ← F.mul_assoc K1 K_far invSum, F.mul_comm K1 K_far, F.mul_assoc K_far K1 invSum,
        F.mul_comm K1 invSum, F.mul_inv_cancel invSum (F.ne_zero_of_pos hinvSum_pos), F.mul_one] at hmul
    exact hmul
  have hK1_le_near : F.le K1 K_near := by
    have hge : F.le (F.inv K_near) invSum := by
      have := F.add_le_add_right (F.inv K_near) (F.lt_le hinvFar_pos)
      rwa [F.zero_add] at this
    have hmul := F.mul_le_mul_of_nonneg_left (F.lt_le hK1_pos)
      (F.mul_le_mul_of_nonneg_left (F.lt_le hKnear_pos) hge)
    rw [F.mul_inv_cancel K_near (F.ne_zero_of_pos hKnear_pos), F.mul_one,
        ← F.mul_assoc K1 K_near invSum, F.mul_comm K1 K_near, F.mul_assoc K_near K1 invSum,
        F.mul_comm K1 invSum, F.mul_inv_cancel invSum (F.ne_zero_of_pos hinvSum_pos), F.mul_one] at hmul
    exact hmul
  refine ⟨K1, hK1_pos, ?_⟩
  intro u v hv1
  let vR := F.ofNat v
  have hvR_pos : F.lt F.zero vR := F.ofNat_pos (by omega)
  have hvR_nz : vR ≠ F.zero := F.ne_zero_of_pos hvR_pos
  have hvR_ge1 : F.le F.one vR := by
    have h := F.ofNat_le_ofNat hv1
    change F.le (F.add F.zero F.one) vR at h; rwa [F.zero_add] at h
  let Δ := F.abs (F.sub cs4 (F.div (F.ofInt u) vR))
  rcases F.lt_or_le Δ thresh with hnear | hfar
  · -- Near case: `|cs4 - u/v| < 1/(4α)`
    have h_abs_le : ∀ x y : R, F.le (F.abs x) y → F.le (F.neg y) x ∧ F.le x y := by
      intro x y hxy
      rcases F.le_total F.zero x with hnn | hnp
      · rw [F.abs_of_nonneg hnn] at hxy
        have hny : F.le (F.neg y) F.zero := by
          have := F.add_le_add_right (F.neg y) (F.le_trans hnn hxy)
          rwa [F.zero_add, F.add_neg_self] at this
        exact ⟨F.le_trans hny hnn, hxy⟩
      · have hnx : F.le F.zero (F.neg x) := by
          have := F.add_le_add_right (F.neg x) hnp
          rwa [F.add_neg_self, F.zero_add] at this
        rw [← F.abs_neg, F.abs_of_nonneg hnx] at hxy
        have hx_ge : F.le (F.neg y) x := by
          have h1 := F.add_le_add_right (F.add (F.neg y) x) hxy
          have hL : F.add (F.neg x) (F.add (F.neg y) x) = F.neg y := by
            have hr : F.add (F.neg x) (F.add (F.neg y) x) = F.add (F.add (F.neg x) x) (F.neg y) := by ac_rfl
            rw [hr, F.neg_add_self, F.zero_add]
          have hR : F.add y (F.add (F.neg y) x) = x := by
            rw [← F.add_assoc, F.add_neg_self, F.zero_add]
          rwa [hL, hR] at h1
        have hy_nn : F.le F.zero y := F.le_trans hnx hxy
        exact ⟨hx_ge, F.le_trans hnp hy_nn⟩
    have ⟨hlo_diff, hhi_diff⟩ := h_abs_le _ _ (F.lt_le hnear)
    -- `cs4 = 2 * thresh`
    have hcs4_2t : cs4 = F.mul (F.ofNat 2) thresh := by
      unfold cs4 thresh div
      rw [F.one_mul, F.one_mul]
      have h4_eq : F.ofNat 4 = F.mul (F.ofNat 2) (F.ofNat 2) := F.ofNat_mul 2 2
      have h4α_eq : F.mul (F.ofNat 4) α = F.mul (F.ofNat 2) (F.mul (F.ofNat 2) α) := by
        rw [h4_eq, F.mul_assoc]
      have hmul_eq : F.mul (F.mul (F.ofNat 2) α) (F.mul (F.ofNat 2) (F.inv (F.mul (F.ofNat 4) α))) = F.one := by
        have hr : F.mul (F.mul (F.ofNat 2) α) (F.mul (F.ofNat 2) (F.inv (F.mul (F.ofNat 4) α)))
            = F.mul (F.mul (F.ofNat 2) (F.mul (F.ofNat 2) α)) (F.inv (F.mul (F.ofNat 4) α)) := by ac_rfl
        rw [hr, ← h4α_eq, F.mul_inv_cancel _ h4α_nz]
      have hinv := congrArg (F.mul (F.inv (F.mul (F.ofNat 2) α))) hmul_eq
      rw [← F.mul_assoc, F.mul_comm (F.inv _) (F.mul (F.ofNat 2) α),
          F.mul_inv_cancel _ h2α_nz, F.one_mul, F.mul_one] at hinv
      exact hinv.symm
    -- Deduce `thresh ≤ u/v ≤ 3 * thresh`
    have huv_ge : F.le thresh (F.div (F.ofInt u) vR) := by
      have h1 := F.add_le_add_right (F.div (F.ofInt u) vR) hhi_diff
      unfold sub at h1
      rw [F.add_assoc, F.neg_add_self, F.add_zero] at h1
      have h2 := F.add_le_add_left (F.neg thresh) h1
      rw [hcs4_2t] at h2
      have h2t : F.add (F.neg thresh) (F.mul (F.ofNat 2) thresh) = thresh := by
        have h2e : F.ofNat 2 = F.add F.one F.one := by
          change F.add (F.add F.zero F.one) F.one = F.add F.one F.one; rw [F.zero_add]
        rw [h2e, F.add_mul, F.one_mul, ← F.add_assoc, F.neg_add_self, F.zero_add]
      rw [h2t, ← F.add_assoc, F.neg_add_self, F.zero_add] at h2
      exact h2
    have huv_le : F.le (F.div (F.ofInt u) vR) (F.mul (F.ofNat 3) thresh) := by
      have h1 := F.add_le_add_right (F.add (F.div (F.ofInt u) vR) thresh) hlo_diff
      unfold sub at h1
      rw [← F.add_assoc (F.neg thresh) (F.div (F.ofInt u) vR) thresh,
          F.add_comm (F.neg thresh) (F.div (F.ofInt u) vR),
          F.add_assoc (F.div (F.ofInt u) vR) (F.neg thresh) thresh,
          F.neg_add_self, F.add_zero,
          F.add_assoc cs4, ← F.add_assoc (F.neg (F.div (F.ofInt u) vR)) (F.div (F.ofInt u) vR),
          F.neg_add_self, F.zero_add, hcs4_2t] at h1
      have h3t : F.add (F.mul (F.ofNat 2) thresh) thresh = F.mul (F.ofNat 3) thresh := by
        have h3e : F.ofNat 3 = F.add (F.ofNat 2) F.one := rfl
        rw [h3e, F.add_mul, F.one_mul]
      rwa [h3t] at h1
    -- From `0 < thresh ≤ u/v`, deduce `0 < u`, so `u = (uNat : Int)` with `1 ≤ uNat`!
    have huR_pos : F.lt F.zero (F.ofInt u) := by
      have h := F.mul_lt_mul_of_pos_right hvR_pos (F.lt_of_lt_of_le hthresh_pos huv_ge)
      unfold div at h
      rw [F.zero_mul, F.mul_assoc, F.mul_comm (F.inv vR) vR, F.mul_inv_cancel vR hvR_nz, F.mul_one] at h
      exact h
    have hu_nat_ex : ∃ uNat : Nat, 1 ≤ uNat ∧ u = (uNat : Int) := by
      cases u with
      | ofNat k =>
        cases k with
        | zero => exfalso; exact F.not_le_of_lt huR_pos (F.le_refl F.zero)
        | succ k' => exact ⟨k' + 1, by omega, rfl⟩
      | negSucc k =>
        exfalso
        have hneg : F.le (F.neg (F.ofNat (k + 1))) F.zero := by
          have := F.add_le_add_right (F.neg (F.ofNat (k + 1))) (F.ofNat_nonneg (k + 1))
          rwa [F.zero_add, F.add_neg_self] at this
        exact F.not_le_of_lt huR_pos hneg
    obtain ⟨uNat, hu1, rfl⟩ := hu_nat_ex
    let twoU := 2 * uNat
    have htwoU1 : 1 ≤ twoU := by omega
    have htwoUR_pos : F.lt F.zero (F.ofNat twoU) := F.ofNat_pos (by omega)
    have htwoUR_nz : F.ofNat twoU ≠ F.zero := F.ne_zero_of_pos htwoUR_pos
    have huR_eq : F.ofInt (uNat : Int) = F.ofNat uNat := rfl
    have htwoUR_eq : F.ofNat twoU = F.mul (F.ofNat 2) (F.ofNat uNat) := F.ofNat_mul 2 uNat
    -- Bound 1: `c_v · (2u) ≤ v` (from `u/v ≤ 3/(4α)`)
    have hcv_le : F.le (F.mul c_v (F.ofNat twoU)) vR := by
      have h1 := F.mul_le_mul_of_nonneg_right (F.lt_le hvR_pos) huv_le
      unfold div at h1
      rw [F.mul_assoc, F.mul_comm (F.inv vR) vR, F.mul_inv_cancel vR hvR_nz, F.mul_one, huR_eq] at h1
      -- `uNat ≤ (3/(4α)) v` => `2 uNat · (2α/3) ≤ v`
      have h2 := F.mul_le_mul_of_nonneg_left (F.lt_le (F.mul_pos hc_v_pos h2_pos)) h1
      have hLHS : F.mul (F.mul c_v (F.ofNat 2)) (F.ofNat uNat) = F.mul c_v (F.ofNat twoU) := by
        rw [htwoUR_eq, F.mul_assoc]
      have hRHS : F.mul (F.mul c_v (F.ofNat 2)) (F.mul (F.mul (F.ofNat 3) thresh) vR) = vR := by
        unfold c_v thresh div
        have h3_nz : F.ofNat 3 ≠ F.zero := F.ne_zero_of_pos h3_pos
        have h4_eq : F.ofNat 4 = F.mul (F.ofNat 2) (F.ofNat 2) := F.ofNat_mul 2 2
        have h4α_eq : F.mul (F.ofNat 4) α = F.mul (F.ofNat 2) (F.mul (F.ofNat 2) α) := by
          rw [h4_eq, F.mul_assoc]
        rw [F.one_mul]
        have hprod1 : F.mul (F.mul (F.mul (F.mul (F.ofNat 2) α) (F.inv (F.ofNat 3))) (F.ofNat 2))
            (F.mul (F.ofNat 3) (F.inv (F.mul (F.ofNat 4) α))) = F.one := by
          rw [F.mul_assoc (F.mul (F.ofNat 2) α) (F.inv (F.ofNat 3)) (F.ofNat 2),
              F.mul_comm (F.inv (F.ofNat 3)) (F.ofNat 2),
              ← F.mul_assoc (F.mul (F.ofNat 2) α) (F.ofNat 2) (F.inv (F.ofNat 3)),
              F.mul_comm (F.mul (F.ofNat 2) α) (F.ofNat 2), ← h4α_eq,
              F.mul_assoc (F.mul (F.ofNat 4) α) (F.inv (F.ofNat 3)),
              ← F.mul_assoc (F.inv (F.ofNat 3)) (F.ofNat 3),
              F.mul_comm (F.inv (F.ofNat 3)) (F.ofNat 3),
              F.mul_inv_cancel _ h3_nz, F.one_mul, F.mul_inv_cancel _ h4α_nz]
        rw [← F.mul_assoc, hprod1, F.one_mul]
      rw [hLHS, hRHS] at h2
      exact h2
    -- Bound 2: `c_d · |α - v/(2u)| ≤ Δ`
    -- Exact algebraic identity: `cs4 - u/v = -(u / (α v)) * (α - v / (2u))`!
    have hα_nz : α ≠ F.zero := F.ne_zero_of_pos hα
    have hαv_nz : F.mul α vR ≠ F.zero := F.ne_zero_of_pos (F.mul_pos hα hvR_pos)
    have h2_nz : F.ofNat 2 ≠ F.zero := F.ne_zero_of_pos h2_pos
    have h4_nz : F.ofNat 4 ≠ F.zero := F.ne_zero_of_pos h4_pos
    have huR_pos_nat : F.lt F.zero (F.ofNat uNat) := F.ofNat_pos (by omega)
    have hu_nz : F.ofNat uNat ≠ F.zero := F.ne_zero_of_pos huR_pos_nat
    have hinv_mul : ∀ x y : R, x ≠ F.zero → y ≠ F.zero → F.inv (F.mul x y) = F.mul (F.inv x) (F.inv y) := by
      intro x y hx hy
      have hxy : F.mul x y ≠ F.zero := by
        intro h0
        have := congrArg (F.mul (F.inv x)) h0
        rw [F.mul_zero, ← F.mul_assoc, F.mul_comm (F.inv x) x, F.mul_inv_cancel x hx, F.one_mul] at this
        exact hy this
      have h1 : F.mul (F.mul x y) (F.mul (F.inv x) (F.inv y)) = F.one := by
        have hr : F.mul (F.mul x y) (F.mul (F.inv x) (F.inv y))
            = F.mul (F.mul x (F.inv x)) (F.mul y (F.inv y)) := by ac_rfl
        rw [hr, F.mul_inv_cancel x hx, F.mul_inv_cancel y hy, F.one_mul]
      have h2 := congrArg (F.mul (F.inv (F.mul x y))) h1
      rw [F.mul_one, ← F.mul_assoc, F.mul_comm (F.inv (F.mul x y)) (F.mul x y),
          F.mul_inv_cancel (F.mul x y) hxy, F.one_mul] at h2
      exact h2.symm
    have hdiff_id :
        F.sub cs4 (F.div (F.ofInt (uNat : Int)) vR)
        = F.neg (F.mul (F.div (F.ofNat uNat) (F.mul α vR))
            (F.sub α (F.div (F.ofInt (v : Int)) (F.ofNat twoU)))) := by
      have hv_eq : F.ofInt (v : Int) = vR := rfl
      rw [huR_eq, hv_eq, F.mul_sub]
      have ht1 : F.mul (F.div (F.ofNat uNat) (F.mul α vR)) α = F.div (F.ofNat uNat) vR := by
        unfold div
        rw [hinv_mul α vR hα_nz hvR_nz]
        have hr : F.mul (F.mul (F.ofNat uNat) (F.mul (F.inv α) (F.inv vR))) α
            = F.mul (F.mul α (F.inv α)) (F.mul (F.ofNat uNat) (F.inv vR)) := by ac_rfl
        rw [hr, F.mul_inv_cancel α hα_nz, F.one_mul]
      have ht2 : F.mul (F.div (F.ofNat uNat) (F.mul α vR)) (F.div vR (F.ofNat twoU)) = cs4 := by
        unfold cs4 div
        rw [htwoUR_eq, hinv_mul α vR hα_nz hvR_nz, hinv_mul (F.ofNat 2) (F.ofNat uNat) h2_nz hu_nz,
            hinv_mul (F.ofNat 2) α h2_nz hα_nz, F.one_mul]
        have hr : F.mul (F.mul (F.ofNat uNat) (F.mul (F.inv α) (F.inv vR)))
                (F.mul vR (F.mul (F.inv (F.ofNat 2)) (F.inv (F.ofNat uNat))))
            = F.mul (F.mul (F.ofNat uNat) (F.inv (F.ofNat uNat)))
                (F.mul (F.mul vR (F.inv vR)) (F.mul (F.inv (F.ofNat 2)) (F.inv α))) := by ac_rfl
        rw [hr, F.mul_inv_cancel _ hu_nz, F.mul_inv_cancel vR hvR_nz, F.one_mul, F.one_mul]
      rw [ht1, ht2]
      unfold sub
      rw [F.neg_add, F.neg_neg, F.add_comm]
    -- Deduce `c_d ≤ u / (α v)` (from `1/(4α) ≤ u/v`, multiplying by `1/α`)
    have hcd_le : F.le c_d (F.div (F.ofNat uNat) (F.mul α vR)) := by
      have h1 := F.mul_le_mul_of_nonneg_left (F.lt_le (F.inv_pos hα)) huv_ge
      have hLHS : F.mul (F.inv α) thresh = c_d := by
        unfold thresh c_d div
        rw [F.one_mul, F.one_mul, hinv_mul (F.ofNat 4) α h4_nz hα_nz,
            hinv_mul (F.ofNat 4) (F.mul α α) h4_nz (F.ne_zero_of_pos (F.mul_pos hα hα)),
            hinv_mul α α hα_nz hα_nz, ← F.mul_assoc, F.mul_comm (F.inv α) (F.inv (F.ofNat 4)),
            F.mul_assoc]
      have hRHS : F.mul (F.inv α) (F.div (F.ofInt (uNat : Int)) vR) = F.div (F.ofNat uNat) (F.mul α vR) := by
        unfold div
        rw [huR_eq, hinv_mul α vR hα_nz hvR_nz, ← F.mul_assoc, F.mul_comm (F.inv α) (F.ofNat uNat), F.mul_assoc]
      rwa [hLHS, hRHS] at h1
    -- Take absolute values in `hdiff_id`: `Δ = (u / (α v)) * |α - v / (2u)| ≥ c_d * |α - v / (2u)|`
    let δ' := F.abs (F.sub α (F.div (F.ofInt (v : Int)) (F.ofNat twoU)))
    have hΔ_ge : F.le (F.mul c_d δ') Δ := by
      have hcoef_pos : F.lt F.zero (F.div (F.ofNat uNat) (F.mul α vR)) :=
        F.mul_pos huR_pos_nat (F.inv_pos (F.mul_pos hα hvR_pos))
      have hΔ_eq : Δ = F.mul (F.div (F.ofNat uNat) (F.mul α vR)) δ' := by
        unfold Δ δ'
        rw [hdiff_id, F.abs_neg, F.abs_mul, F.abs_of_nonneg (F.lt_le hcoef_pos)]
      rw [hΔ_eq]
      exact F.mul_le_mul_of_nonneg_right (F.abs_nonneg _) hcd_le
    -- Combine `c_v · (2u) ≤ v`, `c_d · δ' ≤ Δ`, and `K0 ≤ (2u)^p · δ'^q`!
    have hvp_ge : F.le (F.mul (F.pow c_v p) (F.pow (F.ofNat twoU) p)) (F.pow vR p) := by
      rw [← F.mul_pow]
      exact F.pow_le_pow_left (F.mul_nonneg (F.lt_le hc_v_pos) (F.lt_le htwoUR_pos)) hcv_le p
    have hΔq_ge : F.le (F.mul (F.pow c_d q) (F.pow δ' q)) (F.pow Δ q) := by
      rw [← F.mul_pow]
      exact F.pow_le_pow_left (F.mul_nonneg (F.lt_le hc_d_pos) (F.abs_nonneg _)) hΔ_ge q
    have hprod_ge := F.mul_le_mul hvp_ge hΔq_ge
      (F.mul_nonneg (F.pow_nonneg (F.lt_le hc_d_pos) q) (F.pow_nonneg (F.abs_nonneg _) q))
      (F.pow_nonneg (F.lt_le hvR_pos) p)
    have hKnear_le : F.le K_near (F.mul (F.mul (F.pow c_v p) (F.pow (F.ofNat twoU) p))
        (F.mul (F.pow c_d q) (F.pow δ' q))) := by
      have hα_inst := hα_bound (v : Int) twoU htwoU1
      have hmul := F.mul_le_mul_of_nonneg_left
        (F.mul_nonneg (F.pow_nonneg (F.lt_le hc_v_pos) p) (F.pow_nonneg (F.lt_le hc_d_pos) q)) hα_inst
      have hrearr :
          F.mul (F.mul (F.pow c_v p) (F.pow c_d q)) (F.mul (F.pow (F.ofNat twoU) p) (F.pow δ' q))
          = F.mul (F.mul (F.pow c_v p) (F.pow (F.ofNat twoU) p)) (F.mul (F.pow c_d q) (F.pow δ' q)) := by
        rw [F.mul_assoc, ← F.mul_assoc (F.pow c_d q) (F.pow (F.ofNat twoU) p),
            F.mul_comm (F.pow c_d q) (F.pow (F.ofNat twoU) p),
            F.mul_assoc (F.pow (F.ofNat twoU) p) (F.pow c_d q), ← F.mul_assoc]
      rwa [hrearr] at hmul
    exact F.le_trans hK1_le_near (F.le_trans hKnear_le hprod_ge)
  · -- Far case: `thresh ≤ Δ`, so `K1 ≤ K_far = thresh^q ≤ 1^p · Δ^q ≤ v^p · Δ^q`
    have hvp_ge1 : F.le F.one (F.pow vR p) := by
      have h := F.pow_le_pow_left (F.lt_le h1_pos) hvR_ge1 p
      have hone : ∀ k, F.pow F.one k = F.one := by
        intro k; induction k with | zero => rfl | succ k ih => change F.mul _ F.one = F.one; rw [ih, F.one_mul]
      rwa [hone] at h
    have hΔq_ge : F.le K_far (F.pow Δ q) := F.pow_le_pow_left (F.lt_le hthresh_pos) hfar q
    have hprod := F.mul_le_mul hvp_ge1 hΔq_ge (F.lt_le hKfar_pos) (F.pow_nonneg (F.lt_le hvR_pos) p)
    rw [F.one_mul] at hprod
    exact F.le_trans hK1_le_far hprod

end OrderedFieldModel

end CS4Measure
