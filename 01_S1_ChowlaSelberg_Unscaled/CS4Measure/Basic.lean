/-! Exact rational and quadratic arithmetic for the discriminant -64 calculation. -/

namespace CS4Measure

/-! ## 1. Exact Rationals `QPair` -/

/-- Exact rational number `num / den` with strictly positive denominator. -/
structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace QPair

def zero : QPair := ⟨0, 1, by decide⟩
def one : QPair := ⟨1, 1, by decide⟩
def ofInt (n : Int) : QPair := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : QPair := ⟨(n : Int), 1, by decide⟩

def equiv (x y : QPair) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

instance (x y : QPair) : Decidable (equiv x y) := by
  unfold equiv; infer_instance

def le (x y : QPair) : Prop :=
  x.num * (y.den : Int) ≤ y.num * (x.den : Int)

instance (x y : QPair) : Decidable (le x y) := by
  unfold le; infer_instance

def lt (x y : QPair) : Prop :=
  x.num * (y.den : Int) < y.num * (x.den : Int)

instance (x y : QPair) : Decidable (lt x y) := by
  unfold lt; infer_instance

def neg (x : QPair) : QPair :=
  ⟨-x.num, x.den, x.den_pos⟩

def add (x y : QPair) : QPair :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den,
    Nat.mul_pos x.den_pos y.den_pos⟩

def sub (x y : QPair) : QPair :=
  add x (neg y)

def mul (x y : QPair) : QPair :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def scale (k : Int) (x : QPair) : QPair :=
  ⟨k * x.num, x.den, x.den_pos⟩

def pow (x : QPair) : Nat → QPair
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Exact reciprocal of a strictly positive `QPair`. -/
def invPos (x : QPair) (hx : 0 < x.num) : QPair :=
  ⟨(x.den : Int), x.num.toNat, by omega⟩

/-- Exact division by a strictly positive `QPair`. -/
def divPos (x y : QPair) (hy : 0 < y.num) : QPair :=
  mul x (invPos y hy)

theorem den_int_pos (x : QPair) : (0 : Int) < (x.den : Int) := by
  have := x.den_pos; omega

theorem den_int_ne_zero (x : QPair) : (x.den : Int) ≠ 0 := by
  have := x.den_pos; omega

theorem equiv_refl (x : QPair) : equiv x x := rfl

theorem equiv_symm {x y : QPair} (h : equiv x y) : equiv y x := h.symm

theorem equiv_trans {x y z : QPair} (h1 : equiv x y) (h2 : equiv y z) : equiv x z := by
  unfold equiv at *
  have hy : (y.den : Int) ≠ 0 := den_int_ne_zero y
  have hmul : (x.num * (z.den : Int)) * (y.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by
    calc (x.num * (z.den : Int)) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by rw [Int.mul_right_comm]
      _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
      _ = (y.num * (z.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
      _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
      _ = (z.num * (x.den : Int)) * (y.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hy hmul

theorem le_refl (x : QPair) : le x x := Int.le_refl _

theorem le_trans {x y z : QPair} (h1 : le x y) (h2 : le y z) : le x z := by
  unfold le at *
  have hy : (0 : Int) < (y.den : Int) := den_int_pos y
  have hx : (0 : Int) < (x.den : Int) := den_int_pos x
  have hz : (0 : Int) < (z.den : Int) := den_int_pos z
  have m1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have m2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have m12 : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
    have e1 : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) :=
      Int.mul_right_comm _ _ _
    have e2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) :=
      Int.mul_right_comm _ _ _
    have e3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.le_of_mul_le_mul_right m12 hy

theorem lt_of_le_of_lt {x y z : QPair} (h1 : le x y) (h2 : lt y z) : lt x z := by
  unfold le lt at *
  have hy : (0 : Int) < (y.den : Int) := den_int_pos y
  have hx : (0 : Int) < (x.den : Int) := den_int_pos x
  have hz : (0 : Int) < (z.den : Int) := den_int_pos z
  have m1 : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have m2 : y.num * (z.den : Int) * (x.den : Int) < z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hx
  have m12 : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    have e1 : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) :=
      Int.mul_right_comm _ _ _
    have e2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) :=
      Int.mul_right_comm _ _ _
    have e3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right m12 (Int.le_of_lt hy)

theorem lt_of_lt_of_le {x y z : QPair} (h1 : lt x y) (h2 : le y z) : lt x z := by
  unfold le lt at *
  have hy : (0 : Int) < (y.den : Int) := den_int_pos y
  have hx : (0 : Int) < (x.den : Int) := den_int_pos x
  have hz : (0 : Int) < (z.den : Int) := den_int_pos z
  have m1 : x.num * (y.den : Int) * (z.den : Int) < y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hz
  have m2 : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have m12 : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    have e1 : x.num * (z.den : Int) * (y.den : Int) = x.num * (y.den : Int) * (z.den : Int) :=
      Int.mul_right_comm _ _ _
    have e2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) :=
      Int.mul_right_comm _ _ _
    have e3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) :=
      Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right m12 (Int.le_of_lt hy)

end QPair

/-! ## 2. Number-Theoretic Irrationality of `√2` (Infinite Descent) -/

/-- Classical Euclid / infinite-descent proof that `a² = 2 b²` has no nontrivial
    solution in `ℕ`. -/
theorem nat_sq_eq_two_mul_sq : ∀ a b : Nat, a * a = 2 * (b * b) → a = 0 ∧ b = 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha
      have hb0 : b * b = 0 := by omega
      have hb : b = 0 := by
        cases b with
        | zero => rfl
        | succ b' =>
          have : (b' + 1) * (b' + 1) > 0 := Nat.mul_pos (Nat.succ_pos b') (Nat.succ_pos b')
          omega
      exact ⟨rfl, hb⟩
    · exfalso
      have ha_even : a % 2 = 0 := by
        have hsq : (a * a) % 2 = ((a % 2) * (a % 2)) % 2 := Nat.mul_mod a a 2
        have hrhs : (2 * (b * b)) % 2 = 0 := Nat.mul_mod_right 2 (b * b)
        have hmod : (a * a) % 2 = (2 * (b * b)) % 2 := congrArg (· % 2) h
        rw [hsq, hrhs] at hmod
        have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
        match hm : a % 2 with
        | 0 => rfl
        | 1 => rw [hm] at hmod; omega
        | _ + 2 => omega
      let a' := a / 2
      have ha_eq : a = 2 * a' := by omega
      have h1 : 4 * (a' * a') = 2 * (b * b) := by
        have : (2 * a') * (2 * a') = 4 * (a' * a') := by
          rw [Nat.mul_assoc, Nat.mul_left_comm a' 2 a', ← Nat.mul_assoc]
        rw [← this, ← ha_eq]; exact h
      have h2 : b * b = 2 * (a' * a') := by omega
      have hb_even : b % 2 = 0 := by
        have hsq : (b * b) % 2 = ((b % 2) * (b % 2)) % 2 := Nat.mul_mod b b 2
        have hrhs : (2 * (a' * a')) % 2 = 0 := Nat.mul_mod_right 2 (a' * a')
        have hmod : (b * b) % 2 = (2 * (a' * a')) % 2 := congrArg (· % 2) h2
        rw [hsq, hrhs] at hmod
        have hlt : b % 2 < 2 := Nat.mod_lt b (by decide)
        match hm : b % 2 with
        | 0 => rfl
        | 1 => rw [hm] at hmod; omega
        | _ + 2 => omega
      let b' := b / 2
      have hb_eq : b = 2 * b' := by omega
      have h3 : 4 * (b' * b') = 2 * (a' * a') := by
        have : (2 * b') * (2 * b') = 4 * (b' * b') := by
          rw [Nat.mul_assoc, Nat.mul_left_comm b' 2 b', ← Nat.mul_assoc]
        rw [← this, ← hb_eq]; exact h2
      have h4 : a' * a' = 2 * (b' * b') := by omega
      have ha'_lt : a' < a := by omega
      have ⟨ha'0, _⟩ := ih a' ha'_lt b' h4
      omega

/-- Integer version: `a² = 2 b²` implies `a = 0 ∧ b = 0`. -/
theorem int_sq_eq_two_mul_sq (a b : Int) (h : a * a = 2 * (b * b)) : a = 0 ∧ b = 0 := by
  have ha_nat : (a.natAbs : Int) * (a.natAbs : Int) = a * a := Int.natAbs_mul_self
  have hb_nat : (b.natAbs : Int) * (b.natAbs : Int) = b * b := Int.natAbs_mul_self
  have hnat_int : ((a.natAbs * a.natAbs : Nat) : Int) = ((2 * (b.natAbs * b.natAbs) : Nat) : Int) := by
    simp only [Int.ofNat_mul, ha_nat, hb_nat]; exact h
  have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := Int.ofNat.inj hnat_int
  have ⟨h1, h2⟩ := nat_sq_eq_two_mul_sq a.natAbs b.natAbs hnat
  exact ⟨Int.natAbs_eq_zero.mp h1, Int.natAbs_eq_zero.mp h2⟩

/-- Core norm lower bound in `ℤ[√2]`: every nonzero `a + b√2 ∈ ℤ[√2]` satisfies
    `|a² - 2b²| ≥ 1`. -/
theorem zSqrt2_norm_ge_one (a b : Int) (hne : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ (a * a - 2 * (b * b)).natAbs := by
  have hnz : a * a - 2 * (b * b) ≠ 0 := by
    intro h0
    have heq : a * a = 2 * (b * b) := by omega
    have ⟨ha, hb⟩ := int_sq_eq_two_mul_sq a b heq
    rcases hne with h1 | h2
    · exact h1 ha
    · exact h2 hb
  have habs_nz : (a * a - 2 * (b * b)).natAbs ≠ 0 := fun h => hnz (Int.natAbs_eq_zero.mp h)
  omega

/-- Coprime divisibility in `ℕ` (self-contained using `Nat.gcd_mul_left`). -/
theorem nat_coprime_dvd_of_dvd_mul_left {a b c : Nat} (hcop : Nat.gcd a b = 1) (hdvd : b ∣ a * c) :
    b ∣ c := by
  have h1 : b ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd hdvd ⟨c, rfl⟩
  have h2 : Nat.gcd (a * c) (b * c) = Nat.gcd a b * c := Nat.gcd_mul_right a c b
  rw [h2, hcop, Nat.one_mul] at h1
  exact h1

/-! ## 3. The Ring of Integers `ℤ[√2]` -/

/-- Exact element `a + b√2 ∈ ℤ[√2]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩

def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def scale (k : Int) (x : ZSqrt2) : ZSqrt2 := ⟨k * x.a, k * x.b⟩
def sigma (x : ZSqrt2) : ZSqrt2 := ⟨x.a, -x.b⟩
def norm (x : ZSqrt2) : Int := x.a * x.a - 2 * (x.b * x.b)

@[ext]
theorem ext {x y : ZSqrt2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

theorem norm_mul (x y : ZSqrt2) : norm (mul x y) = norm x * norm y := by
  unfold norm mul
  dsimp only
  let P := x.a * x.a * (y.a * y.a)
  let Q := x.a * x.b * y.a * y.b
  let R := x.b * x.b * (y.b * y.b)
  let S := x.a * x.a * (y.b * y.b)
  let T := x.b * x.b * (y.a * y.a)
  have h1 : (x.a * y.a + 2 * x.b * y.b) * (x.a * y.a + 2 * x.b * y.b) = P + 4 * Q + 4 * R := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : x.a * y.a * (x.a * y.a) = P := by unfold P; ac_rfl
    have e2 : x.a * y.a * (2 * x.b * y.b) = 2 * Q := by unfold Q; ac_rfl
    have e3 : 2 * x.b * y.b * (x.a * y.a) = 2 * Q := by unfold Q; ac_rfl
    have e4 : 2 * x.b * y.b * (2 * x.b * y.b) = 4 * R := by
      unfold R
      have : 2 * x.b * y.b * (2 * x.b * y.b) = (2 * 2) * (x.b * x.b * (y.b * y.b)) := by ac_rfl
      simpa using this
    omega
  have h2 : (x.a * y.b + x.b * y.a) * (x.a * y.b + x.b * y.a) = S + 2 * Q + T := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : x.a * y.b * (x.a * y.b) = S := by unfold S; ac_rfl
    have e2 : x.a * y.b * (x.b * y.a) = Q := by unfold Q; ac_rfl
    have e3 : x.b * y.a * (x.a * y.b) = Q := by unfold Q; ac_rfl
    have e4 : x.b * y.a * (x.b * y.a) = T := by unfold T; ac_rfl
    omega
  have h3 : (x.a * x.a - 2 * (x.b * x.b)) * (y.a * y.a - 2 * (y.b * y.b)) = P - 2 * S - 2 * T + 4 * R := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : x.a * x.a * (y.a * y.a) = P := rfl
    have e2 : x.a * x.a * (2 * (y.b * y.b)) = 2 * S := by unfold S; ac_rfl
    have e3 : 2 * (x.b * x.b) * (y.a * y.a) = 2 * T := by unfold T; ac_rfl
    have e4 : 2 * (x.b * x.b) * (2 * (y.b * y.b)) = 4 * R := by
      unfold R
      have : 2 * (x.b * x.b) * (2 * (y.b * y.b)) = (2 * 2) * (x.b * x.b * (y.b * y.b)) := by ac_rfl
      simpa using this
    omega
  omega

theorem norm_ge_one_of_ne_zero {x : ZSqrt2} (hx : x ≠ zero) : 1 ≤ (norm x).natAbs := by
  apply zSqrt2_norm_ge_one
  by_cases ha : x.a = 0
  · right
    intro hb
    apply hx
    exact ext ha hb
  · left; exact ha

theorem norm_ne_zero_of_ne_zero {x : ZSqrt2} (hx : x ≠ zero) : norm x ≠ 0 := by
  have h1 := norm_ge_one_of_ne_zero hx
  intro h0
  rw [h0] at h1
  omega

theorem mul_eq_zero_iff (x y : ZSqrt2) : mul x y = zero ↔ x = zero ∨ y = zero := by
  constructor
  · intro h
    by_cases hx : x = zero
    · exact Or.inl hx
    · by_cases hy : y = zero
      · exact Or.inr hy
      · exfalso
        have hnx := norm_ne_zero_of_ne_zero hx
        have hny := norm_ne_zero_of_ne_zero hy
        have hn0 : norm (mul x y) = 0 := by rw [h]; rfl
        rw [norm_mul] at hn0
        rcases Int.mul_eq_zero.mp hn0 with h1 | h2
        · exact hnx h1
        · exact hny h2
  · intro h
    rcases h with rfl | rfl <;> unfold mul zero <;> simp

theorem scale_eq_mul_ofInt (k : Int) (x : ZSqrt2) : scale k x = mul (ofInt k) x := by
  unfold scale mul ofInt
  apply ext <;> simp

theorem scale_eq_zero_iff (k : Int) (x : ZSqrt2) : scale k x = zero ↔ k = 0 ∨ x = zero := by
  rw [scale_eq_mul_ofInt, mul_eq_zero_iff]
  constructor
  · rintro (h | h)
    · left
      have := congrArg ZSqrt2.a h
      simpa [ofInt, zero] using this
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem mul_comm (x y : ZSqrt2) : mul x y = mul y x := by
  unfold mul
  apply ext
  · dsimp only
    have e1 : x.a * y.a = y.a * x.a := by ac_rfl
    have e2 : 2 * x.b * y.b = 2 * y.b * x.b := by ac_rfl
    omega
  · dsimp only
    have e1 : x.a * y.b = y.b * x.a := by ac_rfl
    have e2 : x.b * y.a = y.a * x.b := by ac_rfl
    omega

theorem mul_add (x y z : ZSqrt2) : mul x (add y z) = add (mul x y) (mul x z) := by
  unfold mul add
  apply ext <;> dsimp only <;> simp only [Int.mul_add, Int.add_mul] <;> omega

theorem mul_sub (x y z : ZSqrt2) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  unfold mul sub
  apply ext <;> dsimp only <;> simp only [Int.mul_sub, Int.sub_mul] <;> omega

theorem sub_mul (x y z : ZSqrt2) : mul (sub x y) z = sub (mul x z) (mul y z) := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem mul_assoc (x y z : ZSqrt2) : mul (mul x y) z = mul x (mul y z) := by
  unfold mul
  apply ext
  · dsimp only; simp only [Int.add_mul, Int.mul_add]
    have e1 : x.a * y.a * z.a = x.a * (y.a * z.a) := by ac_rfl
    have e2 : 2 * x.b * y.b * z.a = 2 * x.b * (y.b * z.a) := by ac_rfl
    have e3 : 2 * (x.a * y.b) * z.b = x.a * (2 * y.b * z.b) := by ac_rfl
    have e4 : 2 * (x.b * y.a) * z.b = 2 * x.b * (y.a * z.b) := by ac_rfl
    omega
  · dsimp only; simp only [Int.add_mul, Int.mul_add]
    have e1 : x.a * y.a * z.b = x.a * (y.a * z.b) := by ac_rfl
    have e2 : 2 * x.b * y.b * z.b = x.b * (2 * y.b * z.b) := by ac_rfl
    have e3 : x.a * y.b * z.a = x.a * (y.b * z.a) := by ac_rfl
    have e4 : x.b * y.a * z.a = x.b * (y.a * z.a) := by ac_rfl
    omega

theorem mul_scale_right (x y : ZSqrt2) (k : Int) :
    mul x (scale k y) = scale k (mul x y) := by
  rw [scale_eq_mul_ofInt, scale_eq_mul_ofInt, ← mul_assoc, mul_comm x (ofInt k), mul_assoc]

theorem sub_eq_zero_iff (x y : ZSqrt2) : sub x y = zero ↔ x = y := by
  constructor
  · intro h
    have ha := congrArg ZSqrt2.a h
    have hb := congrArg ZSqrt2.b h
    unfold sub zero at ha hb
    dsimp only at ha hb
    exact ext (by omega) (by omega)
  · intro h; subst h; unfold sub zero; apply ext <;> simp

end ZSqrt2

/-! ## 4. Exact Field `ℚ(√2)` (`QSqrt2`) -/

/-- Exact element `(a + b√2) / den ∈ ℚ(√2)` with strictly positive denominator. -/
structure QSqrt2 where
  a : Int
  b : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace QSqrt2

def zero : QSqrt2 := ⟨0, 0, 1, by decide⟩
def one : QSqrt2 := ⟨1, 0, 1, by decide⟩
def ofInt (n : Int) : QSqrt2 := ⟨n, 0, 1, by decide⟩
def ofZSqrt2 (z : ZSqrt2) : QSqrt2 := ⟨z.a, z.b, 1, by decide⟩
def ofQPair (r : QPair) : QSqrt2 := ⟨r.num, 0, r.den, r.den_pos⟩
def ofFrac (num : Int) (den : Nat) (h : 0 < den) : QSqrt2 := ⟨num, 0, den, h⟩
def sqrt2 : QSqrt2 := ⟨0, 1, 1, by decide⟩

def equiv (x y : QSqrt2) : Prop :=
  x.a * (y.den : Int) = y.a * (x.den : Int) ∧ x.b * (y.den : Int) = y.b * (x.den : Int)

instance (x y : QSqrt2) : Decidable (equiv x y) := by
  unfold equiv; infer_instance

def neg (x : QSqrt2) : QSqrt2 :=
  ⟨-x.a, -x.b, x.den, x.den_pos⟩

def add (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a * (y.den : Int) + y.a * (x.den : Int),
   x.b * (y.den : Int) + y.b * (x.den : Int),
   x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def sub (x y : QSqrt2) : QSqrt2 :=
  add x (neg y)

def mul (x y : QSqrt2) : QSqrt2 :=
  ⟨x.a * y.a + 2 * x.b * y.b,
   x.a * y.b + x.b * y.a,
   x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def scale (k : Int) (x : QSqrt2) : QSqrt2 :=
  ⟨k * x.a, k * x.b, x.den, x.den_pos⟩

def pow (x : QSqrt2) : Nat → QSqrt2
  | 0 => one
  | n + 1 => mul (pow x n) x

/-- Galois conjugation `σ(a + b√2) = a - b√2`. -/
def sigma (x : QSqrt2) : QSqrt2 :=
  ⟨x.a, -x.b, x.den, x.den_pos⟩

/-- Field norm `N(x) = (a² - 2b²) / den² ∈ ℚ`. -/
def norm (x : QSqrt2) : QPair :=
  ⟨x.a * x.a - 2 * (x.b * x.b), x.den * x.den, Nat.mul_pos x.den_pos x.den_pos⟩

theorem den_int_ne_zero (x : QSqrt2) : (x.den : Int) ≠ 0 := by
  have := x.den_pos; omega

theorem equiv_refl (x : QSqrt2) : equiv x x := ⟨rfl, rfl⟩

theorem equiv_symm {x y : QSqrt2} (h : equiv x y) : equiv y x := ⟨h.1.symm, h.2.symm⟩

theorem equiv_trans {x y z : QSqrt2} (h1 : equiv x y) (h2 : equiv y z) : equiv x z := by
  have hy : (y.den : Int) ≠ 0 := den_int_ne_zero y
  constructor
  · have hmul : (x.a * (z.den : Int)) * (y.den : Int) = (z.a * (x.den : Int)) * (y.den : Int) := by
      calc (x.a * (z.den : Int)) * (y.den : Int)
          = (x.a * (y.den : Int)) * (z.den : Int) := by rw [Int.mul_right_comm]
        _ = (y.a * (x.den : Int)) * (z.den : Int) := by rw [h1.1]
        _ = (y.a * (z.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
        _ = (z.a * (y.den : Int)) * (x.den : Int) := by rw [h2.1]
        _ = (z.a * (x.den : Int)) * (y.den : Int) := by rw [Int.mul_right_comm]
    exact Int.eq_of_mul_eq_mul_right hy hmul
  · have hmul : (x.b * (z.den : Int)) * (y.den : Int) = (z.b * (x.den : Int)) * (y.den : Int) := by
      calc (x.b * (z.den : Int)) * (y.den : Int)
          = (x.b * (y.den : Int)) * (z.den : Int) := by rw [Int.mul_right_comm]
        _ = (y.b * (x.den : Int)) * (z.den : Int) := by rw [h1.2]
        _ = (y.b * (z.den : Int)) * (x.den : Int) := by rw [Int.mul_right_comm]
        _ = (z.b * (y.den : Int)) * (x.den : Int) := by rw [h2.2]
        _ = (z.b * (x.den : Int)) * (y.den : Int) := by rw [Int.mul_right_comm]
    exact Int.eq_of_mul_eq_mul_right hy hmul

theorem equiv_zero_iff (x : QSqrt2) : equiv x zero ↔ x.a = 0 ∧ x.b = 0 := by
  unfold equiv zero
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]

theorem equiv_neg {x y : QSqrt2} (h : equiv x y) : equiv (neg x) (neg y) := by
  unfold equiv neg at *
  exact ⟨by rw [Int.neg_mul, Int.neg_mul, h.1], by rw [Int.neg_mul, Int.neg_mul, h.2]⟩

theorem equiv_add {x1 x2 y1 y2 : QSqrt2} (hx : equiv x1 x2) (hy : equiv y1 y2) :
    equiv (add x1 y1) (add x2 y2) := by
  unfold equiv add at *
  simp only [Int.ofNat_mul, Int.add_mul]
  constructor
  · have t1 : x1.a * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int))
        = x2.a * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
      calc x1.a * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int))
          = (x1.a * (x2.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by ac_rfl
        _ = (x2.a * (x1.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by rw [hx.1]
        _ = x2.a * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by ac_rfl
    have t2 : y1.a * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int))
        = y2.a * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
      calc y1.a * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int))
          = (y1.a * (y2.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by ac_rfl
        _ = (y2.a * (y1.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by rw [hy.1]
        _ = y2.a * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by ac_rfl
    omega
  · have t1 : x1.b * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int))
        = x2.b * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
      calc x1.b * (y1.den : Int) * ((x2.den : Int) * (y2.den : Int))
          = (x1.b * (x2.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by ac_rfl
        _ = (x2.b * (x1.den : Int)) * ((y1.den : Int) * (y2.den : Int)) := by rw [hx.2]
        _ = x2.b * (y2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by ac_rfl
    have t2 : y1.b * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int))
        = y2.b * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by
      calc y1.b * (x1.den : Int) * ((x2.den : Int) * (y2.den : Int))
          = (y1.b * (y2.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by ac_rfl
        _ = (y2.b * (y1.den : Int)) * ((x1.den : Int) * (x2.den : Int)) := by rw [hy.2]
        _ = y2.b * (x2.den : Int) * ((x1.den : Int) * (y1.den : Int)) := by ac_rfl
    omega

theorem equiv_sub {x1 x2 y1 y2 : QSqrt2} (hx : equiv x1 x2) (hy : equiv y1 y2) :
    equiv (sub x1 y1) (sub x2 y2) :=
  equiv_add hx (equiv_neg hy)

theorem equiv_mul {x1 x2 y1 y2 : QSqrt2} (hx : equiv x1 x2) (hy : equiv y1 y2) :
    equiv (mul x1 y1) (mul x2 y2) := by
  unfold equiv mul at *
  simp only [Int.ofNat_mul, Int.add_mul]
  have cross : ∀ (p1 p2 q1 q2 : Int),
      p1 * (x2.den : Int) = p2 * (x1.den : Int) →
      q1 * (y2.den : Int) = q2 * (y1.den : Int) →
      p1 * q1 * ((x2.den : Int) * (y2.den : Int)) = p2 * q2 * ((x1.den : Int) * (y1.den : Int)) := by
    intro p1 p2 q1 q2 hp hq
    calc p1 * q1 * ((x2.den : Int) * (y2.den : Int))
        = (p1 * (x2.den : Int)) * (q1 * (y2.den : Int)) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm q1 (x2.den : Int)]
      _ = (p2 * (x1.den : Int)) * (q2 * (y1.den : Int)) := by rw [hp, hq]
      _ = p2 * q2 * ((x1.den : Int) * (y1.den : Int)) := by
          simp only [Int.mul_assoc]; rw [Int.mul_left_comm (x1.den : Int) q2]
  constructor
  · have t1 := cross x1.a x2.a y1.a y2.a hx.1 hy.1
    have t2 := cross x1.b x2.b y1.b y2.b hx.2 hy.2
    have t2' : 2 * x1.b * y1.b * ((x2.den : Int) * (y2.den : Int))
        = 2 * x2.b * y2.b * ((x1.den : Int) * (y1.den : Int)) := by
      have hL : 2 * x1.b * y1.b * ((x2.den : Int) * (y2.den : Int))
          = 2 * (x1.b * y1.b * ((x2.den : Int) * (y2.den : Int))) := by simp only [Int.mul_assoc]
      have hR : 2 * x2.b * y2.b * ((x1.den : Int) * (y1.den : Int))
          = 2 * (x2.b * y2.b * ((x1.den : Int) * (y1.den : Int))) := by simp only [Int.mul_assoc]
      rw [hL, hR, t2]
    omega
  · have t1 := cross x1.a x2.a y1.b y2.b hx.1 hy.2
    have t2 := cross x1.b x2.b y1.a y2.a hx.2 hy.1
    omega

theorem add_comm (x y : QSqrt2) : equiv (add x y) (add y x) := by
  unfold equiv add
  simp only [Int.ofNat_mul]
  exact ⟨by rw [Int.add_comm, Int.mul_comm (y.den : Int) (x.den : Int)],
         by rw [Int.add_comm, Int.mul_comm (y.den : Int) (x.den : Int)]⟩

theorem add_assoc (x y z : QSqrt2) : equiv (add (add x y) z) (add x (add y z)) := by
  unfold equiv add
  simp only [Int.ofNat_mul, Int.add_mul, Int.mul_add]
  have hL : ((x.den : Int) * (y.den : Int)) * (z.den : Int)
      = (x.den : Int) * ((y.den : Int) * (z.den : Int)) := Int.mul_assoc _ _ _
  rw [hL]
  constructor
  · have e1 : x.a * (y.den : Int) * (z.den : Int) = x.a * ((y.den : Int) * (z.den : Int)) := Int.mul_assoc _ _ _
    have e2 : y.a * (x.den : Int) * (z.den : Int) = y.a * (z.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
    have e3 : z.a * ((x.den : Int) * (y.den : Int)) = z.a * (y.den : Int) * (x.den : Int) := by
      rw [Int.mul_comm (x.den : Int) (y.den : Int), Int.mul_assoc]
    rw [e1, e2, e3, Int.add_assoc]
  · have e1 : x.b * (y.den : Int) * (z.den : Int) = x.b * ((y.den : Int) * (z.den : Int)) := Int.mul_assoc _ _ _
    have e2 : y.b * (x.den : Int) * (z.den : Int) = y.b * (z.den : Int) * (x.den : Int) := Int.mul_right_comm _ _ _
    have e3 : z.b * ((x.den : Int) * (y.den : Int)) = z.b * (y.den : Int) * (x.den : Int) := by
      rw [Int.mul_comm (x.den : Int) (y.den : Int), Int.mul_assoc]
    rw [e1, e2, e3, Int.add_assoc]

theorem zero_add (x : QSqrt2) : equiv (add zero x) x := by
  unfold equiv add zero
  simp only [Int.ofNat_one, Int.ofNat_mul, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul, and_self]

theorem add_zero (x : QSqrt2) : equiv (add x zero) x :=
  equiv_trans (add_comm x zero) (zero_add x)

theorem add_neg_self (x : QSqrt2) : equiv (add x (neg x)) zero := by
  unfold equiv add neg zero
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  exact ⟨by omega, by omega⟩

theorem neg_neg (x : QSqrt2) : equiv (neg (neg x)) x := by
  unfold equiv neg
  simp only [Int.neg_neg, and_self]

theorem mul_comm (x y : QSqrt2) : equiv (mul x y) (mul y x) := by
  unfold equiv mul
  simp only [Int.ofNat_mul]
  have hd : (y.den : Int) * (x.den : Int) = (x.den : Int) * (y.den : Int) := Int.mul_comm _ _
  rw [hd]
  constructor
  · have e1 : x.a * y.a = y.a * x.a := Int.mul_comm _ _
    have e2 : 2 * x.b * y.b = 2 * y.b * x.b := by
      rw [Int.mul_assoc, Int.mul_comm x.b y.b, ← Int.mul_assoc]
    rw [e1, e2]
  · have e1 : x.a * y.b = y.b * x.a := Int.mul_comm _ _
    have e2 : x.b * y.a = y.a * x.b := Int.mul_comm _ _
    rw [e1, e2, Int.add_comm]

theorem mul_assoc (x y z : QSqrt2) : equiv (mul (mul x y) z) (mul x (mul y z)) := by
  unfold equiv mul
  simp only [Int.ofNat_mul]
  have hd : ((x.den : Int) * (y.den : Int)) * (z.den : Int)
      = (x.den : Int) * ((y.den : Int) * (z.den : Int)) := Int.mul_assoc _ _ _
  rw [hd]
  have hz1 := congrArg ZSqrt2.a (ZSqrt2.mul_assoc ⟨x.a, x.b⟩ ⟨y.a, y.b⟩ ⟨z.a, z.b⟩)
  have hz2 := congrArg ZSqrt2.b (ZSqrt2.mul_assoc ⟨x.a, x.b⟩ ⟨y.a, y.b⟩ ⟨z.a, z.b⟩)
  unfold ZSqrt2.mul at hz1 hz2
  dsimp only at hz1 hz2
  exact ⟨by rw [hz1], by rw [hz2]⟩

theorem mul_add (x y z : QSqrt2) : equiv (mul x (add y z)) (add (mul x y) (mul x z)) := by
  unfold equiv mul add
  simp only [Int.ofNat_mul, Int.mul_add, Int.add_mul]
  constructor
  · have t1 : x.a * (y.a * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.a * y.a * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have t2 : x.a * (z.a * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.a * z.a * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have t3 : 2 * x.b * (y.b * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = 2 * x.b * y.b * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have t4 : 2 * x.b * (z.b * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = 2 * x.b * z.b * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    omega
  · have t1 : x.a * (y.b * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.a * y.b * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have t2 : x.a * (z.b * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.a * z.b * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have t3 : x.b * (y.a * (z.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.b * y.a * ((x.den : Int) * (z.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    have t4 : x.b * (z.a * (y.den : Int)) * ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int)))
        = x.b * z.a * ((x.den : Int) * (y.den : Int)) * ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by ac_rfl
    omega

theorem mul_neg (x y : QSqrt2) : equiv (mul x (neg y)) (neg (mul x y)) := by
  unfold equiv mul neg
  simp only [Int.mul_neg, Int.neg_add, and_self]

theorem mul_sub (x y z : QSqrt2) : equiv (mul x (sub y z)) (sub (mul x y) (mul x z)) :=
  equiv_trans (mul_add x y (neg z)) (equiv_add (equiv_refl _) (mul_neg x z))

theorem sub_mul (x y z : QSqrt2) : equiv (mul (sub x y) z) (sub (mul x z) (mul y z)) :=
  equiv_trans (mul_comm (sub x y) z)
    (equiv_trans (mul_sub z x y) (equiv_sub (mul_comm z x) (mul_comm z y)))

theorem add_mul (x y z : QSqrt2) : equiv (mul (add x y) z) (add (mul x z) (mul y z)) :=
  equiv_trans (mul_comm (add x y) z)
    (equiv_trans (mul_add z x y) (equiv_add (mul_comm z x) (mul_comm z y)))

theorem one_mul (x : QSqrt2) : equiv (mul one x) x := by
  unfold equiv mul one
  simp only [Int.ofNat_one, Int.ofNat_mul, Int.one_mul, Int.zero_mul, Int.add_zero, Int.mul_one, Int.mul_zero, and_self]

theorem mul_zero (x : QSqrt2) : equiv (mul x zero) zero := by
  unfold equiv mul zero
  simp only [Int.ofNat_one, Int.mul_zero, Int.zero_mul, Int.add_zero, and_self]

theorem norm_ne_zero {x : QSqrt2} (hx : ¬ equiv x zero) : (norm x).num ≠ 0 := by
  intro h0
  apply hx
  rw [equiv_zero_iff]
  unfold norm at h0
  dsimp only at h0
  exact int_sq_eq_two_mul_sq x.a x.b (by omega)

theorem mul_eq_zero_iff (x y : QSqrt2) :
    equiv (mul x y) zero ↔ equiv x zero ∨ equiv y zero := by
  rw [equiv_zero_iff, equiv_zero_iff, equiv_zero_iff]
  constructor
  · intro ⟨ha, hb⟩
    have hz : ZSqrt2.mul ⟨x.a, x.b⟩ ⟨y.a, y.b⟩ = ZSqrt2.zero := ZSqrt2.ext ha hb
    rcases (ZSqrt2.mul_eq_zero_iff _ _).mp hz with hx | hy
    · exact Or.inl ⟨congrArg ZSqrt2.a hx, congrArg ZSqrt2.b hx⟩
    · exact Or.inr ⟨congrArg ZSqrt2.a hy, congrArg ZSqrt2.b hy⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> unfold mul <;> simp [h1, h2]

/-- Exact multiplicative inverse in `ℚ(√2)` for any `x ≠ 0`. -/
def inv (x : QSqrt2) (hx : ¬ equiv x zero) : QSqrt2 :=
  let N := (norm x).num
  if hN : 0 < N then
    ⟨x.a * (x.den : Int), -x.b * (x.den : Int), N.toNat, by omega⟩
  else
    ⟨-x.a * (x.den : Int), x.b * (x.den : Int), (-N).toNat, by
      have hnz := norm_ne_zero hx
      omega⟩

theorem mul_inv_self (x : QSqrt2) (hx : ¬ equiv x zero) : equiv (mul x (inv x hx)) one := by
  unfold inv
  have hnz := norm_ne_zero hx
  dsimp only
  by_cases hN : 0 < (norm x).num
  · simp only [hN, ↓reduceDIte]
    unfold equiv mul one norm
    simp only [Int.ofNat_one, Int.mul_one, Int.one_mul, Int.ofNat_mul]
    have htoNat : (((x.a * x.a - 2 * (x.b * x.b)).toNat : Nat) : Int) = x.a * x.a - 2 * (x.b * x.b) := by
      unfold norm at hN; dsimp only at hN; omega
    rw [htoNat]
    constructor
    · simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul]
      have e1 : x.a * (x.a * (x.den : Int)) = (x.den : Int) * (x.a * x.a) := by ac_rfl
      have e2 : 2 * x.b * (x.b * (x.den : Int)) = (x.den : Int) * (2 * (x.b * x.b)) := by ac_rfl
      omega
    · simp only [Int.mul_neg, Int.neg_mul]
      have e1 : x.a * (x.b * (x.den : Int)) = x.b * (x.a * (x.den : Int)) := by ac_rfl
      omega
  · simp only [hN, ↓reduceDIte]
    unfold equiv mul one norm
    simp only [Int.ofNat_one, Int.mul_one, Int.one_mul, Int.ofNat_mul]
    have htoNat : (((-(x.a * x.a - 2 * (x.b * x.b))).toNat : Nat) : Int) = -(x.a * x.a - 2 * (x.b * x.b)) := by
      unfold norm at hN hnz; dsimp only at hN hnz; omega
    rw [htoNat]
    constructor
    · simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul, Int.neg_sub]
      have e1 : x.a * (x.a * (x.den : Int)) = (x.den : Int) * (x.a * x.a) := by ac_rfl
      have e2 : 2 * x.b * (x.b * (x.den : Int)) = (x.den : Int) * (2 * (x.b * x.b)) := by ac_rfl
      omega
    · simp only [Int.mul_neg, Int.neg_mul]
      have e1 : x.a * (x.b * (x.den : Int)) = x.b * (x.a * (x.den : Int)) := by ac_rfl
      omega

theorem pow_ne_zero {x : QSqrt2} (hx : ¬ equiv x zero) (m : Nat) : ¬ equiv (pow x m) zero := by
  induction m with
  | zero =>
    unfold pow equiv one zero
    decide
  | succ m ih =>
    intro h0
    rcases (mul_eq_zero_iff (pow x m) x).mp h0 with h1 | h2
    · exact ih h1
    · exact hx h2

theorem scale_eq_mul_ofInt (k : Int) (x : QSqrt2) : equiv (scale k x) (mul (ofInt k) x) := by
  unfold equiv scale mul ofInt
  simp only [Int.ofNat_mul, Int.ofNat_one, Int.one_mul, Int.zero_mul, Int.add_zero, Int.mul_zero, and_self]

theorem ofInt_ne_zero {k : Int} (hk : k ≠ 0) : ¬ equiv (ofInt k) zero := by
  intro h0
  exact hk ((equiv_zero_iff _).mp h0).1

end QSqrt2

end CS4Measure
