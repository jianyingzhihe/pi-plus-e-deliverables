import Std

/-! Quadratic norm arithmetic and modular derivative identities at discriminant -51. -/
namespace D51CompleteCertificate

structure ZSq17 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSq17

def zero : ZSq17 := ⟨0, 0⟩
def one : ZSq17 := ⟨1, 0⟩
def ofInt (n : Int) : ZSq17 := ⟨n, 0⟩
def add (x y : ZSq17) : ZSq17 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZSq17) : ZSq17 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZSq17) : ZSq17 := ⟨-x.a, -x.b⟩
def scale (k : Int) (x : ZSq17) : ZSq17 := ⟨k * x.a, k * x.b⟩
def mul (x y : ZSq17) : ZSq17 := ⟨x.a * y.a + 17 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj (x : ZSq17) : ZSq17 := ⟨x.a, -x.b⟩
def norm (x : ZSq17) : Int := x.a * x.a - 17 * x.b * x.b

def pow (x : ZSq17) : Nat → ZSq17
  | 0 => one
  | n + 1 => mul (pow x n) x

private theorem nat_sq_eq_17_mul_sq : ∀ n m : Nat, n * n = 17 * (m * m) → n = 0 ∧ m = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    if hn : n = 0 then
      subst hn
      have hm0 : m * m = 0 := by omega
      rcases Nat.mul_eq_zero.mp hm0 with rfl | rfl <;> exact ⟨rfl, rfl⟩
    else
      -- Since 17 is prime, 17 | n^2 => 17 | n (check residues 0..16 mod 17)
      have h17 : n % 17 = 0 := by
        have hrem : (n * n) % 17 = 0 := by rw [h]; omega
        have hsq : ∀ r : Nat, r < 17 → (r * r) % 17 = 0 → r = 0 := by decide
        have hmod : ((n % 17) * (n % 17)) % 17 = 0 := by rw [← Nat.mul_mod]; exact hrem
        exact hsq (n % 17) (Nat.mod_lt n (by decide)) hmod
      have hdiv : n = 17 * (n / 17) := by omega
      have hm2 : m * m = 17 * ((n / 17) * (n / 17)) := by
        have hsq : (17 * (n / 17)) * (17 * (n / 17)) = 17 * (m * m) := by rw [← hdiv]; exact h
        have hl : (17 * (n / 17)) * (17 * (n / 17)) = 17 * (17 * ((n / 17) * (n / 17))) := by
          rw [Nat.mul_assoc 17 (n / 17) (17 * (n / 17)), Nat.mul_left_comm (n / 17) 17 (n / 17)]
        rw [hl] at hsq
        exact (Nat.mul_left_cancel (by decide : 0 < 17) hsq).symm
      have hlt : m < n := by
        if hlt' : m < n then
          exact hlt'
        else
          have h1 : n ≤ m := Nat.le_of_not_lt hlt'
          have h2 : n * n ≤ m * m := Nat.mul_le_mul h1 h1
          have hpos : 0 < n * n := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn)
          omega
      have ⟨hm0, hn0⟩ := ih m hlt (n / 17) hm2
      omega

theorem norm_eq_zero_iff (x : ZSq17) : norm x = 0 ↔ x = zero := by
  constructor
  · intro h
    simp only [norm] at h
    have hnat : x.a.natAbs * x.a.natAbs = 17 * (x.b.natAbs * x.b.natAbs) := by
      have ha : (x.a * x.a).natAbs = x.a.natAbs * x.a.natAbs := Int.natAbs_mul x.a x.a
      have hb : (x.b * x.b).natAbs = x.b.natAbs * x.b.natAbs := Int.natAbs_mul x.b x.b
      have h17 : (17 * (x.b * x.b)).natAbs = 17 * (x.b * x.b).natAbs := Int.natAbs_mul 17 (x.b * x.b)
      have heq : x.a * x.a = 17 * (x.b * x.b) := by
        rw [Int.mul_assoc 17 x.b x.b] at h
        omega
      rw [← ha, heq, h17, hb]
    have ⟨ha0, hb0⟩ := nat_sq_eq_17_mul_sq x.a.natAbs x.b.natAbs hnat
    cases x; simp only [zero]; congr
    · exact Int.natAbs_eq_zero.mp ha0
    · exact Int.natAbs_eq_zero.mp hb0
  · intro h; subst h; rfl

theorem zSqrt17_norm_ge_one (x : ZSq17) (hx : x ≠ zero) : 1 ≤ Int.natAbs (norm x) := by
  have hne : norm x ≠ 0 := fun h => hx ((norm_eq_zero_iff x).mp h)
  omega

end ZSq17

structure QSq17 where
  num : ZSq17
  den : Int
  deriving DecidableEq, Repr

namespace QSq17
def ofInt (n : Int) : QSq17 := ⟨ZSq17.ofInt n, 1⟩
def ofZ (z : ZSq17) : QSq17 := ⟨z, 1⟩
def eqv (x y : QSq17) : Prop := ZSq17.scale y.den x.num = ZSq17.scale x.den y.num
instance : DecidableRel eqv := fun x y => inferInstanceAs (Decidable (ZSq17.scale y.den x.num = ZSq17.scale x.den y.num))
def add (x y : QSq17) : QSq17 := ⟨ZSq17.add (ZSq17.scale y.den x.num) (ZSq17.scale x.den y.num), x.den * y.den⟩
def sub (x y : QSq17) : QSq17 := ⟨ZSq17.sub (ZSq17.scale y.den x.num) (ZSq17.scale x.den y.num), x.den * y.den⟩
def mul (x y : QSq17) : QSq17 := ⟨ZSq17.mul x.num y.num, x.den * y.den⟩
def scale (p q : Int) (x : QSq17) : QSq17 := ⟨ZSq17.scale p x.num, q * x.den⟩
def conj (x : QSq17) : QSq17 := ⟨ZSq17.conj x.num, x.den⟩
end QSq17

-- Exact D = -51 constants in Q(sqrt(17)):
def h1_51 : Int := 5541101568
def h0_51 : Int := 6262062317568
def j0_51 : ZSq17 := ⟨-2770550784, -671956992⟩
def j1_51 : ZSq17 := ZSq17.conj j0_51

-- Exact T(tau_0) = 680/329 - (8/47)*sqrt(17) = (680 - 56*sqrt(17))/329
def T0_51 : QSq17 := ⟨⟨680, -56⟩, 329⟩
-- Exact s_2(tau_0) = E_2* E_4 / E_6 = 144/329 + (400/5593)*sqrt(17) = (2448 + 400*sqrt(17))/5593
def s2_51 : QSq17 := ⟨⟨2448, 400⟩, 5593⟩
-- Exact Klein-Fricke r_1(tau_0), r_2(tau_0):
def r1_51 : QSq17 := ⟨⟨-1590384, -385728⟩, 17⟩
def r2_51 : QSq17 := ⟨⟨78791328, 19109664⟩, 55⟩

theorem D51_hilbert_root :
    ZSq17.add (ZSq17.mul j0_51 j0_51) (ZSq17.add (ZSq17.scale h1_51 j0_51) (ZSq17.ofInt h0_51)) = ZSq17.zero := by
  decide

theorem D51_T_matches_codex :
    QSq17.eqv T0_51 ⟨ZSq17.add (ZSq17.ofInt 10930028544) j0_51, 3947747328⟩ := by decide

-- Symmetric level-3 modular polynomial Phi_3(X, Y):
def phi3 : List (Nat × Nat × Int) := [
  (0,1,1855425871872000000000), (0,2,452984832000000), (0,3,36864000), (0,4,1),
  (1,0,1855425871872000000000), (1,1,-770845966336000000), (1,2,8900222976000),
  (1,3,-1069956), (2,0,452984832000000), (2,1,8900222976000), (2,2,2587918086),
  (2,3,2232), (3,0,36864000), (3,1,-1069956), (3,2,2232), (3,3,-1), (4,0,1)]

def evalPhi3 (dx dy : Nat) : ZSq17 :=
  phi3.foldl (fun tot term =>
    let (i, j, c) := term
    if i < dx || j < dy then tot
    else
      let fx : Int := match dx with | 0 => 1 | 1 => i | 2 => i * (i - 1) | _ => 0
      let fy : Int := match dy with | 0 => 1 | 1 => j | 2 => j * (j - 1) | _ => 0
      ZSq17.add tot (ZSq17.scale (c * fx * fy) (ZSq17.mul (ZSq17.pow j0_51 (i - dx)) (ZSq17.pow j1_51 (j - dy)))))
    ZSq17.zero

set_option maxHeartbeats 8000000

theorem D51_phi3_and_period_ratio :
    evalPhi3 0 0 = ZSq17.zero ∧
    evalPhi3 1 0 ≠ ZSq17.zero ∧
    evalPhi3 0 1 ≠ ZSq17.zero ∧
    QSq17.eqv (QSq17.add (QSq17.mul T0_51 (QSq17.ofZ (ZSq17.mul j1_51 (evalPhi3 0 1))))
                         (QSq17.mul (QSq17.conj T0_51) (QSq17.ofZ (ZSq17.mul j0_51 (evalPhi3 1 0)))))
              (QSq17.ofInt 0) := by decide

theorem D51_chowla_selberg_norm :
    let h1728 : Int := 1728^2 + h1_51 * 1728 + h0_51
    (ZSq17.norm T0_51.num)^6 * h1728^3 = (16 * 51 : Int)^6 * h0_51^2 * (329 : Int)^12 := by decide

/-- Second-derivative modular identity for s_2 = E_2* E_4 / E_6 cleared of all denominators!
    Recall: A*(s0 - lam*s1) = RHS where lam = -(j0 Px)/(j1 Py), A = (1/6) j0 Px.
    Clearing denominators by 6*(j0 - 1728)*(j1 - 1728)*(j1 Py)^2:
    Let u = j0*Px, v = j1*Py, jm0 = j0 - 1728, jm1 = j1 - 1728.
    Then lam = -u/v, and multiplying by 6 * v^2 * jm0 * jm1 gives an exact identity in Z[sqrt(17)]! -/
theorem D51_second_derivative_s2 :
    let px := evalPhi3 1 0
    let py := evalPhi3 0 1
    let pxx := evalPhi3 2 0
    let pxy := evalPhi3 1 1
    let pyy := evalPhi3 0 2
    let u := ZSq17.mul j0_51 px
    let v := ZSq17.mul j1_51 py
    let jm0 := ZSq17.sub j0_51 (ZSq17.ofInt 1728)
    let jm1 := ZSq17.sub j1_51 (ZSq17.ofInt 1728)
    let lhs := QSq17.mul (QSq17.ofZ (ZSq17.mul (ZSq17.mul u v) (ZSq17.mul jm0 jm1)))
                         (QSq17.add (QSq17.mul (QSq17.ofZ v) s2_51)
                                    (QSq17.mul (QSq17.ofZ u) (QSq17.conj s2_51)))
    let x_part := ZSq17.mul (ZSq17.mul u (ZSq17.mul v v))
                    (ZSq17.mul jm1 (ZSq17.sub (ZSq17.scale 3 j0_51) (ZSq17.scale 2 jm0)))
    let y_part := ZSq17.mul (ZSq17.mul (ZSq17.mul u u) v)
                    (ZSq17.mul jm0 (ZSq17.sub (ZSq17.scale 3 j1_51) (ZSq17.scale 2 jm1)))
    let d2_inner := ZSq17.add
                      (ZSq17.mul (ZSq17.mul v v) (ZSq17.mul j0_51 (ZSq17.add px (ZSq17.mul j0_51 pxx))))
                      (ZSq17.add
                        (ZSq17.scale (-2) (ZSq17.mul (ZSq17.mul u v) (ZSq17.mul (ZSq17.mul j0_51 j1_51) pxy)))
                        (ZSq17.mul (ZSq17.mul u u) (ZSq17.mul j1_51 (ZSq17.add py (ZSq17.mul j1_51 pyy)))))
    let rhs := ZSq17.add x_part (ZSq17.add y_part (ZSq17.scale 6 (ZSq17.mul (ZSq17.mul jm0 jm1) d2_inner)))
    QSq17.eqv lhs (QSq17.ofZ rhs) := by decide

theorem D51_kf_r1_r2_and_cleared_935 :
    let jm := QSq17.sub (QSq17.ofZ j0_51) (QSq17.ofInt 1728)
    QSq17.eqv (QSq17.scale 12 11 (QSq17.sub (QSq17.ofInt 1)
                (QSq17.scale 1 8640 (QSq17.mul jm (QSq17.sub s2_51 (QSq17.ofInt 1)))))) r1_51 ∧
    QSq17.eqv (QSq17.scale (-1) 2640 (QSq17.mul jm T0_51)) r2_51 ∧
    QSq17.eqv (QSq17.scale 935 1 r1_51) (QSq17.ofZ (ZSq17.scale 55 r1_51.num)) ∧
    QSq17.eqv (QSq17.scale 935 1 r2_51) (QSq17.ofZ (ZSq17.scale 17 r2_51.num)) := by decide

end D51CompleteCertificate
