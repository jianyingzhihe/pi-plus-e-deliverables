import Std

/-! Arithmetic of the period certificate at order discriminant -51. -/
namespace QuadraticPeriod51

-- Pairs are coefficients in Z[J]/(J² + h₁ J + h₀), in ascending degree.
abbrev Pair := Int × Int
def h₁ : Int := 5541101568
def h₀ : Int := 6262062317568
def add (p q : Pair) : Pair := (p.1 + q.1, p.2 + q.2)
def scale (a : Int) (p : Pair) : Pair := (a*p.1, a*p.2)
def mul (p q : Pair) : Pair :=
  (p.1*q.1 - h₀*p.2*q.2, p.1*q.2 + p.2*q.1 - h₁*p.2*q.2)
def pow (p : Pair) : Nat → Pair
  | 0 => (1,0)
  | n+1 => mul (pow p n) p
def root : Pair := (0,1)
def conjugateRoot : Pair := (-h₁,-1)
def den : Int := 3947747328
def numerator (j : Pair) : Pair := add (10930028544,0) j

-- Coefficients of the symmetric level-three modular polynomial.
def phi : List (Nat × Nat × Int) := [
  (0,1,1855425871872000000000), (0,2,452984832000000), (0,3,36864000), (0,4,1),
  (1,0,1855425871872000000000), (1,1,-770845966336000000), (1,2,8900222976000),
  (1,3,-1069956), (2,0,452984832000000), (2,1,8900222976000), (2,2,2587918086),
  (2,3,2232), (3,0,36864000), (3,1,-1069956), (3,2,2232), (3,3,-1), (4,0,1)]

def phiAt (dx dy : Bool) : Pair :=
  phi.foldl (fun total term =>
    let (i,j,c) := term
    let k : Int := if dx then i else 1
    let l : Int := if dy then j else 1
    let a := if dx then i-1 else i
    let b := if dy then j-1 else j
    add total (scale (c*k*l) (mul (pow root a) (pow conjugateRoot b)))) (0,0)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem modular_equation : phiAt false false = (0,0) := by decide

theorem simple_branches :
    phiAt true false ≠ (0,0) ∧ phiAt false true ≠ (0,0) := by decide

theorem period_ratio :
    add (mul (numerator root) (mul conjugateRoot (phiAt false true)))
        (mul (numerator conjugateRoot) (mul root (phiAt true false))) = (0,0) := by decide

theorem period_product :
    let n := mul (numerator root) (numerator conjugateRoot)
    let h1728 := (1728:Int)^2 + h₁*1728 + h₀
    n.2 = 0 ∧ n.1^6 * h1728^3 = (16*51:Int)^6 * h₀^2 * den^12 := by decide

end QuadraticPeriod51
