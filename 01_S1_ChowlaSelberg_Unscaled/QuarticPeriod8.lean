import QuadraticPeriod51

/-! An integer certificate for the two degree steps used at order -288. -/
namespace QuarticPeriod8

-- a + b√2 + c√3 + d√6.
structure Value where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def integer (n : Int) : Value := ⟨n,0,0,0⟩
def add (u v : Value) : Value := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩
def scale (n : Int) (u : Value) : Value := ⟨n*u.a,n*u.b,n*u.c,n*u.d⟩
def mul (u v : Value) : Value :=
  ⟨u.a*v.a+2*u.b*v.b+3*u.c*v.c+6*u.d*v.d,
   u.a*v.b+u.b*v.a+3*(u.c*v.d+u.d*v.c),
   u.a*v.c+u.c*v.a+2*(u.b*v.d+u.d*v.b),
   u.a*v.d+u.d*v.a+u.b*v.c+u.c*v.b⟩
def pow (u : Value) : Nat → Value
  | 0 => integer 1
  | n+1 => mul (pow u n) u

def atOrder288 : Value :=
  ⟨35659441264617127693000,25215032731534167067000,
    20587988013278347844000,14557905935176475872000⟩
def atOrder72 : Value := ⟨188837384000,0,0,77092288000⟩
-- The period coefficient T equals 240 times this element divided by j-1728.
def coefficient : Value :=
  ⟨63680060480892278864,45028602592408410500,
    36765700060654807984,25997275827959675456⟩
def flipBoth (u : Value) : Value := ⟨u.a,-u.b,-u.c,u.d⟩

def levelTwo : List (Nat × Nat × Int) := [
  (0,0,-157464000000000),(0,1,8748000000),(0,2,-162000),(0,3,1),
  (1,0,8748000000),(1,1,40773375),(1,2,1488),(2,0,-162000),
  (2,1,1488),(2,2,-1),(3,0,1)]

def evaluate (poly : List (Nat × Nat × Int)) (x y : Value) (dx dy : Bool) : Value :=
  poly.foldl (fun acc term =>
    let (i,j,n) := term
    let a : Int := if dx then i else 1
    let b : Int := if dy then j else 1
    let k := if dx then i-1 else i
    let l := if dy then j-1 else j
    add acc (scale (n*a*b) (mul (pow x k) (pow y l)))) (integer 0)

def transportChecks (x u : Value) : Prop :=
  let q := evaluate levelTwo x atOrder72
  let c := evaluate QuadraticPeriod51.phi atOrder72 (integer 8000)
  q false false = integer 0 ∧ c false false = integer 0 ∧
    q false true ≠ integer 0 ∧ c false true ≠ integer 0 ∧
    q true false ≠ integer 0 ∧ c true false ≠ integer 0 ∧
    scale (7*240*8000) (mul u (mul (q false true) (c false true))) =
      scale 20 (mul (add x (integer (-1728))) (mul x (mul (q true false) (c true false))))

instance (x u : Value) : Decidable (transportChecks x u) := by
  unfold transportChecks
  infer_instance

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
theorem principal_period : transportChecks atOrder288 coefficient := by decide
theorem conjugate_period : transportChecks (flipBoth atOrder288) (flipBoth coefficient) := by decide

end QuarticPeriod8
