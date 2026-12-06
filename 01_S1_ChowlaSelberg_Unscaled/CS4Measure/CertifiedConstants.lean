import CS4Measure.Basic
import CS4Measure.IrrationalityExclusion

/-! Rational endpoint inequalities and their conditional application to quadratic approximants. -/

namespace CS4Measure

/-! ## 1. Alternating Taylor Partial Sums over `QPair` -/

/-- Exact rational partial sum `S_m(u) = ∑_{k=1}^{m} (-1)^{k-1} u^k / k` of `log(1 + u)`. -/
def log1pPartial (u : QPair) : Nat → QPair
  | 0 => QPair.zero
  | m + 1 =>
    let k := m + 1
    let term : QPair := ⟨u.num ^ k, u.den ^ k * k,
      Nat.mul_pos (Nat.pow_pos u.den_pos) (Nat.succ_pos m)⟩
    if m % 2 = 0 then
      QPair.add (log1pPartial u m) term
    else
      QPair.sub (log1pPartial u m) term

/-- Exact rational partial sum `T_m(u) = ∑_{j=0}^{m-1} (-1)^j u^{2j+1} / (2j+1)` of `arctan(u)`. -/
def atanPartial (u : QPair) : Nat → QPair
  | 0 => QPair.zero
  | m + 1 =>
    let e := 2 * m + 1
    let term : QPair := ⟨u.num ^ e, u.den ^ e * e,
      Nat.mul_pos (Nat.pow_pos u.den_pos) (by omega)⟩
    if m % 2 = 0 then
      QPair.add (atanPartial u m) term
    else
      QPair.sub (atanPartial u m) term

/-! ## 2. Unconditional Exact Algebraic Brackets (`√2, √3, j₁, |j₂|, x₁, |x₂|, t_{i,±}`) -/

def s2L : QPair := ⟨141421356237309504, 100000000000000000, by decide⟩
def s2U : QPair := ⟨141421356237309505, 100000000000000000, by decide⟩
def s3L : QPair := ⟨17320508075, 10000000000, by decide⟩
def s3U : QPair := ⟨17320508076, 10000000000, by decide⟩

theorem sqrt2_bracket :
    QPair.lt (QPair.mul s2L s2L) (QPair.ofNat 2)
    ∧ QPair.lt (QPair.ofNat 2) (QPair.mul s2U s2U) := by decide

theorem sqrt3_bracket :
    QPair.lt (QPair.mul s3L s3L) (QPair.ofNat 3)
    ∧ QPair.lt (QPair.ofNat 3) (QPair.mul s3U s3U) := by decide

def j1L : QPair := ⟨822263163295, 10, by decide⟩
def j1U : QPair := ⟨822263163296, 10, by decide⟩
def aj2L : QPair := ⟨89594997, 1000000, by decide⟩
def aj2U : QPair := ⟨89594998, 1000000, by decide⟩

theorem j1_bracket :
    QPair.lt j1L (QPair.add (QPair.ofInt 41113158120) (QPair.scale 29071392966 s2L))
    ∧ QPair.lt (QPair.add (QPair.ofInt 41113158120) (QPair.scale 29071392966 s2U)) j1U := by
  decide

theorem aj2_bracket :
    QPair.lt aj2L (QPair.sub (QPair.scale 29071392966 s2L) (QPair.ofInt 41113158120))
    ∧ QPair.lt (QPair.sub (QPair.scale 29071392966 s2U) (QPair.ofInt 41113158120)) aj2U := by
  decide

def x1L : QPair := QPair.divPos (QPair.ofNat 1728) j1U (by decide)
def x1U : QPair := QPair.divPos (QPair.ofNat 1728) j1L (by decide)
def ax2L : QPair := QPair.divPos (QPair.ofNat 1728) aj2U (by decide)
def ax2U : QPair := QPair.divPos (QPair.ofNat 1728) aj2L (by decide)

def r1L : QPair := ⟨999999989492415, 1000000000000000, by decide⟩
def r1U : QPair := ⟨999999989492416, 1000000000000000, by decide⟩
def r2L : QPair := ⟨45040860, 10000000, by decide⟩
def r2U : QPair := ⟨45040861, 10000000, by decide⟩

theorem r1_bracket :
    QPair.lt (QPair.mul r1L r1L) (QPair.sub QPair.one x1U)
    ∧ QPair.lt (QPair.sub QPair.one x1L) (QPair.mul r1U r1U) := by decide

theorem r2_bracket :
    QPair.lt (QPair.mul r2L r2L) (QPair.add QPair.one ax2L)
    ∧ QPair.lt (QPair.add QPair.one ax2U) (QPair.mul r2U r2U) := by decide

def half : QPair := ⟨1, 2, by decide⟩
def t1pL : QPair := QPair.mul half (QPair.add QPair.one r1L)
def t1pU : QPair := QPair.mul half (QPair.add QPair.one r1U)
def t1mL : QPair := QPair.mul half (QPair.sub QPair.one r1U)
def t1mU : QPair := QPair.mul half (QPair.sub QPair.one r1L)
def t2pL : QPair := QPair.mul half (QPair.add QPair.one r2L)
def t2pU : QPair := QPair.mul half (QPair.add QPair.one r2U)
def t2mL : QPair := QPair.mul half (QPair.sub r2L QPair.one)
def t2mU : QPair := QPair.mul half (QPair.sub r2U QPair.one)

/-! ## 3. Exact Rational Taylor Verification of `log 2`, `log 3`, `π`, `C_rem`, and Six Logs -/

def ln2L : QPair := ⟨69314717, 100000000, by decide⟩
def ln2U : QPair := ⟨433217, 625000, by decide⟩
def ln3L : QPair := ⟨27465307, 25000000, by decide⟩
def ln3U : QPair := ⟨6866327, 6250000, by decide⟩
def piL  : QPair := ⟨62831851, 20000000, by decide⟩
def piU  : QPair := ⟨314159269, 100000000, by decide⟩

/-- Exact prime-factor identities used for `log 2` and `log 3`:
    `2 = (10/9)^7 · (24/25)^2 · (81/80)^3` and `3 = (10/9)^11 · (24/25)^3 · (81/80)^5`. -/
theorem log2_log3_factor_identities :
    10 ^ 7 * 24 ^ 2 * 81 ^ 3 = 2 * (9 ^ 7 * 25 ^ 2 * 80 ^ 3)
    ∧ 10 ^ 11 * 24 ^ 3 * 81 ^ 5 = 3 * (9 ^ 11 * 25 ^ 3 * 80 ^ 5) := by decide

/-- Alternating Taylor verification of `ln2 ∈ [ln2L, ln2U]` and `ln3 ∈ [ln3L, ln3U]`. -/
theorem ln2_taylor_certified :
    let u9  : QPair := ⟨1, 9, by decide⟩
    let u24 : QPair := ⟨1, 24, by decide⟩
    let u80 : QPair := ⟨1, 80, by decide⟩
    let lo := QPair.add (QPair.sub (QPair.scale 7 (log1pPartial u9 10)) (QPair.scale 2 (log1pPartial u24 5)))
                (QPair.scale 3 (log1pPartial u80 4))
    let hi := QPair.add (QPair.sub (QPair.scale 7 (log1pPartial u9 9)) (QPair.scale 2 (log1pPartial u24 6)))
                (QPair.scale 3 (log1pPartial u80 3))
    QPair.le ln2L lo ∧ QPair.le hi ln2U := by decide

theorem ln3_taylor_certified :
    let u9  : QPair := ⟨1, 9, by decide⟩
    let u24 : QPair := ⟨1, 24, by decide⟩
    let u80 : QPair := ⟨1, 80, by decide⟩
    let lo := QPair.add (QPair.sub (QPair.scale 11 (log1pPartial u9 10)) (QPair.scale 3 (log1pPartial u24 5)))
                (QPair.scale 5 (log1pPartial u80 4))
    let hi := QPair.add (QPair.sub (QPair.scale 11 (log1pPartial u9 9)) (QPair.scale 3 (log1pPartial u24 6)))
                (QPair.scale 5 (log1pPartial u80 3))
    QPair.le ln3L lo ∧ QPair.le hi ln3U := by decide

/-- Alternating Taylor verification of Machin's formula `π = 16 arctan(1/5) - 4 arctan(1/239)`. -/
theorem pi_machin_certified :
    let u5   : QPair := ⟨1, 5, by decide⟩
    let u239 : QPair := ⟨1, 239, by decide⟩
    let lo := QPair.sub (QPair.scale 16 (atanPartial u5 6)) (QPair.scale 4 (atanPartial u239 1))
    let hi := QPair.sub (QPair.scale 16 (atanPartial u5 5)) (QPair.scale 4 (atanPartial u239 2))
    QPair.le piL lo ∧ QPair.le hi piU := by decide

def CremL : QPair := ⟨7659, 15625, by decide⟩        -- 0.4901760
def CremU : QPair := ⟨2450883, 5000000, by decide⟩   -- 0.4901766

/-- Certified rational bracket for `C_rem = 12 - π√3 - 4 log 2 - 3 log 3 ∈ [0.4901760, 0.4901766]`. -/
theorem Crem_certified :
    QPair.le CremL (QPair.sub (QPair.sub (QPair.sub (QPair.ofNat 12) (QPair.mul piU s3U))
      (QPair.scale 4 ln2U)) (QPair.scale 3 ln3U))
    ∧ QPair.le (QPair.sub (QPair.sub (QPair.sub (QPair.ofNat 12) (QPair.mul piL s3L))
      (QPair.scale 4 ln2L)) (QPair.scale 3 ln3L)) CremU := by decide

/-! ### Six Reduced-Anchor Logarithm Brackets (Every `u ∈ (0, 0.06)`) -/

def lj1L  : QPair := ⟨251327407, 10000000, by decide⟩
def lj1U  : QPair := ⟨251327421, 10000000, by decide⟩
def laj2L : QPair := ⟨44952993, 10000000, by decide⟩
def laj2U : QPair := ⟨44952997, 10000000, by decide⟩
def lt1pL : QPair := ⟨-1, 10000000, by decide⟩
def lt1pU : QPair := QPair.zero
def lt1mL : QPair := ⟨-190643163, 10000000, by decide⟩
def lt1mU : QPair := ⟨-190643153, 10000000, by decide⟩
def lt2pL : QPair := ⟨10123431, 10000000, by decide⟩
def lt2pU : QPair := ⟨5061721, 5000000, by decide⟩
def lt2mL : QPair := ⟨350489, 625000, by decide⟩
def lt2mU : QPair := ⟨1401957, 2500000, by decide⟩

/-- Anchor `A = 2^41 / 3^3` for `j₁` (`0 < u < 0.01`), 4-term alternating Taylor certified. -/
theorem log_j1_certified :
    let A : QPair := ⟨2 ^ 41, 3 ^ 3, by decide⟩
    let uL := QPair.sub (QPair.divPos j1L A (by decide)) QPair.one
    let uU := QPair.sub (QPair.divPos j1U A (by decide)) QPair.one
    let lo := QPair.add (QPair.sub (QPair.scale 41 ln2L) (QPair.scale 3 ln3U)) (log1pPartial uL 4)
    let hi := QPair.add (QPair.sub (QPair.scale 41 ln2U) (QPair.scale 3 ln3L)) (log1pPartial uU 3)
    QPair.lt QPair.zero uL ∧ QPair.lt uU QPair.one ∧ QPair.le lj1L lo ∧ QPair.le hi lj1U := by
  decide

/-- Anchor `A = 2^8 / 3` for `|j₂|` (`0 < u < 0.06`), 6-term alternating Taylor certified. -/
theorem log_aj2_certified :
    let A : QPair := ⟨2 ^ 8, 3, by decide⟩
    let uL := QPair.sub (QPair.divPos aj2L A (by decide)) QPair.one
    let uU := QPair.sub (QPair.divPos aj2U A (by decide)) QPair.one
    let lo := QPair.add (QPair.sub (QPair.scale 8 ln2L) ln3U) (log1pPartial uL 6)
    let hi := QPair.add (QPair.sub (QPair.scale 8 ln2U) ln3L) (log1pPartial uU 5)
    QPair.lt QPair.zero uL ∧ QPair.lt uU QPair.one ∧ QPair.le laj2L lo ∧ QPair.le hi laj2U := by
  decide

/-- `t₁,+ < 1` and `1 / t₁,+ - 1 < 10⁻⁷`, so `-10⁻⁷ ≤ log t₁,+ ≤ 0`. -/
theorem log_t1p_certified :
    let u : QPair := QPair.sub (QPair.divPos QPair.one t1pL (by decide)) QPair.one
    QPair.lt t1pU QPair.one ∧ QPair.lt QPair.zero u ∧ QPair.le lt1pL (QPair.neg u) := by
  decide

/-- Anchor `A = 1 / (2^18 · 3^6)` for `|t₁,-|` (`0 < u < 0.005`), 4-term Taylor certified. -/
theorem log_t1m_certified :
    let A : QPair := ⟨1, 2 ^ 18 * 3 ^ 6, by decide⟩
    let uL := QPair.sub (QPair.divPos t1mL A (by decide)) QPair.one
    let uU := QPair.sub (QPair.divPos t1mU A (by decide)) QPair.one
    let lo := QPair.add (QPair.sub (QPair.scale (-18) ln2U) (QPair.scale 6 ln3U)) (log1pPartial uL 4)
    let hi := QPair.add (QPair.sub (QPair.scale (-18) ln2L) (QPair.scale 6 ln3L)) (log1pPartial uU 3)
    QPair.lt QPair.zero uL ∧ QPair.lt uU QPair.one ∧ QPair.le lt1mL lo ∧ QPair.le hi lt1mU := by
  decide

/-- Anchor `A = 3^11 / 2^16` for `t₂,+` (`0 < u < 0.02`), 4-term Taylor certified. -/
theorem log_t2p_certified :
    let A : QPair := ⟨3 ^ 11, 2 ^ 16, by decide⟩
    let uL := QPair.sub (QPair.divPos t2pL A (by decide)) QPair.one
    let uU := QPair.sub (QPair.divPos t2pU A (by decide)) QPair.one
    let lo := QPair.add (QPair.sub (QPair.scale 11 ln3L) (QPair.scale 16 ln2U)) (log1pPartial uL 4)
    let hi := QPair.add (QPair.sub (QPair.scale 11 ln3U) (QPair.scale 16 ln2L)) (log1pPartial uU 3)
    QPair.lt QPair.zero uL ∧ QPair.lt uU QPair.one ∧ QPair.le lt2pL lo ∧ QPair.le hi lt2pU := by
  decide

/-- Anchor `A = 3^3 / 2^4` for `|t₂,-|` (`0 < u < 0.04`), 6-term Taylor certified. -/
theorem log_t2m_certified :
    let A : QPair := ⟨3 ^ 3, 2 ^ 4, by decide⟩
    let uL := QPair.sub (QPair.divPos t2mL A (by decide)) QPair.one
    let uU := QPair.sub (QPair.divPos t2mU A (by decide)) QPair.one
    let lo := QPair.add (QPair.sub (QPair.scale 3 ln3L) (QPair.scale 4 ln2U)) (log1pPartial uL 6)
    let hi := QPair.add (QPair.sub (QPair.scale 3 ln3U) (QPair.scale 4 ln2L)) (log1pPartial uU 5)
    QPair.lt QPair.zero uL ∧ QPair.lt uU QPair.one ∧ QPair.le lt2mL lo ∧ QPair.le hi lt2mU := by
  decide

/-! ## 4. Unconditional Exact Closure of `11.9177` and Trivial-`lcm` `22.5679` (with `ε = 10⁻⁶` Slack) -/

/-- Explicit slack `ε = 10⁻⁶` absorbing all `e^{o(n)}` analytic subexponential factors. -/
def epsSlack : QPair := ⟨1, 1000000, by decide⟩

-- Certified upper bounds on `A₁ + ε`, `A₂ + ε`, `B₂ + ε` and lower bound on `E₁ - ε`:
def A1_cert : QPair := QPair.add (QPair.add CremU (QPair.add lj1U (QPair.scale 2 lt1pU))) epsSlack
def E1_cert : QPair := QPair.sub (QPair.neg (QPair.add CremU (QPair.add lj1U (QPair.scale 2 lt1mU)))) epsSlack
def A2_cert : QPair := QPair.add (QPair.add CremU (QPair.add laj2U (QPair.scale 2 lt2pU))) epsSlack
def B2_cert : QPair := QPair.add (QPair.add CremU (QPair.add laj2U (QPair.scale 2 lt2mU))) epsSlack

/-- **Certified Prime-Saving Closure (`μ ≤ 11.9177` with `ε = 10⁻⁶` slack)**:
    Proves purely in exact rational arithmetic:
    1. `0 < A₁_cert`, `0 < A₂_cert`, `0 < B₂_cert`, and `63986/10000 < E₁_cert - B₂_cert`
    2. Linear norm exponent `< 119177 / 10000`:
       `2 * 10000 * (A₁_cert + B₂_cert) < (119177 - 20000) * (E₁_cert - B₂_cert)`
    3. Quadratic norm exponent `< 611 / 100 < 119177 / 10000`:
       `100 * (A₁_cert + A₂_cert) < (611 - 100) * (E₁_cert - B₂_cert)` and
       `10000 * (A₁_cert + A₂_cert) < (119177 - 10000) * (E₁_cert - B₂_cert)`
    4. Dominance condition `A₂_cert < A₁_cert + B₂_cert + E₁_cert`. -/
theorem certified_constants_11_9177 :
    let margin := QPair.sub E1_cert B2_cert
    QPair.lt QPair.zero A1_cert
    ∧ QPair.lt QPair.zero A2_cert
    ∧ QPair.lt QPair.zero B2_cert
    ∧ QPair.lt ⟨63986, 10000, by decide⟩ margin
    ∧ QPair.lt (QPair.scale 20000 (QPair.add A1_cert B2_cert))
        (QPair.scale (119177 - 20000) margin)
    ∧ QPair.lt (QPair.scale 100 (QPair.add A1_cert A2_cert))
        (QPair.scale (611 - 100) margin)
    ∧ QPair.lt (QPair.scale 10000 (QPair.add A1_cert A2_cert))
        (QPair.scale (119177 - 10000) margin)
    ∧ QPair.lt A2_cert (QPair.add A1_cert (QPair.add B2_cert E1_cert)) := by
  decide

-- Trivial-lcm (`C_den = 2`) certified bounds with `ε = 10⁻⁶` slack:
def A1_triv : QPair := QPair.add (QPair.add (QPair.ofNat 2) (QPair.add lj1U (QPair.scale 2 lt1pU))) epsSlack
def E1_triv : QPair := QPair.sub (QPair.neg (QPair.add (QPair.ofNat 2) (QPair.add lj1U (QPair.scale 2 lt1mU)))) epsSlack
def A2_triv : QPair := QPair.add (QPair.add (QPair.ofNat 2) (QPair.add laj2U (QPair.scale 2 lt2pU))) epsSlack
def B2_triv : QPair := QPair.add (QPair.add (QPair.ofNat 2) (QPair.add laj2U (QPair.scale 2 lt2mU))) epsSlack

/-- **Certified Trivial-`lcm` Closure (`μ ≤ 22.5679` with `ε = 10⁻⁶` slack)**:
    Proves purely in exact rational arithmetic that even with zero prime savings
    (`lcm(1, ..., 2n) ≤ e^{(2+o(1))n}`), `E₁ - B₂ > 3.379` and `μ ≤ 225679 / 10000 = 22.5679`. -/
theorem certified_constants_trivial_lcm_22_5679 :
    let margin := QPair.sub E1_triv B2_triv
    QPair.lt QPair.zero A1_triv
    ∧ QPair.lt QPair.zero A2_triv
    ∧ QPair.lt QPair.zero B2_triv
    ∧ QPair.lt ⟨3379, 1000, by decide⟩ margin
    ∧ QPair.lt (QPair.scale 20000 (QPair.add A1_triv B2_triv))
        (QPair.scale (225679 - 20000) margin)
    ∧ QPair.lt (QPair.scale 10000 (QPair.add A1_triv A2_triv))
        (QPair.scale (225679 - 10000) margin)
    ∧ QPair.lt A2_triv (QPair.add A1_triv (QPair.add B2_triv E1_triv)) := by
  decide

/-! ## 5. Parametric `ExpModel` Bridge & Master End-to-End Conditional Theorems -/

/-- Minimal monotone exponential interface extending `OrderedFieldModel R`
    (purely parametric — zero global axioms). -/
structure ExpModel {R : Type} (F : OrderedFieldModel R) where
  exp : R → R
  exp_zero : exp F.zero = F.one
  exp_pos : ∀ x, F.lt F.zero (exp x)
  exp_add : ∀ x y, exp (F.add x y) = F.mul (exp x) (exp y)
  exp_mono : ∀ {x y}, F.le x y → F.le (exp x) (exp y)
  exp_strict_mono : ∀ {x y}, F.lt x y → F.lt (exp x) (exp y)

namespace ExpModel

variable {R : Type} {F : OrderedFieldModel R} (E : ExpModel F)

theorem exp_neg (x : R) : E.exp (F.neg x) = F.inv (E.exp x) := by
  have hprod : F.mul (E.exp x) (E.exp (F.neg x)) = F.one := by
    rw [← E.exp_add, F.add_neg_self, E.exp_zero]
  have hnz : E.exp x ≠ F.zero := F.ne_zero_of_pos (E.exp_pos x)
  have h := congrArg (F.mul (F.inv (E.exp x))) hprod
  rw [← F.mul_assoc, F.mul_comm (F.inv (E.exp x)) (E.exp x),
      F.mul_inv_cancel (E.exp x) hnz, F.one_mul, F.mul_one] at h
  exact h

theorem exp_sub (x y : R) : E.exp (F.sub x y) = F.div (E.exp x) (E.exp y) := by
  unfold OrderedFieldModel.sub OrderedFieldModel.div
  rw [E.exp_add, E.exp_neg]

theorem exp_mul_nat (x : R) (k : Nat) : E.exp (F.mul (F.ofNat k) x) = F.pow (E.exp x) k := by
  induction k with
  | zero =>
    change E.exp (F.mul F.zero x) = F.one
    rw [F.zero_mul, E.exp_zero]
  | succ k ih =>
    change E.exp (F.mul (F.add (F.ofNat k) F.one) x) = F.mul (F.pow (E.exp x) k) (E.exp x)
    rw [F.add_mul, F.one_mul, E.exp_add, ih]

end ExpModel

/-! ### Homomorphism Lemmas from `QPair` into `OrderedFieldModel` -/

private theorem ofQPair_add {R : Type} (F : OrderedFieldModel R) (x y : QPair) :
    F.ofQPair (QPair.add x y) = F.add (F.ofQPair x) (F.ofQPair y) := by
  unfold OrderedFieldModel.ofQPair OrderedFieldModel.div QPair.add
  dsimp only
  have hx : F.ofNat x.den ≠ F.zero := F.ne_zero_of_pos (F.ofNat_pos x.den_pos)
  have hy : F.ofNat y.den ≠ F.zero := F.ne_zero_of_pos (F.ofNat_pos y.den_pos)
  have hxy : F.mul (F.ofNat x.den) (F.ofNat y.den) ≠ F.zero :=
    F.ne_zero_of_pos (F.mul_pos (F.ofNat_pos x.den_pos) (F.ofNat_pos y.den_pos))
  have hinv_mul : F.inv (F.mul (F.ofNat x.den) (F.ofNat y.den))
      = F.mul (F.inv (F.ofNat x.den)) (F.inv (F.ofNat y.den)) := by
    have h1 : F.mul (F.mul (F.ofNat x.den) (F.ofNat y.den))
        (F.mul (F.inv (F.ofNat x.den)) (F.inv (F.ofNat y.den))) = F.one := by
      rw [F.mul_assoc, ← F.mul_assoc (F.ofNat y.den) (F.inv (F.ofNat x.den)),
          F.mul_comm (F.ofNat y.den) (F.inv (F.ofNat x.den)),
          F.mul_assoc (F.inv (F.ofNat x.den)) (F.ofNat y.den),
          F.mul_inv_cancel _ hy, F.mul_one, F.mul_inv_cancel _ hx]
    have h2 := congrArg (F.mul (F.inv (F.mul (F.ofNat x.den) (F.ofNat y.den)))) h1
    rw [F.mul_one, ← F.mul_assoc, F.mul_comm (F.inv _) (F.mul _ _),
        F.mul_inv_cancel _ hxy, F.one_mul] at h2
    exact h2.symm
  rw [F.ofNat_mul, hinv_mul, F.ofInt_add, F.ofInt_mul, F.ofInt_mul,
      F.ofInt_ofNat, F.ofInt_ofNat, F.add_mul]
  congr 1
  · rw [F.mul_assoc (F.ofInt x.num), ← F.mul_assoc (F.ofNat y.den) (F.inv (F.ofNat x.den)),
        F.mul_comm (F.ofNat y.den) (F.inv (F.ofNat x.den)),
        F.mul_assoc (F.inv (F.ofNat x.den)) (F.ofNat y.den),
        F.mul_inv_cancel _ hy, F.mul_one]
  · rw [F.mul_assoc (F.ofInt y.num), ← F.mul_assoc (F.ofNat x.den) (F.inv (F.ofNat x.den)),
        F.mul_inv_cancel _ hx, F.one_mul]

private theorem ofQPair_neg {R : Type} (F : OrderedFieldModel R) (x : QPair) :
    F.ofQPair (QPair.neg x) = F.neg (F.ofQPair x) := by
  unfold OrderedFieldModel.ofQPair OrderedFieldModel.div QPair.neg
  dsimp only
  rw [F.ofInt_neg, F.neg_mul]

private theorem ofQPair_sub {R : Type} (F : OrderedFieldModel R) (x y : QPair) :
    F.ofQPair (QPair.sub x y) = F.sub (F.ofQPair x) (F.ofQPair y) := by
  unfold QPair.sub OrderedFieldModel.sub
  rw [ofQPair_add, ofQPair_neg]

private theorem ofQPair_scale_nat {R : Type} (F : OrderedFieldModel R) (k : Nat) (x : QPair) :
    F.ofQPair (QPair.scale (k : Int) x) = F.mul (F.ofNat k) (F.ofQPair x) := by
  unfold OrderedFieldModel.ofQPair OrderedFieldModel.div QPair.scale
  dsimp only
  rw [F.ofInt_mul, F.ofInt_ofNat, F.mul_assoc]

private theorem ofQPair_zero {R : Type} (F : OrderedFieldModel R) :
    F.ofQPair QPair.zero = F.zero := by
  unfold OrderedFieldModel.ofQPair OrderedFieldModel.div QPair.zero
  dsimp only
  exact F.zero_mul _

private theorem ofQPair_lt {R : Type} (F : OrderedFieldModel R) {x y : QPair} (h : QPair.lt x y) :
    F.lt (F.ofQPair x) (F.ofQPair y) := by
  unfold QPair.lt at h
  have hx_pos : F.lt F.zero (F.ofNat x.den) := F.ofNat_pos x.den_pos
  have hy_pos : F.lt F.zero (F.ofNat y.den) := F.ofNat_pos y.den_pos
  have hdiff_nat : ∃ d : Nat, 1 ≤ d ∧ y.num * (x.den : Int) = x.num * (y.den : Int) + (d : Int) := by
    refine ⟨(y.num * (x.den : Int) - x.num * (y.den : Int)).toNat, by omega, by omega⟩
  obtain ⟨d, hd1, hd_eq⟩ := hdiff_nat
  have hint_lt : F.lt (F.mul (F.ofInt x.num) (F.ofNat y.den)) (F.mul (F.ofInt y.num) (F.ofNat x.den)) := by
    have h1 : F.mul (F.ofInt y.num) (F.ofNat x.den)
        = F.add (F.mul (F.ofInt x.num) (F.ofNat y.den)) (F.ofNat d) := by
      have := congrArg F.ofInt hd_eq
      simpa only [F.ofInt_add, F.ofInt_mul, F.ofInt_ofNat] using this
    rw [h1]
    have h2 := F.add_lt_add_left (F.mul (F.ofInt x.num) (F.ofNat y.den)) (F.ofNat_pos (by omega : 0 < d))
    rwa [F.add_zero] at h2
  have hinv_pos : F.lt F.zero (F.mul (F.inv (F.ofNat x.den)) (F.inv (F.ofNat y.den))) :=
    F.mul_pos (F.inv_pos hx_pos) (F.inv_pos hy_pos)
  have hmul := F.mul_lt_mul_of_pos_right hinv_pos hint_lt
  have hx_nz : F.ofNat x.den ≠ F.zero := F.ne_zero_of_pos hx_pos
  have hy_nz : F.ofNat y.den ≠ F.zero := F.ne_zero_of_pos hy_pos
  have hL : F.mul (F.mul (F.ofInt x.num) (F.ofNat y.den))
      (F.mul (F.inv (F.ofNat x.den)) (F.inv (F.ofNat y.den))) = F.ofQPair x := by
    unfold OrderedFieldModel.ofQPair OrderedFieldModel.div
    rw [F.mul_assoc (F.ofInt x.num), ← F.mul_assoc (F.ofNat y.den) (F.inv (F.ofNat x.den)),
        F.mul_comm (F.ofNat y.den) (F.inv (F.ofNat x.den)),
        F.mul_assoc (F.inv (F.ofNat x.den)) (F.ofNat y.den),
        F.mul_inv_cancel _ hy_nz, F.mul_one]
  have hR : F.mul (F.mul (F.ofInt y.num) (F.ofNat x.den))
      (F.mul (F.inv (F.ofNat x.den)) (F.inv (F.ofNat y.den))) = F.ofQPair y := by
    unfold OrderedFieldModel.ofQPair OrderedFieldModel.div
    rw [F.mul_assoc (F.ofInt y.num), ← F.mul_assoc (F.ofNat x.den) (F.inv (F.ofNat x.den)),
        F.mul_inv_cancel _ hx_nz, F.one_mul]
  rwa [hL, hR] at hmul

/-- Generic bridge from certified rational rate inequalities to explicit `CS(-4)`
    irrationality exclusion `v^p |CS(-4) - u/v|^q ≥ K₁`. -/
private theorem certified_rates_to_cs4_exclusion {R : Type} (F : OrderedFieldModel R)
    (E : ExpModel F) {α : R} (hα : F.lt F.zero α)
    (A1q E1q A2q B2q : QPair) (p q : Nat) (hq : 1 ≤ q) (hp2q : 2 * q ≤ p)
    (hA1_pos : QPair.lt QPair.zero A1q)
    (hA2_pos : QPair.lt QPair.zero A2q)
    (hB2_pos : QPair.lt QPair.zero B2q)
    (hmargin_pos : QPair.lt QPair.zero (QPair.sub E1q B2q))
    (hlin_q : QPair.lt (QPair.scale ((2 * q : Nat) : Int) (QPair.add A1q B2q))
        (QPair.scale ((p - 2 * q : Nat) : Int) (QPair.sub E1q B2q)))
    (hquad_q : QPair.lt (QPair.scale (q : Int) (QPair.add A1q A2q))
        (QPair.scale ((p - q : Nat) : Int) (QPair.sub E1q B2q)))
    (hdom_q : QPair.lt A2q (QPair.add A1q (QPair.add B2q E1q)))
    (P Q : Nat → ZSqrt2)
    (hdet : ∀ n, ZSqrt2.sub (ZSqrt2.mul (P n) (Q (n + 1))) (ZSqrt2.mul (P (n + 1)) (Q n)) ≠ ZSqrt2.zero)
    (C : R) (hC : F.le F.one C)
    (hQ1 : ∀ n, F.le (F.abs (F.emb1 (Q n))) (F.mul C (F.pow (E.exp (F.ofQPair A1q)) n)))
    (hR1 : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb1 (Q n)) α) (F.emb1 (P n))))
        (F.mul C (F.pow (F.inv (E.exp (F.ofQPair E1q))) n)))
    (hQ2 : ∀ n, F.le (F.abs (F.emb2 (Q n))) (F.mul C (F.pow (E.exp (F.ofQPair A2q)) n)))
    (hR2 : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb2 (Q n)) α) (F.emb2 (P n))))
        (F.mul C (F.pow (E.exp (F.ofQPair B2q)) n))) :
    let cs4 := F.div F.one (F.mul (F.ofNat 2) α)
    ∃ K1 : R, F.lt F.zero K1 ∧
      ∀ (u : Int) (v : Nat), 1 ≤ v →
        F.le K1 (F.mul (F.pow (F.ofNat v) p)
          (F.pow (F.abs (F.sub cs4 (F.div (F.ofInt u) (F.ofNat v)))) q)) := by
  have hA1R : F.lt F.zero (F.ofQPair A1q) := by rw [← ofQPair_zero F]; exact ofQPair_lt F hA1_pos
  have hA2R : F.lt F.zero (F.ofQPair A2q) := by rw [← ofQPair_zero F]; exact ofQPair_lt F hA2_pos
  have hB2R : F.lt F.zero (F.ofQPair B2q) := by rw [← ofQPair_zero F]; exact ofQPair_lt F hB2_pos
  have hmR : F.lt F.zero (F.sub (F.ofQPair E1q) (F.ofQPair B2q)) := by
    rw [← ofQPair_zero F, ← ofQPair_sub F]; exact ofQPair_lt F hmargin_pos
  have hB2_lt_E1 : F.lt (F.ofQPair B2q) (F.ofQPair E1q) := by
    have h := F.add_lt_add_right (F.ofQPair B2q) hmR
    unfold OrderedFieldModel.sub at h
    rwa [F.zero_add, F.add_assoc, F.neg_add_self, F.add_zero] at h
  let S : OrderedFieldModel.SimultaneousApproxSequence F α := {
    P := P, Q := Q, det_ne_zero := hdet, C := C,
    a1 := E.exp (F.ofQPair A1q), e1 := E.exp (F.ofQPair E1q),
    a2 := E.exp (F.ofQPair A2q), b2 := E.exp (F.ofQPair B2q),
    C_ge_one := hC,
    a1_ge_one := by rw [← E.exp_zero]; exact E.exp_mono (F.lt_le hA1R),
    a2_ge_one := by rw [← E.exp_zero]; exact E.exp_mono (F.lt_le hA2R),
    b2_ge_one := by rw [← E.exp_zero]; exact E.exp_mono (F.lt_le hB2R),
    b2_lt_e1 := E.exp_strict_mono hB2_lt_E1,
    Q1_bound := hQ1, R1_bound := hR1, Q2_bound := hQ2, R2_bound := hR2
  }
  have hlin_R : F.le (F.pow (F.mul S.a1 S.b2) (2 * q)) (F.pow (F.div S.e1 S.b2) (p - 2 * q)) := by
    change F.le (F.pow (F.mul (E.exp (F.ofQPair A1q)) (E.exp (F.ofQPair B2q))) (2 * q))
      (F.pow (F.div (E.exp (F.ofQPair E1q)) (E.exp (F.ofQPair B2q))) (p - 2 * q))
    rw [← E.exp_add, ← E.exp_sub, ← E.exp_mul_nat, ← E.exp_mul_nat]
    apply E.exp_mono
    have h := ofQPair_lt F hlin_q
    rw [ofQPair_scale_nat, ofQPair_scale_nat, ofQPair_add, ofQPair_sub] at h
    exact F.lt_le h
  have hquad_R : F.le (F.pow (F.mul S.a1 S.a2) q) (F.pow (F.div S.e1 S.b2) (p - q)) := by
    change F.le (F.pow (F.mul (E.exp (F.ofQPair A1q)) (E.exp (F.ofQPair A2q))) q)
      (F.pow (F.div (E.exp (F.ofQPair E1q)) (E.exp (F.ofQPair B2q))) (p - q))
    rw [← E.exp_add, ← E.exp_sub, ← E.exp_mul_nat, ← E.exp_mul_nat]
    apply E.exp_mono
    have h := ofQPair_lt F hquad_q
    rw [ofQPair_scale_nat, ofQPair_scale_nat, ofQPair_add, ofQPair_sub] at h
    exact F.lt_le h
  have hdom_R : F.le S.a2 (F.mul S.a1 (F.mul S.b2 S.e1)) := by
    change F.le (E.exp (F.ofQPair A2q))
      (F.mul (E.exp (F.ofQPair A1q)) (F.mul (E.exp (F.ofQPair B2q)) (E.exp (F.ofQPair E1q))))
    rw [← E.exp_add, ← E.exp_add]
    apply E.exp_mono
    have h := ofQPair_lt F hdom_q
    rw [ofQPair_add, ofQPair_add] at h
    exact F.lt_le h
  obtain ⟨K0, hK0_pos, hK0_bound⟩ := F.sequence_excludes_good_fractions S p q hq hp2q hlin_R hquad_R hdom_R
  exact F.mobius_cs4_transfer hα hK0_pos p q (by omega) hK0_bound

/-- **Master End-to-End Conditional Theorem (`μ(CS(-4)) ≤ 11.9177`)**:
    Given ANY sequence `(P_n, Q_n) ∈ ℤ[√2]²` with nonzero consecutive determinants
    (verified algebraically for `D = -64` by `D64_even_casoratian_ne_zero` +
    `D64_affine_det_ne_zero`) satisfying the certified `D = -64` asymptotic envelope
    with `C_rem` prime savings (`A1_cert, E1_cert, A2_cert, B2_cert`),
    there exists `K₁ > 0` such that for EVERY `u ∈ ℤ` and EVERY `v ≥ 1`:
      `K₁ ≤ v^{119177} · |CS(-4) - u/v|^{10000}`, i.e. `μ(CS(-4)) ≤ 11.9177`. -/
theorem CS4_irrationality_measure_le_11_9177 {R : Type} (F : OrderedFieldModel R)
    (E : ExpModel F) {α : R} (hα : F.lt F.zero α)
    (P Q : Nat → ZSqrt2)
    (hdet : ∀ n, ZSqrt2.sub (ZSqrt2.mul (P n) (Q (n + 1))) (ZSqrt2.mul (P (n + 1)) (Q n)) ≠ ZSqrt2.zero)
    (C : R) (hC : F.le F.one C)
    (hQ1 : ∀ n, F.le (F.abs (F.emb1 (Q n))) (F.mul C (F.pow (E.exp (F.ofQPair A1_cert)) n)))
    (hR1 : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb1 (Q n)) α) (F.emb1 (P n))))
        (F.mul C (F.pow (F.inv (E.exp (F.ofQPair E1_cert))) n)))
    (hQ2 : ∀ n, F.le (F.abs (F.emb2 (Q n))) (F.mul C (F.pow (E.exp (F.ofQPair A2_cert)) n)))
    (hR2 : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb2 (Q n)) α) (F.emb2 (P n))))
        (F.mul C (F.pow (E.exp (F.ofQPair B2_cert)) n))) :
    let cs4 := F.div F.one (F.mul (F.ofNat 2) α)
    ∃ K1 : R, F.lt F.zero K1 ∧
      ∀ (u : Int) (v : Nat), 1 ≤ v →
        F.le K1 (F.mul (F.pow (F.ofNat v) 119177)
          (F.pow (F.abs (F.sub cs4 (F.div (F.ofInt u) (F.ofNat v)))) 10000)) := by
  have ⟨hA1, hA2, hB2, hm, hlin, _, hquad, hdom⟩ := certified_constants_11_9177
  have hm0 : QPair.lt QPair.zero (QPair.sub E1_cert B2_cert) :=
    QPair.lt_of_le_of_lt (by decide : QPair.le QPair.zero ⟨63986, 10000, by decide⟩) hm
  exact certified_rates_to_cs4_exclusion F E hα A1_cert E1_cert A2_cert B2_cert
    119177 10000 (by decide) (by decide) hA1 hA2 hB2 hm0 hlin hquad hdom
    P Q hdet C hC hQ1 hR1 hQ2 hR2

/-- **Master End-to-End Conditional Theorem (Trivial `lcm`, `μ(CS(-4)) ≤ 22.5679`)**:
    Even with zero prime-interval savings (`lcm(1, ..., 2n) ≤ e^{(2+o(1))n}`),
    `K₁ ≤ v^{225679} · |CS(-4) - u/v|^{10000}`, i.e. `μ(CS(-4)) ≤ 22.5679`. -/
theorem CS4_irrationality_measure_trivial_lcm_le_22_5679 {R : Type} (F : OrderedFieldModel R)
    (E : ExpModel F) {α : R} (hα : F.lt F.zero α)
    (P Q : Nat → ZSqrt2)
    (hdet : ∀ n, ZSqrt2.sub (ZSqrt2.mul (P n) (Q (n + 1))) (ZSqrt2.mul (P (n + 1)) (Q n)) ≠ ZSqrt2.zero)
    (C : R) (hC : F.le F.one C)
    (hQ1 : ∀ n, F.le (F.abs (F.emb1 (Q n))) (F.mul C (F.pow (E.exp (F.ofQPair A1_triv)) n)))
    (hR1 : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb1 (Q n)) α) (F.emb1 (P n))))
        (F.mul C (F.pow (F.inv (E.exp (F.ofQPair E1_triv))) n)))
    (hQ2 : ∀ n, F.le (F.abs (F.emb2 (Q n))) (F.mul C (F.pow (E.exp (F.ofQPair A2_triv)) n)))
    (hR2 : ∀ n, F.le (F.abs (F.sub (F.mul (F.emb2 (Q n)) α) (F.emb2 (P n))))
        (F.mul C (F.pow (E.exp (F.ofQPair B2_triv)) n))) :
    let cs4 := F.div F.one (F.mul (F.ofNat 2) α)
    ∃ K1 : R, F.lt F.zero K1 ∧
      ∀ (u : Int) (v : Nat), 1 ≤ v →
        F.le K1 (F.mul (F.pow (F.ofNat v) 225679)
          (F.pow (F.abs (F.sub cs4 (F.div (F.ofInt u) (F.ofNat v)))) 10000)) := by
  have ⟨hA1, hA2, hB2, hm, hlin, hquad, hdom⟩ := certified_constants_trivial_lcm_22_5679
  have hm0 : QPair.lt QPair.zero (QPair.sub E1_triv B2_triv) :=
    QPair.lt_of_le_of_lt (by decide : QPair.le QPair.zero ⟨3379, 1000, by decide⟩) hm
  exact certified_rates_to_cs4_exclusion F E hα A1_triv E1_triv A2_triv B2_triv
    225679 10000 (by decide) (by decide) hA1 hA2 hB2 hm0 hlin hquad hdom
    P Q hdet C hC hQ1 hR1 hQ2 hR2

end CS4Measure
