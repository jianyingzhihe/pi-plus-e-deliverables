# Tier A1 — Universal 4-Level Ramanujan–Clausen ${}_3F_2$ Type I & Type II Machine and Quadratic Transcendence Measures $\omega_2$

**Evidence Class**: `[T]` (All-$n$ Casoratian & algebraic identities machine-checked in Lean 4) + `[R]` (Reproducible multi-hundred-digit & prime-by-prime symbolic verification; pending independent referee-grade all-$n$ writeups of bad-prime bounds & high-class-number saddle heights)  
**Origin**: Route 2 Phases 8–24 (`phase9_report.md`, `phase24_report.md`, `phase9_front9*.py`)

---

## 1. Contents of This Delivery Folder

| File | Role |
| :--- | :--- |
| `phase9_report.md` | Full Phase 9 report: 4-level Clausen ${}_3F_2$ theory, pure-$\mathbb{Q}$ $\mathrm{CS}(-4)$, $\mathrm{CS}(-19)$, and $h=1,2$ quadratic transcendence table $\omega_2$ |
| `phase24_report.md` | Phase 24 five-front report: all-$m$ closure of Level-3 $D=-267$, cubic-tower non-cyclic class-group certificates (`C_9 × C_3` deg 27, `C_14 × C_2` deg 28), $h=29..36$ census, and pure-`Init` Lean 4 milestones |
| `phase9_front9C_step5_verify_N4_complete.py` | **Live-verified** 400-digit double-oracle identity $1 + 6(\theta y_4/y_4)(-1/512) = 8/\mathrm{CS}(-4)$ & elementary pure-$\mathbb{Q}$ bound $\mu_1(\mathrm{CS}(-4)) \le 11.9322$ |
| `phase9_front9C_step6_exact_cubic_saddle_and_N4_casoratian.py` | **Live-verified** exact Poincaré cubic saddle heights giving pure-$\mathbb{Q}$ $\mu_1(\mathrm{CS}(-4)) \le 11.6361$ and $\mu_1(\mathrm{CS}(-19)) \le 13.2034$ |
| `phase9_front9K_adversarial_audit_all4levels.py` | **Live-verified** bad-prime audit ($v_2, v_3$ up to $m=100$ across $N=1..4$) + direct 1000-digit integer Type II verification of $\omega_2$ for $\mathrm{CS}(-43), G(-232), G(-148), G(-267), G(-123)$ |
| `phase9_front9L_levels23_typeI_measures.py` | **Live-verified** Level 2 & 3 Type I prime laws and $\mu_1(G(D_0))$ across all 8 unscaled $h=2$ Gamma products |
| `phase9_front9G_240digit_CM_census_and_measures.py` | **Live-verified** 240-digit identification of 24 rational CM points across Levels $N=2,3,4$ |
| `phase9_front9I_h2_CS_breakthrough_and_4F3_5F4.py` | **Live-verified** 240-digit $h=2$ Chowla–Selberg identities & Guillera ${}_5F_4$ Type I audit |
| `phase9_front9C_levels234_and_cubic_sym3.py`, `phase9_front9C_step4_level4_cs4_proof.py`, `phase9_front9E_N4_casoratian_and_levels234_typeII.py`, `phase9_front9F_universal_typeII_and_levels234_CM.py` | Self-contained helper/dependency modules imported by the scripts above |

---

## 2. Exact Mathematical Claims

### A. Pure-$\mathbb{Q}$ Unscaled Irrationality Measures $\mu_1$
- **Unscaled $\mathrm{CS}(-4) = \Gamma(1/4)^4/(2\pi^2)$ purely over $\mathbb{Q}$** (Level $N=4$, $y_4(u) = {}_3F_2(\frac12,\frac12,\frac12;1,1;64u)$ at $u=-1/512$, cancelling both $\sqrt{2}$ and $\pi$ via $1 + 6\frac{\theta y_4}{y_4}(-1/512) = \frac{8}{\mathrm{CS}(-4)}$):
  - **$\mu_1(\mathrm{CS}(-4)) \le 11.9322$** (3-line recurrence-free elementary binomial height bound over $\mathbb{Q}$);
  - **$\mu_1(\mathrm{CS}(-4)) \le 11.6361$** (Poincaré saddle-cubic height over $\mathbb{Q}$, beating S1's $\mathbb{Q}(\sqrt{2})$ bound `11.9177`).
- **$\mathrm{CS}(-19)$ improvement over Cohen–Zudilin (2025, `14.2806`)**:
  - **$\mu_1(\mathrm{CS}(-19)) \le 13.2406$** (elementary) / **`13.2034`** (Poincaré, Level $N=1$, $u = -1/96^3$).
- **Unscaled $h=2$ Gamma products** (Level 2 & 3 Type I): $\mu_1(G(-232)) \le 3.7872$, $\mu_1(G(-267)) \le 3.7969$, $\mu_1(G(-148)) \le 4.1241$, $\mu_1(G(-123)) \le 4.5535$, $\mu_1(G(-52)) \le 6.6584$, $\mu_1(G(-51)) \le 8.3967$ (vs. S1 `13.8448` / CZ `2598.6`), $\mu_1(G(-40)) \le 9.1508$ (vs. S1 `12.1489` / CZ `12.607`).

### B. Explicit Quadratic Transcendence Measures $\omega_2$ ($|a\alpha^2+b\alpha+c|\ge cH^{-\omega_2-\varepsilon}$)
- **$h=1$**: $\omega_2(\mathrm{CS}(-163)) \le 4.0377$, $\omega_2(\mathrm{CS}(-67)) \le 8.7770$, $\omega_2(\mathrm{CS}(-43)) \le 41.0857$.
- **$h=2$ (unscaled over $\mathbb{Q}$)**: $\omega_2(G(-232)) \le 4.8143$, $\omega_2(G(-267)) \le 5.3304$, $\omega_2(G(-148)) \le 7.2141$, $\omega_2(G(-123)) \le 19.9839$.
- **Higher class numbers & non-cyclic towers** (Phase 24): constructive non-cyclic class-group certificates up to `C_9 × C_3` (deg 27, $D_0=-98443$) and `C_14 × C_2` (deg 28, $D_0=-106723$), plus Guillera `S02`/`S08` ${}_5F_4$ Type I $\dim_\mathbb{Q} \ge 3$ and Level-3 $D=-267$ all-$m$ closure $\mu(\sqrt{3}/\pi) \le 44.125285$.

---

## 3. Lean 4 Formalization Pointers

Located in the unified Lean 4 delivery bundle (`06_Lean4_*` / `E:\gemini\codex\pi_plus_e_lean\`):
- **`PiPlusE/Phase9ClausenUniversal.lean`** (Module 14): machine-checks the universal 4-level quadratic invariant, bilinear Wronskian, Poincaré saddle-cubic Vieta identity, Level-4 $\mathbb{Z}[\sqrt{2}]$ singular-modulus algebra, **all 4 levels' all-$n$ Casoratian positivity certificates** $0 < \lambda_n^{(N)} < \frac{32}{81} C_N < C_N$, Level-4 pole cancellation, and Type II Wilson congruence cancellation (pure `Init`, zero forbidden axioms).
- **`PiPlusE/Phase24CubicTowerAndDeg21To28Fields.lean`** (Module 32): cubic-tower product formula and deg 21–28 non-cyclic/cyclic certificates.

---

## 4. Live Verification Results (2026-12-06, Pure Python Stdlib)

| Script | Exit | Time | Key Certified Output |
| :--- | :---: | :---: | :--- |
| `phase9_front9C_step4_level4_cs4_proof.py` | `0` | `0.56 s` | Level-4 $p=2$ valuation $v_2=6n-O(\log n)$, $3\times 3$ Casoratian $\lambda_n^{(4)}\to 25.28 < 64$ |
| `phase9_front9C_step5_verify_N4_complete.py` | `0` | `1.13 s` | `\|1+6(th y_4/y_4)(-1/512) - 8/CS(-4)\| = 2.906e-410`; `NON-BOUNDARY VIOLATIONS=0`; `mu_1(CS(-4)) <= 11.9322` |
| `phase9_front9C_step6_exact_cubic_saddle_and_N4_casoratian.py` | `0` | `1.17 s` | Poincaré cubic heights: `mu1(CS(-4)) = 11.6361`, `mu1(CS(-19)) = 13.2034` |
| `phase9_front9G_240digit_CM_census_and_measures.py` | `0` | `0.22 s` | 240-digit exact identification of all 24 rational CM points across Levels 2, 3, 4 |
| `phase9_front9I_h2_CS_breakthrough_and_4F3_5F4.py` | `0` | `0.94 s` | 240-digit $h=2$ identities (err `< 1e-244`) & ${}_5F_4$ zero-cofactor audit |
| `phase9_front9K_adversarial_audit_all4levels.py` | `0` | `6.13 s` | Bad-prime $v_2,v_3$ zero-drift audit ($m\le 100$) + 1000-digit integer Type II $\omega_2$ verification |
| `phase9_front9L_levels23_typeI_measures.py` | `0` | `0.34 s` | Zero upper-bound violations at $n=60,80,100$; full 8-row unscaled $h=2$ $\mu_1$ table |

---

## 5. Honest Tier A Referee Checklist (Before Journal Submission)

To elevate individual papers extracted from A1 to the same journal-ready standard as Tier S1 (`01_S1_ChowlaSelberg_Unscaled\`):
- [ ] **All-$n$ bad-prime proofs ($p \in \{2, 3\}$)**: While `phase9_front9K` verifies zero linear drift up to $m = 100$ (and Level-4 $p=2$ matches $6n - O(\log n)$), write out explicit all-$n$ Kummer-carry / Legendre analytic proofs for $p=2, 3$ across every level $N \in \{1,2,3,4\}$ (analogous to `CS4Measure/ModularD64.lean` / `denominators.tex` in S1).
- [ ] **All-$n$ saddle & Poincaré height proofs**: For bounds using Poincaré saddle-cubic heights (e.g., `11.6361` and `13.2034`), write out the complete analytic proof of the $3$-term recurrence / Poincaré theorem applicability (or stick to the 3-line elementary binomial height `11.9322` / `13.2406`, which needs no Poincaré asymptotics).
- [ ] **High-class-number embeddings & Arb/FLINT interval enclosure**: Convert multi-embedding height/remainder numerics for $h \ge 2$ and non-cyclic class-group towers into rigorous directed-rounding Arb/FLINT interval certificates and split into focused self-contained manuscripts.
