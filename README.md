# Diophantine Measures, Hyperbolic $E$-Value Rigidity, and Four-Exponentials Deliverables

**Author:** Wenkang Wei (`yizhilouyi@mail.ustc.edu.cn`)  
**Repository:** Five standalone certified manuscripts (PDF + LaTeX source), outward-rounded interval-arithmetic certificates (`mpmath.iv` / `python-flint`), pure-`Init` Lean 4.16.0 formalizations (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`), six Tier-A reproducible result packages, and the full structural barrier atlas & research memos from the $\pi + e \notin \mathbb{Q}$ deepwater program.

> **Honest Scope Note:** The core open problem $\pi + e \notin \mathbb{Q}$ itself remains unconditionally open and is not claimed proved here. Every theorem in the five standalone manuscripts below is a self-contained, independently audited unconditional mathematical result that extends existing published literature or records. Generative AI tools assisted with derivations, software, formalization, and manuscript preparation.

---

## Five Standalone Certified Papers

| # | Directory | Manuscript (PDF) | Core Unconditional Theorem / Record | Machine & Interval Verification |
| :-: | :--- | :--- | :--- | :--- |
| **1** | [`01_S1_ChowlaSelberg_Unscaled`](01_S1_ChowlaSelberg_Unscaled/) | [`Wei-Chowla-Selberg-gamma-quotients.pdf`](01_S1_ChowlaSelberg_Unscaled/Wei-Chowla-Selberg-gamma-quotients.pdf) | Unscaled irrationality measures for 9 Chowla–Selberg gamma quotients (`CS(-4) < 11.9177`, `-8 < 13.9626`, `-11 < 8.3461`, `-88 < 12.9335`, `-51 < 13.8448`, `-40 < 12.1489`, `-115`, `-235`, `-427`), advancing Cohen–Zudilin (`arXiv:2510.00215`) | `python-flint` Arb + stdlib `cs4_bound.py` + 15-file Lean 4.16.0 (`CS4Measure` + `VerifiedExtensions`, 0 warnings) |
| **2** | [`02_S2_MuPiSqrt3_Record_4p2172`](02_S2_MuPiSqrt3_Record_4p2172/) | [`paper_mu_pi_sqrt3.pdf`](02_S2_MuPiSqrt3_Record_4p2172/paper_mu_pi_sqrt3.pdf) (12 pp.) | **New record $\mu(\pi/\sqrt{3}) \le 4.21720352$**, improving Androsenko (2015)'s `4.2304648579...` via 5D negative parameter $X=(0,32,-1), Y=(50,66,98)$ | `certify_mu_pi_sqrt3_iv.py` (`python -W error`, 2,629 outward-rounded `mpmath.iv` boxes, 48-digit enclosure) + Lean 4 [`S2_MuPiSqrt3Cert.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/S2_MuPiSqrt3Cert.lean) |
| **3** | [`03_S3_Hyperbolic_E_Rigidity`](03_S3_Hyperbolic_E_Rigidity/) | [`S3_hyperbolic_E_rigidity.pdf`](03_S3_Hyperbolic_E_Rigidity/S3_hyperbolic_E_rigidity.pdf) (12 pp.) | **Brody-hyperbolic affine rigidity $V(\mathbf{E}) = V(\overline{\mathbb{Q}})$**, exact radical criterion $(P(e^\alpha))^{1/d}\in\mathbf{E} \iff P=cX^kQ^d$ (e.g. $\sqrt{a+be^\alpha}\notin\mathbf{E}$), complete $\mathcal{R}(\xi)$ classification, $|S(\xi)|\le 2$, and cohomology-free proof of $\mathbf{E}^\times = \overline{\mathbb{Q}}^\times\exp(\overline{\mathbb{Q}})$ (building beyond Fraccaro–Lapierre 2026) | `verify_S3_examples.py` + Lean 4 [`S3_HyperbolicERigidityCore.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/S3_HyperbolicERigidityCore.lean) |
| **4** | [`04_S4_CoPisot_FourExponentials`](04_S4_CoPisot_FourExponentials/) | [`S4_copisot_four_exponentials.pdf`](04_S4_CoPisot_FourExponentials/S4_copisot_four_exponentials.pdf) (10 pp.) | **All-degree unconditional co-Pisot / co-Salem Four-Exponentials Theorem** ($S < 1.382103$ 1-line elementary Von Neumann; $S < 1.472246$ Guionnet–Zeitouni HCIZ; generalized Mahler multiplier $\kappa$; universal ceiling $3.30417$; infinite $d$-bonacci family; $p$-adic $o(N^2)$ no-go) | `verify_S4_iv.py` (50-dps `mpmath.iv`) + `test_S4_padic_widening.py` + Lean 4 [`S4_CoPisotFourExpCore.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/S4_CoPisotFourExpCore.lean) |
| **5** | [`05_A1_Clausen_3F2_Measures`](05_A1_Clausen_3F2_Measures/) | [`paper_clausen_3f2_measures.pdf`](05_A1_Clausen_3F2_Measures/paper_clausen_3f2_measures.pdf) (17 pp.) | **Universal four-level Ramanujan–Clausen ${}_3F_2$ Type I & Type II framework**: pure-$\mathbb{Q}$ $\mu_1(\mathrm{CS}(-4)) \le 11.6362$, $\mu_1(\mathrm{CS}(-19)) \le 13.2035$, $\mu_1(\mathrm{CS}(-43)) \le 5.1570$, $\mu_1(\mathrm{CS}(-67)) \le 4.3618$, $\mu_1(\mathrm{CS}(-51)) \le 8.3084$, plus explicit quadratic transcendence measures $\omega_2$ across $h=1,2$ ($\mathrm{CS}(-163) \le 4.0377$, $\mathrm{CS}(-232) \le 4.8145$, etc.) | `certify_A1_clausen_iv.py` (`python -W error`, 80-dps `mpmath.iv` + 213-dps $\Gamma$-oracle) + Lean 4 [`A1_Clausen3F2Cert.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/A1_Clausen3F2Cert.lean) |

---

## Pure-`Init` Lean 4.16.0 Formalization (`06_Lean4_Standalone_Deliverables`)

The standalone Lean 4.16.0 project [`PiPlusEDeliverables`](06_Lean4_Standalone_Deliverables/) requires **zero Mathlib** and compiles offline in seconds:

```sh
cd 06_Lean4_Standalone_Deliverables
lake build
lake env lean PiPlusEDeliverables/VerifyAllAxioms.lean
```

- **Modules:** `S2_MuPiSqrt3Cert.lean`, `S3_HyperbolicERigidityCore.lean`, `S4_CoPisotFourExpCore.lean`, `A1_Clausen3F2Cert.lean`, `VerifyAllAxioms.lean`
- **Programmatic Axiom Gate (`Lean.collectAxioms`):** **`198` theorems audited** (`133` public, `65` private), **`FORBIDDEN_HITS = 0`** (0 `sorryAx`, 0 `Classical.choice`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`), **0 errors, 0 warnings**.
- For the full cross-repository audit covering `gemma-revision` (15 files), `paie` / `pi_plus_e_lean` (40 modules, 839 audited theorems), and all 45/45 standalone deepwater `.lean` files (106 total files across the full program), see [`06_Lean4_Master_Catalog/LEAN4_AUDIT_AND_DELIVERY_CATALOG.md`](06_Lean4_Master_Catalog/LEAN4_AUDIT_AND_DELIVERY_CATALOG.md).

---

## Additional Packaged Research Assets

- **[`05_TierA_Standalone_Results/`](05_TierA_Standalone_Results/)**: Six self-contained reproducible folders (`A1`–`A6`) covering Clausen Phase 9/24 archives, positive-characteristic Carlitz function-field theorems (A28–A60), cross-world Mahler $w_1=1, w_2\ge 5.0$ independence, bilateral $E+G$ effective denominator ladder, arithmetic gems (complex Hurwitz $(1-i)e$, genus-$g$ Siegel multipoint Lie-ratio barrier, $q_m^m+q_m=1$ resonance), and the Dec 6 certified $10^{250}$ lattice exclusion theorem. All 15/15 bundled scripts verified `EXIT 0`.
- **[`07_Memos_and_Barrier_Atlas/`](07_Memos_and_Barrier_Atlas/)**: All four archived research memos, the Tier-B Structural Barrier Atlas (Walls #10–#53), the full cross-thread audit inventory, and a read-only ledger snapshot.
- **[`README_DELIVERY_MANIFEST.md`](README_DELIVERY_MANIFEST.md)**: Detailed Chinese/English delivery manifest.

---

## One-Click End-to-End Verification

Requirements: Python 3.11+ with `mpmath`, `sympy`, `numpy` (plus `python-flint==0.9.0` for the optional 4 Arb scripts in `01_S1_ChowlaSelberg_Unscaled`), and Lean 4.16.0 (`lake`).

```powershell
powershell -ExecutionPolicy Bypass -File .\REPRODUCE_ALL.ps1
```
