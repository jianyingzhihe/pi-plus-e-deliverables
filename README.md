# Diophantine Measures, Hyperbolic $E$-Value Rigidity, Mahler Independence, and Formal Verification Deliverables (`v2`)

**Author:** Wenkang Wei (`yizhilouyi@mail.ustc.edu.cn`)  
**Repository:** **12 standalone certified manuscripts** (9 full research papers + 1 empirical formal-verification methodology paper + 2 pure-math short notes, all PDF + LaTeX source), outward-rounded interval-arithmetic certificates (`mpmath.iv` / `python-flint`), an **8-module pure-`Init` Lean 4.16.0 formalization library (`413` audited theorems, `FORBIDDEN_HITS = 0`, zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`)**, six Tier-A reproducible result packages, and the complete structural barrier atlas & research memos from the $\pi + e \notin \mathbb{Q}$ deepwater program.

> **Honest Scope Note:** The core open problem $\pi + e \notin \mathbb{Q}$ itself remains unconditionally open and is not claimed proved here. Every theorem in the twelve standalone manuscripts below is an independently audited, unconditional mathematical result extending existing published literature, breaking standing peer-reviewed records, or establishing exact structural barriers. Generative AI tools assisted with derivations, software, formalization, and manuscript preparation.

---

## Twelve Standalone Certified Manuscripts

| # | Directory | Manuscript (PDF) | Core Unconditional Theorem / Record | Machine & Interval Verification |
| :-: | :--- | :--- | :--- | :--- |
| **1** | [`01_S1_ChowlaSelberg_Unscaled`](01_S1_ChowlaSelberg_Unscaled/) | [`Wei-Chowla-Selberg-gamma-quotients.pdf`](01_S1_ChowlaSelberg_Unscaled/Wei-Chowla-Selberg-gamma-quotients.pdf) | Unscaled irrationality measures for 9 Chowla–Selberg gamma quotients (`CS(-4) < 11.9177`, `-8 < 13.9626`, `-11 < 8.3461`, `-88 < 12.9335`, `-51 < 13.8448`, `-40 < 12.1489`, `-115`, `-235`, `-427`), advancing Cohen–Zudilin (`arXiv:2510.00215`) | `python-flint` Arb + stdlib `cs4_bound.py` + 15-file Lean 4.16.0 (`CS4Measure` + `VerifiedExtensions`) |
| **2** | [`02_S2_MuPiSqrt3_Record_4p2172`](02_S2_MuPiSqrt3_Record_4p2172/) | [`paper_mu_pi_sqrt3.pdf`](02_S2_MuPiSqrt3_Record_4p2172/paper_mu_pi_sqrt3.pdf) (12 pp.) | **11-Year World Record $\mu(\pi/\sqrt{3}) \le 4.21720352$**, beating Androsenko (2015)'s `4.2304648579...` via 5D negative parameter $X=(0,32,-1), Y=(50,66,98)$ | `certify_mu_pi_sqrt3_iv.py` (2,629 outward-rounded `mpmath.iv` boxes, 48-digit enclosure) + Lean 4 [`S2_MuPiSqrt3Cert.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/S2_MuPiSqrt3Cert.lean) |
| **3** | [`03_S3_Hyperbolic_E_Rigidity`](03_S3_Hyperbolic_E_Rigidity/) | [`S3_hyperbolic_E_rigidity.pdf`](03_S3_Hyperbolic_E_Rigidity/S3_hyperbolic_E_rigidity.pdf) (12 pp.) | **Brody-hyperbolic affine rigidity $V(\mathbf{E}) = V(\overline{\mathbb{Q}})$**, exact radical iff $(P(e^\alpha))^{1/d}\in\mathbf{E} \iff P=cX^kQ^d$, complete $\mathcal{R}(\xi)$ classification, $|S(\xi)|\le 2$, and cohomology-free proof of $\mathbf{E}^\times = \overline{\mathbb{Q}}^\times\exp(\overline{\mathbb{Q}})$ (beyond Fraccaro–Lapierre 2026) | `verify_S3_examples.py` + Lean 4 [`S3_HyperbolicERigidityCore.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/S3_HyperbolicERigidityCore.lean) |
| **4** | [`04_S4_CoPisot_FourExponentials`](04_S4_CoPisot_FourExponentials/) | [`S4_copisot_four_exponentials.pdf`](04_S4_CoPisot_FourExponentials/S4_copisot_four_exponentials.pdf) (10 pp.) | **All-degree unconditional co-Pisot / co-Salem Four-Exponentials Theorem** ($S < 1.382103$ 1-line Von Neumann; $S < 1.472246$ HCIZ; generalized Mahler multiplier $\kappa$; universal ceiling $3.30417$; infinite $d$-bonacci family; $p$-adic $o(N^2)$ no-go) | `verify_S4_iv.py` (50-dps `mpmath.iv`) + `test_S4_padic_widening.py` + Lean 4 [`S4_CoPisotFourExpCore.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/S4_CoPisotFourExpCore.lean) |
| **5** | [`05_A1_Clausen_3F2_Measures`](05_A1_Clausen_3F2_Measures/) | [`paper_clausen_3f2_measures.pdf`](05_A1_Clausen_3F2_Measures/paper_clausen_3f2_measures.pdf) (17 pp.) | **Universal four-level Ramanujan–Clausen ${}_3F_2$ Type I & II**: pure-$\mathbb{Q}$ $\mu_1(\mathrm{CS}(-4)) \le 11.6362$, $\mu_1(\mathrm{CS}(-19)) \le 13.2035$, $\mu_1(\mathrm{CS}(-43)) \le 5.1570$, $\mu_1(\mathrm{CS}(-67)) \le 4.3618$, $\mu_1(\mathrm{CS}(-51)) \le 8.3084$, plus explicit $\omega_2$ across $h=1,2$ | `certify_A1_clausen_iv.py` (80-dps `mpmath.iv` + 213-dps $\Gamma$-oracle) + Lean 4 [`A1_Clausen3F2Cert.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/A1_Clausen3F2Cert.lean) |
| **6** | [`08_Paper6_B1_Resonance_qm`](08_Paper6_B1_Resonance_qm/) | [`paper_B1_resonance_qm.pdf`](08_Paper6_B1_Resonance_qm/paper_B1_resonance_qm.pdf) (16 pp.) | **Infinite algebraic $q_m \to 1^-$ resonance ($q_m^m+q_m=1$)**: $\operatorname{tr.deg}=3$ for $(e_{q_m}(1), E_{q_m}(1), \zeta_{q_m}^*(2))$, Selmer disk root count, $s=2$ weight-dichotomy drop, Ljunggren degree optimality, & two-tier Nesterenko–Philippon effective blowup theorem | `verify_B1_resonance_qm.py` (500-dps, err `< 1.36e-505`) + Lean 4 [`B1_ResonanceQmCert.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/B1_ResonanceQmCert.lean) |
| **7** | [`09_Paper7_A2_Carlitz_Pellarin`](09_Paper7_A2_Carlitz_Pellarin/) | [`paper_carlitz_pellarin_rigidity.pdf`](09_Paper7_A2_Carlitz_Pellarin/paper_carlitz_pellarin_rigidity.pdf) (15 pp.) | **Positive-characteristic Carlitz/Pellarin rigidity** (strictly deduplicated vs Denis 1995 / Thakur / Pellarin): exact linear $\tau$-rank & unconditional $\overline{K}(\tilde{\pi})(t)$ rigidity ($q\ge 3$), all-$H$ $q=2$ effective measure, all-$q\ge 4$ multi-zeta super-Dirichlet approximants, & Char-0 $\leftrightarrow$ Char-$p$ mirror | `verify_paper7_carlitz.py` (113,287 zero-float assertions) + Lean 4 [`A2_CarlitzPellarinCert.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/A2_CarlitzPellarinCert.lean) |
| **8** | [`10_SideQuestB_Mahler_Log2`](10_SideQuestB_Mahler_Log2/) | [`paper_mahler_log2_independence.pdf`](10_SideQuestB_Mahler_Log2/paper_mahler_log2_independence.pdf) (11 pp.) | **Catalan–Mahler mod-2 Kempner breakthrough**: explicit linear Mahler / automatic family $\alpha_{m,Q} = F_{2^m}(1/Q)$ with exact $\mu(\alpha_{m,Q}) = 2$ ($w_1 = 1$) AND $w_2^*(\alpha_{m,Q}) \ge 2^m$ ($\forall m\ge 1, Q\ge 2$), unconditionally proving **$\log 2 + \alpha_{m,Q} \notin \mathbb{Q}$**, **$\pi + \alpha_{m,Q} \notin \mathbb{Q}$**, **$e^r + \alpha_{m,Q} \notin \mathbb{Q}$**, & full $\mathrm{GL}_2(\mathbb{Q})$-independence | `verify_sidequestB_mahler_w2.py` (9,500-dps orbits + 5,000-dps CFs) + `route-reviewer` audited + Lean 4 [`SideQuestB_MahlerW2Cert.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/SideQuestB_MahlerW2Cert.lean) |
| **9** | [`11_NegativeParam_Record_Hunt`](11_NegativeParam_Record_Hunt/) | [`paper_mu_ln2.pdf`](11_NegativeParam_Record_Hunt/paper_mu_ln2.pdf) (7 pp.) | **17-Year Peer-Reviewed Integral Record $\mu(\ln 2) \le 3.574553902326874$**, strictly improving Marcovecchio (2009)'s `3.574553902525824...` via exact $(\log N)/N$ perturbation ($C_{\log} = +1/84 > 0$, $N = 25{,}754{,}303$), plus complete 5-target negative-param & $\mu(\pi)$ 35,189-polynomial Cartier audit ([report](11_NegativeParam_Record_Hunt/NEGATIVE_PARAM_RECORD_HUNT_REPORT.md)) | `certify_mu_ln2_iv.py` (65-dps `mpmath.iv`, `FP=0` across 126 primes) + Lean 4 [`MuLn2Record.lean`](06_Lean4_Standalone_Deliverables/PiPlusEDeliverables/MuLn2Record.lean) |
| **10** | [`12_Methodology_and_ShortNotes`](12_Methodology_and_ShortNotes/) | [`paper_ai_math_verification_methodology.pdf`](12_Methodology_and_ShortNotes/paper_ai_math_verification_methodology.pdf) (8 pp.) | **Auditing AI-Assisted Diophantine Proofs**: dual-oracle lie detectors, three-layer verification stack, forensic autopsy of 11 genuine hidden bugs caught & repaired across S2/A1, and honest substance taxonomy of our 110-file Lean 4 corpus | `verify_paper8_audit_metrics.py` (`python -W error`, `EXIT 0`) |
| **11** | [`12_Methodology_and_ShortNotes`](12_Methodology_and_ShortNotes/) | [`shortnote_siegel_lie_wall_and_jossen.pdf`](12_Methodology_and_ShortNotes/shortnote_siegel_lie_wall_and_jossen.pdf) (9 pp.) | **Short Note 1**: Genus-$g$ Siegel multipoint elimination ($\beta_{\mathrm{multipoint}}^{\mathrm{BZ}}(g) = 1 + 1/g$) & Lie-algebra ratio barrier $\dim G/\dim_{\mathbb{C}} D > 4$, exact $5\times 5$ Stokes zero cross-block decoupling, & 220-digit Lambert-$W$ countermodel to Jossen `(J1)+(J2)` | `verify_shortnote1.py` (`python -W error`, `EXIT 0`) |
| **12** | [`12_Methodology_and_ShortNotes`](12_Methodology_and_ShortNotes/) | [`shortnote_effective_bilateral_EG_distance.pdf`](12_Methodology_and_ShortNotes/shortnote_effective_bilateral_EG_distance.pdf) (8 pp.) | **Short Note 2**: Unconditional effective quantitative Diophantine distance lower bounds for $e^{-1}+\log(1+1/Q)$ and $e^{-1}+4\arctan(1/Q)$ ($\forall Q \ge 2$, immune to Lindemann–Weierstrass uniqueness) + super-polynomial Möbius distance bounds | `verify_shortnote2_quantitative_EG.py` (`python -W error`, `EXIT 0`) |

---

## Pure-`Init` Lean 4.16.0 Formalization (`06_Lean4_Standalone_Deliverables`)

The unified standalone Lean 4.16.0 project [`PiPlusEDeliverables`](06_Lean4_Standalone_Deliverables/) requires **zero Mathlib** and compiles offline in seconds:

```sh
cd 06_Lean4_Standalone_Deliverables
lake build
lake env lean PiPlusEDeliverables/VerifyAllAxioms.lean
```

- **8 Modules:** `S2_MuPiSqrt3Cert`, `S3_HyperbolicERigidityCore`, `S4_CoPisotFourExpCore`, `A1_Clausen3F2Cert`, `B1_ResonanceQmCert`, `A2_CarlitzPellarinCert`, `SideQuestB_MahlerW2Cert`, `MuLn2Record` + programmatic gate `VerifyAllAxioms`.
- **Programmatic Axiom Gate (`Lean.collectAxioms`):** **`413` theorems audited** (`272` public, `141` private), **`FORBIDDEN_HITS = 0`** (**0 `sorryAx`, 0 `Classical.choice`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`**), **0 errors, 0 warnings**.
- For the cross-repository audit of `gemma-revision` (15 files), `paie`/`pi_plus_e_lean` (40 modules, 839 audited theorems), and all 45/45 standalone deepwater `.lean` files, see [`06_Lean4_Master_Catalog/LEAN4_AUDIT_AND_DELIVERY_CATALOG.md`](06_Lean4_Master_Catalog/LEAN4_AUDIT_AND_DELIVERY_CATALOG.md).

---

## Additional Packaged Research Assets

- **[`05_TierA_Standalone_Results/`](05_TierA_Standalone_Results/)**: Six self-contained reproducible folders (`A1`–`A6`) including the Dec 6 certified $10^{250}$ lattice exclusion theorem (`15/15` scripts `EXIT 0`).
- **[`07_Memos_and_Barrier_Atlas/`](07_Memos_and_Barrier_Atlas/)**: All four archived research memos, the Tier-B Structural Barrier Atlas (Walls #10–#53), the full cross-thread audit inventory, and a read-only ledger snapshot.
- **[`README_DELIVERY_MANIFEST.md`](README_DELIVERY_MANIFEST.md)**: Detailed Chinese/English delivery manifest.

---

## One-Click End-to-End Verification

Requirements: Python 3.11+ with `mpmath`, `sympy`, `numpy` (plus `python-flint==0.9.0` for the optional 4 Arb scripts in `01_S1_ChowlaSelberg_Unscaled`), and Lean 4.16.0 (`lake`).

```powershell
powershell -ExecutionPolicy Bypass -File .\REPRODUCE_ALL.ps1
```
