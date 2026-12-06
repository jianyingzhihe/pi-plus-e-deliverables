# Tier S1 Delivery Summary — Irrationality Measures for Unscaled Chowla–Selberg Gamma Quotients

**Evidence Class**: `[T]` (Complete manuscript + Arb/FLINT exact/ball certificates + pure-`Init` Lean 4.16.0 formalization)  
**Author**: Wenkang Wei  
**Deliverable Root**: `01_S1_ChowlaSelberg_Unscaled\`  
**Primary Manuscripts**:
- `Wei-Chowla-Selberg-gamma-quotients.pdf` (final delivery PDF)
- `paper/main.pdf` & `paper/*.tex` (full LaTeX source: `main.tex`, `opening.tex`, `transfer.tex`, `denominators.tex`, `periods.tex`, `values.tex`, `references.tex`)

---

## 1. Main Theorem — Nine Unscaled Chowla–Selberg Bounds (Table 1)

For a negative fundamental discriminant $d$ with class number $h(d)$ and root-of-unity count $w(d)$, define the unscaled Chowla–Selberg gamma quotient:
$$\mathrm{CS}(d) := \left(\prod_{r=1}^{|d|} \Gamma\!\left(\frac{r}{|d|}\right)^{\left(\frac{d}{r}\right)}\right)^{\frac{w(d)}{2 h(d)}}.$$

Using Gauss continued fractions at algebraic singular moduli $j$ of non-maximal and maximal orders $D$, together with field-norm elimination of algebraic scaling factors, prime-residue denominator bounds, and multi-embedding cancellation across selected embeddings $S$, Table 1 proves the following 9 strict upper bounds:

| Fundamental $d$ | Order $D$ | Selected Embeddings $S$ | Strict Upper Bound $\mu(\mathrm{CS}(d)) <$ | Comparison vs. Cohen–Zudilin (`arXiv:2510.00215`, 2025) | Cross-Reference (Route 2 Phase 9, Tier A1) |
| :---: | :---: | :---: | :---: | :--- | :--- |
| **$-4$** | $-64$ | $1, 2$ | **`11.9177`** | First explicit unscaled bound (CZ gives scaled version only) | Pure-$\mathbb{Q}$ Level-4 Clausen pushes to $\le 11.6361$ |
| **$-8$** | $-288$ | $1, 2$ | **`13.9626`** | First explicit unscaled bound (CZ gives scaled $\sqrt{6}\,\mathrm{CS}(-8)$) | — |
| **$-11$** | $-99$ | $1$ | **`8.3461`** | CZ continued fraction diverges (no bound) | — |
| **$-88$** | $-352$ | $1, 2$ | **`12.9335`** | First explicit unscaled bound (CZ gives scaled version only) | — |
| **$-51$** | $-51$ | $1, 2$ | **`13.8448`** | **187× improvement** over CZ `2598.6` | Phase 9 Level-3 pushes to $\le 8.3967$ |
| **$-40$** | $-40$ | $1, 2$ | **`12.1489`** | Improves CZ `12.607` | Phase 9 Level-2 pushes to $\le 9.1508$ |
| **$-115$** | $-115$ | $1$ | **`8.0720`** | Complete unscaled table entry | — |
| **$-235$** | $-235$ | $1$ | **`6.6279`** | Complete unscaled table entry | — |
| **$-427$** | $-427$ | $1, 2$ | **`4.8091`** | Complete unscaled table entry | — |

---

## 2. Live Verification & Reproduction Commands

### Verified Live During Packaging (2026-12-06, Windows / Python 3.14 stdlib only)
Executed inside `01_S1_ChowlaSelberg_Unscaled\`:
```powershell
python certificates\cs4_bound.py
```
- **Exit Code**: `0` (`0.27 s`)
- **Output**:
  ```text
  6.3986 < E1-B2; 11.91766864 < exponent < 11.91766866 < 11.9177
  ```
- **Dependencies**: Python standard library ONLY (independent second enclosure of the order $-64$ transfer constant).

### Full Arb/FLINT Certificate Suite (Requires `python-flint==0.9.0`)
The remaining four certificate scripts use Arb ball arithmetic via `python-flint` (not installed in the base `C:\Python314` packaging environment; verified previously in the Python 3.13 + `python-flint==0.9.0` build environment):
```powershell
python -m pip install python-flint==0.9.0
python certificates/order_bounds.py        # Encloses transfer constants for all 9 rows + candidates (needs python-flint)
python certificates/quadratic_periods.py   # Certifies quadratic period identities via exact modular polynomials (needs python-flint)
python certificates/conductor_periods.py   # Certifies non-maximal conductor period identities (needs python-flint)
python certificates/check_gamma_values.py  # Independent 150-digit direct Gamma product check at 30 embeddings (needs python-flint)
```

### Manuscript Build
```powershell
cd paper
pdflatex main.tex
pdflatex main.tex
```

---

## 3. Lean 4.16.0 Formalization Status

- **Toolchain**: `leanprover/lean4:v4.16.0` (`lean-toolchain`), pure Lean standard library (`Init` only; zero Mathlib, zero external Lake packages in `lake-manifest.json`).
- **Build cache**: `.lake/` was intentionally excluded from this portable delivery bundle. To rebuild locally with Lean 4.16.0 installed:
  ```powershell
  lake build
  ```
- **Machine-checked modules included in this bundle**:
  - `CS4Measure/` (`Basic.lean`, `ModularD64.lean`, `GaussCFCasoratian.lean`, `PrimeIntervals.lean`, `IrrationalityExclusion.lean`, `CertifiedConstants.lean`, `VerifyAxioms.lean`): quadratic norm arithmetic in $\mathbb{Z}[\sqrt{2}]$ at order $-64$, nonvanishing even-convergent Casoratian determinant, all four mod-$12$ prime-residue inequalities, and conditional transfer theorems `CS4_irrationality_measure_le_11_9177` and `CS4_irrationality_measure_trivial_lcm_le_22_5679`.
  - `QuadraticPeriod51.lean`: level-$3$ modular equation, simple branches, and cleared period ratio & product identities at order $-51$.
  - `QuarticPeriod8.lean`: cleared period identity at both selected embeddings of order $-288$, including modular equations and nonzero partial derivatives.
  - `VerifiedExtensions/` (`D288BiquadCertificate.lean`, `D51CompleteCertificate.lean`, `GeneralNormTransfer.lean`, `VerifyExtensionAxioms.lean`): biquadratic norm & modular identities at $-288$, second-derivative identity at $-51$, and generic degree-$h$ norm transfer.
- **Honest scope boundary**: Lean 4 covers all algebraic, norm, Casoratian, modular-polynomial, and prime-residue inequalities plus the conditional transfer deduction; the analytic Euler-integral / Wronskian estimates and full 9-row Arb interval enclosures reside in `paper/*.tex` and `certificates/*.py`.
