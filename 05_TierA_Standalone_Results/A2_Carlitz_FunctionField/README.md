# Tier A2 — Positive-Characteristic Carlitz Function-Field Theorems (A28–A60)

**Evidence Class**: `[T]` (Exact zero-float $\mathbb{F}_q[\theta]$ / $\mathbb{F}_q((T^{-1}))$ symbolic proofs + Lean 4 algebraic layer; **pending systematic literature deduplication**)  
**Origin**: Route 1 Direction A (`route1_dirA_work`, Rounds 13–28)

---

## 1. Contents of This Delivery Folder

| File | Role |
| :--- | :--- |
| `route1_dirA_report.md` | Comprehensive Route 1 Direction A research report indexing Theorems A1–A61 & Walls #1–#51 |
| `dirA_27_carlitz_bilinear_and_lowdeg_proof.py` | **Live-verified** exact $\mathbb{F}_q[\theta]$ verification of Theorem A28 (bilinear/low-degree independence of $\{1, \tilde{\pi}, e_C(1), \tilde{\pi} e_C(1)\}$ over $\mathbb{F}_2(\theta)$ + effective measure) |
| `dirA_50_carlitz_pellarin_lseries_a53_and_jordan_tower_wall42.py` | **Live-verified** exact $\mathbb{F}_q[t]((u))$ verification of Theorem A53 (Pellarin $L$-series + coupled Hasse–Schmidt Jordan $\tau$-tower) & Wall #42 (infinite $\tau$-rank + exact iff Carlitz–Schanuel equivalence) |
| `dirA_57_carlitz_simultaneous_type2_a60_and_q2_wall50.py` | **Live-verified** exact $\mathbb{F}_q[\theta]$ verification of Theorem A60 (all-$q \ge 3$ closed-form Type-II simultaneous approximants $M_{n,m}$ giving $\omega_{\mathrm{sim}}(\tilde{\pi}^{q-1}, e_C(1)) \ge (q-2)/2$) & Wall #50 ($q=2$ Dirichlet wall) |

---

## 2. Theorem Index (A28–A60 Highlights)

- **Theorems A28–A29** (`dirA_27`): Unconditional $\mathbb{F}_2(\theta)$-linear independence of $\{1, \tilde{\pi}, e_C(1), \tilde{\pi} e_C(1)\}$ with explicit effective irrationality measure
  $$|(\tilde{\pi} + e_C(1)) - R/S|_\infty \ge 2^{-(H + (H+1)^2(8\lfloor\log_2(H+1)\rfloor + 6) - 4)}.$$
- **Theorems A30–A48**: All-$q \ge 2$ total-degree $\le q$ independence of $(\zeta_C(s), e_C(1))$, Frobenius-power and unbounded digit-box ($S + d \le q$) duality, and elementary prime-repunit multizeta $\times\, e_C(1)$ linear independence.
- **Theorem A53 & Wall #42** (`dirA_50`): Coupled Hasse–Schmidt Jordan $\tau$-tower $\mathcal{D}_q(\partial_t^{(m)} f_1) = \partial_t^{(m-1)} f_1$ defined purely over $\mathbb{F}_q[\theta, t]$ with $\partial_t^{(m)} f_1(0) = e_C(1/\theta^{m+1})$. Proves unconditionally that $f_1(t)$ and all $\partial_t^{(m)} f_1(t)$ have **infinite $\tau$-rank** over $\overline{\mathbb{F}_q(\theta)}(t)$, and establishes the exact equivalence for every $\tau$-stable subfield $F \supset \mathbb{F}_q(\theta)$:
  $$e_C(1) \text{ transcendental over } F \iff f_1(t) \text{ is }\tau\text{-transcendental over } F(t).$$
- **Theorems A56, A60** (`dirA_53`, `dirA_57`): All-$q$ signed Carlitz paperfolding matrix theorem ($\mu(e_C(1)) = q$); closed-form common multiple $M_{n,m} = D_m [m]^{q-2}(L_n/L_m)^{q-1}$ of degree $q^{n+1} + (m-2)q^m$ proving unconditionally for all $q \ge 3$ the super-Dirichlet simultaneous exponent $\omega_{\mathrm{sim}}(\tilde{\pi}^{q-1}, e_C(1)) \ge (q-2)/2$.

---

## 3. Lean 4 Formalization Pointers

Located in the unified Lean 4 delivery bundle (`06_Lean4_*` / `E:\gemini\codex\pi_plus_e_lean\`):
- `Route1DirACore13.lean` through `Route1DirACore28.lean` (algebraic identities, unitriangular Frobenius back-substitution, Carlitz-Schanuel pillars, and finite-rank obstructions).

---

## 4. Live Verification Results (2026-12-06, Pure Python Stdlib)

```powershell
python dirA_27_carlitz_bilinear_and_lowdeg_proof.py
# EXIT 0 (8.06 s) — 303,032 exact zero-float assertions passed (0 discrepancies)

python dirA_50_carlitz_pellarin_lseries_a53_and_jordan_tower_wall42.py
# EXIT 0 (0.19 s) — 1,041 exact zero-float assertions passed; RREF full rank 36/36 for q=2,3

python dirA_57_carlitz_simultaneous_type2_a60_and_q2_wall50.py
# EXIT 0 (0.09 s) — 191 exact zero-float assertions passed; omega_sim >= (q-2)/2 certified
```

---

## 5. Honest Literature-Deduplication Checklist (Before Publication)

While the internal exact $\mathbb{F}_q[\theta]$ arithmetic and Lean algebraic layers are completely self-consistent, **systematic theorem-by-theorem comparison against classical and modern function-field literature is mandatory** prior to claiming priority:
- [ ] **L. I. Wade (1941, 1946)** (*Certain quantities transcendental over $GF(p^n, x)$*): check overlap with low-degree/bilinear independence of $\tilde{\pi}$ and $e_C(1)$ at $q=2$ (Theorem A28).
- [ ] **D. S. Thakur (1992, 1996, 2004 *Function Field Arithmetic*)** & **P. Bundschuh / B. de Mathan**: notably $\mu(e_C(1)) = q$ and $q=2$ continued fractions of $e_C(1)$ already appear in Thakur's literature; strip known items and isolate genuinely novel statements (candidates: Theorems A28 effective measure, A46 repunit multizeta, A53 coupled Jordan tower & iff $\tau$-transcendence, A60 closed-form $M_{n,m}$ simultaneous super-Dirichlet approximants).
- [ ] **F. Pellarin (2012 *Annals*, 2016–2024)** & **R. Perkins / B. Anglès–T. Ngo Dac–F. Tavares Ribeiro**: check Pellarin $L$-series and Anderson generating function $\tau$-independence claims in Theorem A53.
- [ ] **C.-Y. Chang & J. Yu (2007 *Annals*)**, **M. Papanikolas (2008 *Annals*)**, **G. W. Anderson–W. D. Brownawell–M. A. Papanikolas (2004 *Annals*)**: verify exact boundaries relative to the $t$-motivic ABP theorem (confirming the key structural diagnosis that $e_C(1)$ is *not* a $t$-motivic period).
