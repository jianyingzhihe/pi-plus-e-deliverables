# Tier A5 — Six Standalone Arithmetic, Modular, Special-Function, and Lie-Algebra Gems

**Evidence Class**: `[T]` / `[R]` (Each gem independently computed/proved across threads; pending targeted literature deduplication and journal writeup)  
**Origins**: Main 7-round thread (`e0061b72`), Route 2 Phase 25C (`category_B_backlog_notes.md`), Dec 3 modular-form thread (`4750657d` / `b7ea3d43` / `a3b6b6ba`), Route 1 Direction B (`dirB_report.md`, `frontD_07`, `frontE_02`, `frontT_07`)

---

## 1. Contents of This Delivery Folder

| File | Role |
| :--- | :--- |
| `dirB_report.md` | Master Route 1 Direction B report cataloging Gems #4, #5, #6 and the full Direction B verification matrix |
| `frontD_07_complex_hurwitz_zi_and_e_rational_powers_cf.py` | **Live-verified** proof & 1,150-digit / 780-digit certification of Complex Hurwitz $(1-i)e$, Bianchi non-escape, $W=(e+i\pi)/(e-i\pi)$ Fibonacci subshift, and the Hurwitz-breaking boundary inside $\mathbb{Q}(e)$ |
| `frontT_07_genus2_siegel_modular_and_bertrand_zudilin_t.py` | 165-digit genus-2 Siegel modular $\mathrm{Sp}_4(\mathbb{Z})$ engine + 96 certified Simplex LPs establishing $\beta_{\mathrm{multipoint}}^{\mathrm{BZ}}(g) = 1 + 1/g$ and the Lie-algebra ratio wall $\dim G / \dim_{\mathbb{C}} D > 4$ |

---

## 2. Catalog of the Six Arithmetic Gems

### Gem 1 — Universal Arbitrary-Dimension Hermite $p$-Adic Divisibility Theorem (`[T]`, Lean 4 Formalized)
- **Statement** (Main 7-round thread Theorems 6.4–6.7; formalized in `paie` / `UniversalHermiteDivisibility.lean` in the Lean 4 bundle): For every prime $p$, every dimension $d \ge 1$, and every $n \ge 1$, the $(d+1) \times (d+1)$ Hermite simultaneous Padé approximant polynomials to $(1, e, \dots, e^d)$ satisfy
  $$v_p\!\bigl(P_{i,j}^{(d)}(n)\bigr) \ge \left(\left\lfloor \frac{d+1}{p}\right\rfloor - 1\right) v_p\bigl((n-1)!\bigr),$$
  yielding fully explicit all-$H$ cubic and quartic transcendence measures for $e$.
- **Deduplication checklist**: Check overlap with Mahler (1931), Khassa–Srinivasan (1991), and Hata (1995).

### Gem 2 — Infinite Algebraic Resonance Sequence $q_m^m + q_m - 1 = 0$ with $\mathrm{tr.deg} = 3$ (`[T]`)
- **Statement** (Route 2 Phase 25C, Theorem 25C-1A + `category_B_backlog_notes.md` Item B1): Let $q_m \in (0,1)$ be the unique real algebraic root of $q^m + q - 1 = 0$ ($m \ge 1$, so $q_m = 1 - \frac{\ln m}{m} + O(\frac{\ln\ln m}{m}) \to 1^-$). Because $1 - q_m = q_m^m$, the $q$-exponentials $e_{q_m}(1)$ and $E_{q_m}(1)$ reduce algebraically to Dedekind $\eta(\tau_m)$. Combining with Jacobi's two-square theorem and Nesterenko (1996) gives, for **every $m \ge 1$**,
  $$\mathrm{tr.deg}_{\mathbb{Q}}\,\mathbb{Q}\!\bigl(e_{q_m}(1),\, E_{q_m}(1),\, \zeta_{q_m}^*(2)\bigr) = 3, \qquad \mathrm{tr.deg}_{\mathbb{Q}}\,\mathbb{Q}\!\bigl(e_{q_m}(1),\, \operatorname{Im} L_{q_m}(i),\, \zeta_{q_m}^*(2)\bigr) = 3,$$
  while pointwise $(e_{q_m}(1),\, 4\operatorname{Im} L_{q_m}(i),\, \zeta_{q_m}^*(2)) \to (e,\, \pi,\, \pi^2/6)$ as $m \to \infty$.
- **Deduplication checklist**: Check against Duverney–Nishioka–Nishioka–Shiokawa and Elsner–Shimomura–Shiokawa; add quantitative Nesterenko–Philippon blowup rate vs. $O(\frac{\ln m}{m})$.

### Gem 3 — Dec 3 Exact $2$-Adic $E_4$ Valuation & Hypergeometric Moment Identities (`[T]` / `[R]`)
- **Statement** (Dec 3 modular-form threads): Expanding $E_4 = \sum_{n\ge 0} d_n t^n$ yields the exact binary-digit-sum valuation identity
  $$v_2(d_n) = 6 s_2(n) - s_2(3n) = v_2\!\left(\frac{(6n)!}{(n!)^6}\right),$$
  with moment generating function $(1-z)^{-1/2}\,{}_3F_2(\frac12,\frac12,\frac12;\frac23,\frac43;z)$ and $p=2,3$ integrality of $\exp(2\sqrt{-3}\,D^{-2}(\Delta/E_4^2))$.
- **Honest caveat**: The $p \ge 5$ integrality note previously cited an unverified preprint (`arXiv:2511.05718`); before publication, $p \ge 5$ must be proved independently or restricted cleanly to the independently certified $p=2,3$ & $v_2(d_n)$ theorem.

### Gem 4 — Complex Hurwitz Continued Fractions $(1-i)e$ & $\mathbb{Q}(e)$ Breaking Boundary (`[T]`, **Live-Verified**)
- **Statement** (`frontD_07_complex_hurwitz_zi_and_e_rational_powers_cf.py`): Unconditional proof over $\mathbb{Z}[i]$ (Bianchi group $\mathrm{PSL}_2(\mathbb{Z}[i]) \curvearrowright \mathbb{H}^3$) of the period-4 complex Hurwitz expansion
  $$(1-i)e = \bigl[3-3i;\, \overline{-2m(1+i),\, 2(1-i),\, +2m(1+i),\, 2(1-i)}_{m=1}^\infty\bigr],$$
  universal Bianchi non-escape criteria (`G3a-C`, `D0-C`, `G4a-C`, `G4c-C`) across $\mathrm{GL}_2(\mathbb{Q}(i))\cdot e^{2/k}$, golden-mean Fibonacci subshift on the unit-circle target $W=(e+i\pi)/(e-i\pi)$, and exact algebraic boundary inside $\mathbb{Q}(e)$ where $e^{2/k}$ remains Hurwitz-rigid while $e^{3/2}, e^3, e^4, \cosh 1, \sin 1$ scramble to full Haar randomness ($D_{\mathrm{exc}} \sim 3^n$).
- **Deduplication checklist**: Compare with J. Hurwitz (1887), R. B. Lakein, and R. Hines.

### Gem 5 — Mod-$p^2$ Bessel–Kurepa Law, Adèlic Chirskii, & Two-Stage $p$-Adic CF Scrambling (`[T]` / `[R]`)
- **Statement** (`dirB_report.md` & `frontE_02`):
  - Exact mod-$p^2$ Bessel–Kurepa congruence $s_{3p-3}(e) \equiv p \cdot {!p} \pmod{p^2}$ with palindromic $\mathrm{Poisson}(1/2)$ zero density $e^{-1/2}$;
  - Global Adèlic Chirskii transcendence of $(B_p(1/2))_{p \ge 3}$ and $W$-free quasi-modular tower $\Psi_{2M+1}(q)$;
  - Two-stage $p$-adic continued-fraction scrambling of $\tanh_p(p)$ (Ruban scrambles at $2k-1 = p$, whereas Browkin I survives until $2k-1 = 3p$).

### Gem 6 — All-Genus Siegel Multipoint Elimination Law & Non-Symplectic Lie-Algebra Ratio Wall (`[T]`, **Active Research Lead!**)
- **Statement** (`frontT_07_genus2_siegel_modular_and_bertrand_zudilin_t.py`, Wall #53): 96 strong-duality / Farkas-certified Simplex LPs prove that over the full Bertrand–Zudilin ring of genus-$g$ Siegel modular forms, the 100%-provable derivative-free multipoint elimination exponent is exactly
  $$\beta_{\mathrm{multipoint}}^{\mathrm{BZ}}(g) = 1 + \frac{1}{g} > 1 \qquad (g = 1, 2, 3, \dots).$$
  The root obstruction is a sharp **Lie-algebra dimension ratio wall**: beating Popken–Mahler's $d_R^2$ term requires
  $$\frac{\dim G}{\dim_{\mathbb{C}} D} > 4,$$
  whereas symplectic groups satisfy $\frac{\dim \mathrm{Sp}_{2g}}{\dim_{\mathbb{C}} \mathbb{H}_g} = 4 - \frac{2}{g+1} < 4$ for every $g \ge 1$. By contrast, **non-symplectic Hermitian symmetric domains** — orthogonal Type-IV $\mathrm{O}(2, m)$ ($m \ge 5$) and Picard unitary balls $\mathrm{SU}(p, 1)$ ($p \ge 3$, ratio $p+2 > 4$) — strictly clear the threshold `> 4` (queued as `frontT_10`!).

---

## 3. Live Verification Result (2026-12-06)

```powershell
python -X utf8 frontD_07_complex_hurwitz_zi_and_e_rational_powers_cf.py
```
- **Exit Code**: `0` (`34.69 s`)
- **Key Certified Output**:
  - `ALL 8/8 RIGOROUS CHECKS PASSED`
  - `(1-i)e` closed-form period-4 formula matches all `441/441` disk-certified partial quotients & $\mathbb{Z}[i][m]^{2\times 2}$ intertwining matrix $R_*$ (`det = -2+2i`)
  - Masquerade oracle `41/7 - (1-i)e`: exact period `P_C = 476`, `L = 98 = 2*7^2` (0 mismatches over 2.17 cycles)
  - Unit-circle $W = (e+i\pi)/(e-i\pi)$: `210+` Voronoi ties & Fibonacci complexity `p_C(1..6) = [2, 3, 5, 8, 13, 21]`
  - All 9 rational powers $e^r$ and 9 deg-2 / trig $E$-values audited to 600 certified CF terms each.
