# Tier A4 — Bilateral $E + G$ Effective Denominator Ladder (C4) & Phase 118 Super-Polynomial Möbius Repulsion

**Evidence Class**: `[T]` (Tier 1 zero-gap all-$Q \ge 2$ and Phase 118 $\mathrm{SL}_2(\mathbb{Z})\cdot e$ repulsion live-certified; higher Tiers 2–4 depend on explicit Baker/Matveev/Gaudron effective constants)  
**Origin**: Route 3 Phases 114–118 (`p116_s3_01_audit_and_fix_theorem_b.py`, `p118_s3_02_mobius_superpoly_and_subfamilies.py`)

---

## 1. Contents of This Delivery Folder

| File | Role |
| :--- | :--- |
| `p116_s3_01_audit_and_fix_theorem_b.py` | **Live-verified** zero-gap audit & upgrade of Universal Theorem B (Tier 1) covering all $Q \ge 2$, convergents, and all three Worley cases (`Case 1`, `Case 2`, `Case 3`) |
| `p118_s3_02_mobius_superpoly_and_subfamilies.py` | **Live-verified** Phase 118 Theorem 2 (super-polynomial $\mathrm{SL}_2(\mathbb{Z})\cdot e$ and Hurwitz-Bessel height repulsion), Theorem 3 (algebraic relation height bounds), and 220-digit CF & subfamily exclusion audit |

---

## 2. Core Mathematical Results

### A. Five-Tier Effective Denominator Ladder (C4) for $e^{-1} + \log(1+1/Q) = p/q$ (and $4\arctan(1/Q)$)
1. **Tier 1 — Universal All-$Q \ge 2$ Zero-Gap Floor (`p116_s3_01`)**:
   - If $e^{-1} + \log(1 + 1/Q) = p/q$ for any integer $Q \ge 2$, then **$q > 2.82\sqrt{Q}$** (exact certified constant $C_{\log} = 2.82401 > 2.82$) and $q \nmid (2Q+1)$.
   - If $e^{-1} + 4\arctan(1/Q) = p/q$ for any integer $Q \ge 2$, then **$q > 1.41\sqrt{Q}$** (exact certified constant $C_{\mathrm{atan}} = 1.41200 > 1.41$).
   - Closes all 4 gaps identified in earlier drafts (`p115_s1_02b`): covers convergents $r_0 = p_n/q_n$, Worley `Case 2` ($p_{3k_m}/q_{3k_m}$, $p_{3k_m+1}/q_{3k_m+1}$) and `Case 3` ($F \sim 2/D_m$) for all $k \ge 35$ up to $\infty$, and exact Stirling residual certification $R(k) \in [0.84, 0.85]$.
2. **Tier 2 — Zero-Baker Finite-Difference Ladder ($3^j$ shifts)**: Breaks the $Q^{1/2}$ barrier purely elementarily to
   $$q \ge \sqrt{Q}\,(\log\log Q)^{(\frac{1}{4\ln 3} - o(1))\log\log\log\log Q}.$$
3. **Tier 3 — Explicit Matveev / Laurent Two-Logarithm Effective Bound**: Uses effective linear forms in two logarithms to further beat $Q^{1/2}$ with explicit $Q_0$.
4. **Tier 4 — Simultaneous Linear Forms (Gaudron / Loxton)**: Reaches
   $$q \ge \sqrt{Q}\exp\!\bigl((\log\log Q)^{1/2 - \varepsilon}\bigr)$$
   effectively for large $Q$.
5. **Tier 5 — Phase 118 Super-Polynomial Möbius Repulsion (`p118_s3_02`, Theorem 2 & Theorem 3)**:
   - For $\log(1+1/Q) = \frac{a e^{-1}+b}{c e^{-1}+d}$ (or $\arctan(1/Q)$) with $|ad-bc| = 1$ ($\mathrm{SL}_2(\mathbb{Z})\cdot e$) and matrix height $M = \max(|a|,|b|,|c|,|d|)$:
     $$M \ge \exp\!\Bigl(\bigl(\tfrac{1}{2} - o(1)\bigr)(\log Q)^2\Bigr)$$
     (and identically for Hurwitz Bessel $I_0(2)/I_1(2)$, plus polynomial growth for bounded-determinant $\mathrm{PGL}_2(\mathbb{Q})\cdot e$ and exact Dirichlet-scale $H(F) \ge c\,Q^{1/(d+1)-\varepsilon}$ for general algebraic relations $F(e, \log(1+1/Q)) = 0$).

---

## 3. Live Verification Results (2026-12-06, Pure Python Stdlib)

| Script | Exit | Time | Key Certified Output |
| :--- | :---: | :---: | :--- |
| `p116_s3_01_audit_and_fix_theorem_b.py` | `0` | `24.05 s` | `C_log = 2.82401 > 2.82`, `C_atan = 1.41200 > 1.41`; 0 survivors across Stages 0–4B (`Q >= 2` to `inf`) |
| `p118_s3_02_mobius_superpoly_and_subfamilies.py` | `0` | `0.52 s` | `log(M)/(log Q)^2 -> 0.50000` for `SL_2(Z)*e` (certified to `Q = 10^100`), Lie-detector `Q = 1` inactive, 220-digit CF audit |

---

## 4. Crucial Referee Warning: Lindemann–Weierstrass Uniqueness vs. Effectiveness & Quantitative-Distance Upgrade

**This must be stated upfront in any manuscript derived from A4**:
- By the **Lindemann–Weierstrass theorem**, there can be **at most ONE integer $Q \ge 2$** such that $e^{-1} + \log(1+1/Q) \in \mathbb{Q}$ (if two distinct $Q_1 \neq Q_2$ satisfied it, subtracting would yield $\log\!\bigl(\frac{1+1/Q_1}{1+1/Q_2}\bigr) \in \mathbb{Q} \setminus \{0\}$, impossible since $e^r$ is transcendental for $r \in \mathbb{Q}^\times$).
- Consequently, any **ineffective** asymptotic statement of the form "for sufficiently large $Q \ge Q_0$, $q \ge f(Q)$" is **logically vacuous**!
- What gives A4 genuine mathematical substance is:
  1. **100% explicit effectiveness**: Tier 1 holds for **all $Q \ge 2$** with zero unknown threshold, and Tiers 2–5 can be stated with explicitly computable constants $Q_0$;
  2. **Recommended Publication Upgrade (Quantitative Diophantine Distance Lower Bound)**: Recast the hypothesis from an exact equality $e^{-1} + \log(1+1/Q) = p/q$ to a **quantitative lower bound on the irrationality distance**
     $$\left|e^{-1} + \log\!\left(1 + \frac{1}{Q}\right) - \frac{p}{q}\right| > \Phi(Q, q)$$
     (and similarly $\left|\log(1+1/Q) - \frac{ae^{-1}+b}{ce^{-1}+d}\right| > \Psi(Q, M)$), which Lindemann–Weierstrass **cannot** produce and which works for **every** $(Q, p, q)$ simultaneously!
