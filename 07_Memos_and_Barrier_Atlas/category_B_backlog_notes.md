# Category B Research Backlog Notes (Queued for Post-Category-A Execution)

**Recorded**: 2026-12-02 (per user direction: log Category B items for later execution, launch immediate full assault on Category A first).

---

## Item B1 (High-Priority Publishable Theorem): Infinite Algebraic $q_m \to 1^-$ Resonance Sequence Extending Theorem 25C-1A

### Core Mathematical Observation (Ready for Formal Verification & Proof)
In Phase 25 Front 25C (Theorem 25C-1A), we unconditionally proved at $q = 1/2$ that $\operatorname{tr.deg}_\mathbb{Q}\mathbb{Q}(e_{1/2}(1), E_{1/2}(1), \zeta_{1/2}^*(2)) = 3$ and $\operatorname{tr.deg}_\mathbb{Q}\mathbb{Q}(e_{1/2}(1), \operatorname{Im} L_{1/2}(i)) = 2$ by exploiting $1 - q = q$ at $q = 1/2$.

**Generalization to ALL $m \ge 1$**: Let $q_m \in (0, 1)$ be the unique real algebraic root of
$$q^m + q - 1 = 0 \qquad (m = 1, 2, 3, \dots).$$
- $m = 1$: $q_1 = 1/2$; $m = 2$: $q_2 = \frac{\sqrt{5} - 1}{2} \approx 0.618034$ (golden ratio inverse); $m = 3$: $q_3 \approx 0.682328$; asymptotically $q_m = 1 - \frac{\ln m}{m} + O\!\left(\frac{\ln\ln m}{m}\right) \to 1^-$.
- Since $1 - q_m = q_m^m$, the $q$-exponential factors algebraically into Dedekind $\eta(\tau_m)$:
  $$e_{q_m}(1) = \frac{1}{(1 - q_m; q_m)_\infty} = \frac{1}{(q_m^m; q_m)_\infty} = \frac{\prod_{j=1}^{m-1}(1 - q_m^j)}{(q_m; q_m)_\infty},$$
  $$E_{q_m}(1) = (-(1 - q_m); q_m)_\infty = \frac{(-q_m; q_m)_\infty}{\prod_{j=1}^{m-1}(1 + q_m^j)}.$$
- Simultaneously, for EVERY $|q| < 1$ (Jacobi two-square theorem & quasi-modular $E_2$):
  $$\zeta_q^*(2) = (1 - q)^2 \frac{1 - E_2(q)}{24}, \qquad \operatorname{Im} L_q(i) = \frac{1 - q}{4}\bigl(\theta_3(q)^2 + 1\bigr).$$
- Because $q_m \in (0, 1)$ is algebraic, Nesterenko's 1996 Theorem ($\operatorname{tr.deg}_\mathbb{Q}\mathbb{Q}(q, E_2(q), E_4(q), E_6(q)) \ge 3$) implies for EVERY $m \ge 1$:
  $$\operatorname{tr.deg}_\mathbb{Q}\mathbb{Q}\!\left(e_{q_m}(1),\, E_{q_m}(1),\, \zeta_{q_m}^*(2)\right) = 3, \qquad \operatorname{tr.deg}_\mathbb{Q}\mathbb{Q}\!\left(e_{q_m}(1),\, \operatorname{Im} L_{q_m}(i),\, \zeta_{q_m}^*(2)\right) = 3,$$
  while pointwise $(e_{q_m}(1),\, 4\operatorname{Im} L_{q_m}(i),\, \zeta_{q_m}^*(2)) \to (e,\, \pi,\, \pi^2/6)$ as $m \to \infty$!

### Queued Tasks for Item B1
1. 500-digit symbolic + numerical verification across $m = 1, 2, 3, 4, 5, 10, 20, 50$ of all modular identities and algebraic independence degree $= 3$.
2. Search broader algebraic resonance families ($1 - q = q^m / c$, cyclotomic/CM complex $q$, low-degree rational/quadratic $q$-variants) to check whether degree $\deg(q_m)$ can be lowered or convergence to $(e, \pi)$ accelerated beyond $O(\frac{\ln m}{m})$.
3. Compute the exact quantitative blowup rate of Nesterenko–Philippon's effective transcendence measure $C(q_m, \deg q_m, h(q_m))$ as $m \to \infty$ vs $|e_{q_m}(1) - e| \sim \frac{\ln m}{m}$, turning the $q_m \to 1^-$ gap into a sharp quantitative theorem.
4. Formalize the finite-$m$ polynomial/algebraic reduction identities in pure-`Init` Lean 4.

---

## Item B2: Pure-`Init` Lean 4 Sharp Irrationality Measures & Non-Cyclic Class-Group Towers
1. Tighten pure-`Init` zero-axiom Lean 4 upper bounds on $\mu(\zeta(2)) = \mu(1/\pi^2)$ (currently `≤ 19` in Module 31, zero-PNT analytic record `≤ 5.9108` in Front 24B) toward `< 12` / `< 10` using the Rhin–Viola $S_5$ Factorial-Shift Majorization + `B420`/`Mobius` elementary Chebyshev ladder, and tighten $\mu(\zeta(3))$ from `≤ 23`.
2. Extend Track 2 constructive non-cyclic class-group tower certificates beyond degree 28 (`C_9 × C_3` deg 27, `C_14 × C_2` deg 28) toward the `h = 36` non-cyclic Type II hit `C_12 × C_3 (-205363)` and higher cubic/biquadratic towers.
