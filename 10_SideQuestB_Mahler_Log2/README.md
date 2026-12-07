# Side Quest B — Explicit Linear Mahler Numbers with $\mu = 2$ ($w_1 = 1$), Arbitrarily Large $w_2^* \ge 2^m$, and Unconditional $\log 2 + \alpha \notin \mathbb{Q}$

**Status**: **UNCONDITIONALLY PROVED `[T]`** (independent `route-reviewer` audited + all 6 fixes closed; Python 3.14 `-W error` `EXIT 0`; pure-`Init` Lean 4.16.0 `EXIT 0`; `pdflatex` 0 errors / 0 warnings).

## Main Construction & Theorem

For every integer $m \ge 1$ ($K = 2^m$, $D = 2^{m+1}$) and every integer $Q \ge 2$, define the **Catalan–Mahler family**:
$$T_{2^m}(u) := \sum_{n=1}^{2^m} C_{n-1} u^n \in \mathbb{Z}[u], \qquad F_{2^m}(u) := \sum_{r=0}^{\infty} T_{2^m}\bigl(u^{D^r}\bigr), \qquad \alpha_{m,Q} := F_{2^m}(1/Q).$$

1. **1-Line Linear Mahler Equation & Automaticity**: $F_{2^m}(u) - F_{2^m}(u^{2^{m+1}}) = T_{2^m}(u)$, holomorphic on $|u| < 1$ with natural boundary $|u| = 1$, pairwise disjoint monomial support, and strictly $2^{m+1}$-automatic base-$Q$ expansion whenever $Q > C_{2^m - 1}$.
2. **Exact Minimal Irrationality Exponent (`Theorem 1.3`, `[T]`)**: $\mu(\alpha_{m,Q}) = 2 \iff w_1(\alpha_{m,Q}) = 1$ for **all $m \ge 1$ and $Q \ge 2$** (proved via Segner mod-2 Catalan parity $F_{2^m}(u)/u \equiv \sum C_j u^j \pmod 2$, ballot-triangle Cholesky factorization $(C_{i+j}) = L L^{\mathsf{T}}$ giving $H_n^{(0)} \equiv 1 \pmod 2$, cofactor Padé approximants, and Mahler-orbit pushing with exact exponent cancellation).
3. **Arbitrarily Large Quadratic Approximation Exponent (`Theorem 1.4`, `[T]`)**:
   $$w_2^*(\alpha_{m,Q}) \ge 2^m, \qquad \mu_2(\alpha_{m,Q}) = w_2^*(\alpha_{m,Q}) + 1 \ge 2^m + 1, \qquad w_2(\alpha_{m,Q}) \ge 2^m$$
   for **all $m \ge 1$ and $Q \ge 2$** (proved via explicit irreducible quadratic approximants $\beta_r = p_r/Q^{M_r} + (1 - \sqrt{1 - 4 Q^{-2M_r}})/2$ with discriminant $\Delta_r = B_r^2(B_r^2 - 4)$ trapped strictly between $(B_r^2 - 3)^2$ and $(B_r^2 - 2)^2$).
4. **Unconditional Cross-World Linear & Möbius Independence (`Corollary 1.5`, `[T]`)**:
   - **Against $\log 2$**: By Marcovecchio (2014, *IJNT* 10(7), 1829–1855; arXiv:2512.12890), $\mu_2(\log 2) < 12.8416182$ (naive height; improving his 2009 bound $< 15.651421$). Hence for **all $m \ge 4$ ($K \ge 16$, $\mu_2 \ge 17$) and all $Q \ge 2$**:
     $$\log 2 + \alpha_{m,Q} \notin \mathbb{Q}, \qquad \alpha_{m,Q} \notin \mathrm{GL}_2(\mathbb{Q})\cdot \log 2.$$
   - **Against $e^r$ ($r \in \mathbb{Q}^\times$)**: For **all $m \ge 2$ ($K \ge 4$) and all $Q \ge 2$** (beating Mahler 1932 $w_2(e^r) = 2$).
   - **Against $\pi$, $\pi^2$, $\log\gamma$ ($\gamma \in \overline{\mathbb{Q}}_{>0}\setminus\{1\}$), and any finite-$\mu_2$ constant $\beta$**: For **all $m > \log_2(\mu_2(\beta) - 1)$ and all $Q \ge 2$**, $\beta + \alpha_{m,Q} \notin \mathbb{Q}$ and $\alpha_{m,Q} \notin \mathrm{GL}_2(\mathbb{Q}) \cdot \beta$.

## Directory Index

| File | Description | Verification |
| :--- | :--- | :--- |
| `paper_mahler_log2_independence.tex` | Full publication-ready `amsart` manuscript (11 pp.) | `pdflatex` 0 errors, 0 warnings, 0 bad boxes |
| `paper_mahler_log2_independence.pdf` | Compiled PDF manuscript | 11 pages, 465 KB |
| `verify_sidequestB_mahler_w2.py` | Exact symbolic + 9,500-digit orbit + 5,000-digit CF verification script | `python -W error` `EXIT 0` (160.2s) |
| `SideQuestB_MahlerW2Cert.lean` | Standalone pure-`Init` Lean 4.16.0 formalization of core discrete/algebraic theorems | `lean` `EXIT 0`, 0 warnings, 0 `sorry` |
| `review_dossier_sidequestB.md` | Independent route-review dossier (`SQB-01`) | Audited by `route-reviewer` |
| `SideQuestB_Review_Verdict.md` | Independent audit verdict & closure of all 6 review items | Closed & re-verified |
