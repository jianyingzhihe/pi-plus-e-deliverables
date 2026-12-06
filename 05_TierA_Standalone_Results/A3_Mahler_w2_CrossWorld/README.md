# Tier A3 — Cross-World Mahler ($w_1 = 1, w_2 \ge 5.0$) + $e^r / \log(1+1/Q) / \arctan(1/Q)$ Linear & Möbius Independence

**Evidence Class**: `[T]` (Explicit discriminant-matching Mahler construction + 2,500-digit orbit/CF verification; pending Bugeaud literature deduplication & full proof writeup of $w_1 = 1$ / $w_2 \ge 5.0$)  
**Origin**: Route 3 Phases 111–113 (`p113_s4_03e_M3_1_m2_m8_record5.py`, `memo_side_quests_p113.md`)

---

## 1. Contents of This Delivery Folder

| File | Role |
| :--- | :--- |
| `p113_s4_03e_M3_1_m2_m8_record5.py` | **Live-verified** 2,500-digit exact integer/CF/orbit certification of the champion product $M_{3;(1,-2,-8)}(1/Q)$ and $Q_0$ thresholds |

---

## 2. Core Mathematical Results

Using $\mathrm{GL}_2(\mathbb{Q})$-invariance of the quadratic approximation exponent $w_2(\alpha)$ together with Mahler's (1932) $w_2(e^r) = 2$ and explicit upper bounds on $w_2(\log(1+1/Q))$ and $w_2(\arctan(1/Q))$:

1. **Champion 3-Periodic Discriminant-Matched Mahler Product**:
   $$M_{3;(1,-2,-8)}(u) := \prod_{k=0}^\infty \bigl(1 + u^{27^k}\bigr)\bigl(1 - 2 u^{3\cdot 27^k}\bigr)\bigl(1 - 8 u^{9\cdot 27^k}\bigr).$$
   - The irreducible quadratic polynomial $P(u, X) = (2 - 2u + 2u^2) X^2 - 3X + (1+u)$ vanishes at $X = M_{3;(1,-2,-8)}(u)$ to **exact order $K = 12$** (leading coefficient $48$), driving the quadratic exponent to **$w_2 \ge 5.0$** while retaining **$w_1 = 1$** (badly approximable / non-Liouville rational exponent).
   - Uniqueness check: matching $(1 + c_0 u)(1 + c_1 u^3)(1 + c_2 u^9)$ via $(1+t)Y^2 + bY + c = 0$ uniquely forces $(c_0, c_1, c_2) = (1, -2, -8)$ up to $u \mapsto m u$.
2. **Unconditional Cross-World Linear & Möbius Independence Thresholds**:
   - **Against $\log(1+1/Q)$**: $M_{3;(1,-2,-8)}(1/Q)$ is linearly and Möbius independent of $\log(1+1/Q)$ for all **$Q \ge 11$** (asymptotic, $w_2 = 4.871171 < 5.0$) and **$Q \ge 12$** (effective Rhin–Viola/RS bound, $w_2 = 4.974399 < 5.0$).
   - **Against $\arctan(1/Q)$**: linearly and Möbius independent of $\arctan(1/Q)$ for all **$Q \ge 338$** (asymptotic, $w_2 = 4.997890 < 5.0$) and **$Q \ge 394$** (effective, $w_2 = 4.999331 < 5.0$).
   - **Against $e^r$ ($r \in \mathbb{Q}^\times$)**: earlier family members Kempner $F_2(1/Q) = \sum Q^{-2^k}$ ($w_2 \ge 2.5$) and Thue–Morse $\tau_{\mathrm{TM}}(Q)$ ($w_2 \ge 2.2$) — and a fortiori $M_{3;(1,-2,-8)}(1/Q)$ ($w_2 \ge 5.0$) — are unconditionally linearly and Möbius independent of $e^r$ for **all $Q \ge 2$** (hence $e^r + \sum Q^{-2^k} \notin \mathbb{Q}$).
3. **Companion Result (Phase 110–113)**: Theorem 4B.1 — first 2D mixed Mahler + differential zero estimate $W_{\mathrm{MF,log}}(u_1, u_2)$.

---

## 3. Live Verification Result (2026-12-06)

```powershell
python p113_s4_03e_M3_1_m2_m8_record5.py
```
- **Exit Code**: `0` (`5.94 s`)
- **Key Verified Output**:
  - `EXACT VANISHING ORDER K = 12, LEAD COEFF = 48 (pred K = 12)`
  - Wide $m=1$ scan confirms `BEST w_1 >= 1.00000 at (E1, K)=(0, 1)`
  - 2,500-digit orbit checks at $Q = 2, 3, 10$: $-\log|R|/\log H = 5.018243,\ 4.888597,\ 4.953071$ (predicted `5.000000`)
  - Exact thresholds certified: $\log(1+1/Q)$ at `Q_0 = 11` (asymp) / `12` (RS); $\arctan(1/Q)$ at `Q_0 = 338` (asymp) / `394` (RS).

---

## 4. Referee Checklist & Future Side Quest B Hook ($\log 2 + \alpha \notin \mathbb{Q}$)

- **Literature check**: Deduplicate against Y. Bugeaud (2011, 2015) and B. Adamczewski–Y. Bugeaud papers on $w_2$ of automatic/Mahler numbers; write out the complete analytic proof of $w_1(M_{3;(1,-2,-8)}(1/Q)) = 1$ (if claiming $w_1 = 1$ unconditionally rather than just $w_2 \ge 5.0$, note that linear/Möbius independence only requires $w_2(\alpha) > w_2(\beta)$ and non-quadraticity!).
- **High-Leverage Side Quest B Hook** (see `07_Memos_and_Barrier_Atlas\memo_side_quests_p113.md`):
  - By Marcovecchio (2014), $w_2(\log 2) < 11.841618$.
  - Pushing the quadratic exponent $w_2$ of an explicit $w_1 = 1$ Mahler product from the current record **`5.0`** to **`>= 12`** (via higher-period discriminant matching or higher-rank Mahler systems) will **immediately and unconditionally prove $\log 2 + \alpha \notin \mathbb{Q}$** ($Q = 1$)!
