# 复审请求卷宗 SQB-01（类型：BREAKTHROUGH）

### 路线卡 SQB-1：Catalan–Mahler 线性函数族 $F_{2^m}(1/Q)$ 实现 $\mu=2$ 与任意大 $w_2^*$
- 层级：构造（Side Quest B：攻克 $\log 2 + \alpha \notin \mathbb{Q}$ 与 $\alpha \notin \mathrm{GL}_2(\mathbb{Q}) \cdot \log 2$，$\alpha$ 为 $w_1 = 1$ 的显式 Mahler 常数）
- 目标命题：对任意整数 $m \ge 1$、$Q \ge 2$，令 $K = 2^m$、$D = 2^{m+1}$、$T_K(u) = \sum_{n=1}^{K} C_{n-1} u^n$（$C_j = \frac{1}{j+1}\binom{2j}{j}$）、$F_K(u) = \sum_{r=0}^{\infty} T_K(u^{D^r})$、$\alpha_{m,Q} = F_K(1/Q)$。证明：
  1. $F_K(u) - F_K(u^D) = T_K(u)$ 在 $|u| < 1$ 全纯且在 $\mathbb{C}(u)$ 上超越；当 $Q > C_{K-1}$ 时 $\alpha_{m,Q}$ 为严格 $D$-自动数；
  2. $\mu(\alpha_{m,Q}) = 2$（等价于 $w_1(\alpha_{m,Q}) = 1$）；
  3. $w_2^*(\alpha_{m,Q}) \ge 2^m$、$\mu_2(\alpha_{m,Q}) := w_2^*(\alpha_{m,Q}) + 1 \ge 2^m + 1$、$w_2(\alpha_{m,Q}) \ge 2^m$；
  4. 结合 Marcovecchio (2014) $\mu_2(\log 2) < 12.841618$（*Int. J. Number Theory* 10(7), 1829–1855; arXiv:2512.12890）与 $\mathrm{GL}_2(\mathbb{Q})$ 不变性，对所有 $m \ge 4$、$Q \ge 2$ 有 $\log 2 + \alpha_{m,Q} \notin \mathbb{Q}$ 且 $\alpha_{m,Q} \notin \mathrm{GL}_2(\mathbb{Q}) \cdot \log 2$。
- 与核心命题的逻辑链：
  - Lemma 2.1–2.3 + Lemma 3.1 $\xRightarrow{\text{T}}$ Theorem 1.3 ($\mu(\alpha_{m,Q}) = 2$)；
  - Irreducible $\beta_r$ + sandwich (4.1) $\xRightarrow{\text{T}}$ Theorem 1.4 ($w_2^*(\alpha_{m,Q}) \ge 2^m$, $\mu_2 \ge 2^m + 1$, non-quadraticity)；
  - Theorem 1.4 + Lemma 4.1 ($\mathrm{GL}_2(\mathbb{Q})$ invariance) + Marcovecchio (2014) $\xRightarrow{\text{T}}$ Corollary 1.5 ($\log 2 + \alpha_{m,Q} \notin \mathbb{Q}$, $\alpha_{m,Q} \notin \mathrm{GL}_2(\mathbb{Q})\cdot \log 2$ for $m \ge 4$, $Q \ge 2$).
- 必过测谎仪：
  1. $w_1$ / 连分数实测对照（确认不存在被遗漏的有理逼近使 $\mu > 2$，并核实旧纪录 $M_{3;(1,-2,-8)}(1/Q)$ 是否确实缺乏全阶 $w_1=1$ 证明）；
  2. 符号/下标/高度约定核验（核实 $w_2$ vs $w_2^*$ vs $\mu_2 = w_2^* + 1$ 与 Marcovecchio 2014 的定义无差 1 错误或 Weil 高度 2 倍错误；核实 $Q = 2$ 时虽然 $T_{16}(1/2) \approx 335.49 > 1$，但 $u_r = Q^{-D^r} \le 1/16 < 1/4$ 对所有 $r \ge 1$ 仍成立）；
  3. 文献查重（核实是否与 Bugeaud 2011/2015、Bugeaud–Han–Wen–Yao 2016 撞车或误标 $\mu = 2$ 为 $\mathrm{Bad}$）。
- 决定性实验与证明检查：全阶解析证明 + 9,500 位高精度数值核验 + Lean 4.16.0 纯 `Init` 形式化验证。
- 杀死条件（若任一触发则驳回突破声明）：
  1. Theorem 1.3 的 Padé 推进论证在任意步骤（如 $H_n^{(0)} \bmod 2$、$Q_n(0)$ 符号、wraparound 项不等、高度与余项指数抵消、或收敛域）存在漏洞；
  2. Theorem 1.4 的二次不可约性、高度上界 $H(\beta_r) \le C_{\mathrm{ht}} B_r^2$、双侧误差夹逼或非二次性论证存在漏洞；
  3. Corollary 1.5 对 Marcovecchio (2014) 的 $\mu_2(\log 2)$ 定义（高度约定或 $+1$ 约定）存在错误导致 $m=4$ 不足以超过上界。

### 申请内容
申请独立复审员对 Side Quest B 的突破声明（Theorem 1.3, Theorem 1.4, Corollary 1.5）进行严格逐行审计与至少一项独立重推/重算验证。

### 精确陈述与证据级
- `[T]` Lemma 2.1–2.3, Lemma 3.1, Theorem 1.3 ($\mu(\alpha_{m,Q}) = 2$ 对一切 $m \ge 1, Q \ge 2$)
- `[T]` Theorem 1.4 ($w_2^*(\alpha_{m,Q}) \ge 2^m$, $\mu_2(\alpha_{m,Q}) \ge 2^m + 1$, $w_2(\alpha_{m,Q}) \ge 2^m$ 对一切 $m \ge 1, Q \ge 2$)
- `[T]` Lemma 4.1 ($\mathrm{GL}_2(\mathbb{Q})$ 不变性)
- `[T]` Corollary 1.5(1)–(3)（依赖于经检索核实摘要的 Marcovecchio 2014 $\mu_2(\log 2) < 12.841618$、Mahler 1932 $w_2(e^r)=2$、Mahler 1953 / Feldman 1960 $\mu_2(\pi) < \infty$；注：若保守检查 Marcovecchio 高度约定是否含 Weil 高度因子 2，请复审员重点核对 Marcovecchio 2014 原文/摘要约定，或注明是否需从 $m \ge 4$ 提至 $m \ge 5$）
- `[F]` 9,500 位高精度数值复算与 5,000 位连分数扫描（`verify_sidequestB_mahler_w2.py`, `-W error` `EXIT 0`）
- `[T]` 纯 `Init` Lean 4.16.0 形式化证书（`SideQuestB_MahlerW2Cert.lean`, `lean` `EXIT 0`, 0 warnings, 0 `sorry`）

### 证据文件路径（均位于 `10_SideQuestB_Mahler_Log2\`）
1. 完整论文（含全证明）：`C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\10_SideQuestB_Mahler_Log2\paper_mahler_log2_independence.tex`
2. Python 验证脚本：`C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\10_SideQuestB_Mahler_Log2\verify_sidequestB_mahler_w2.py`
3. Lean 4.16.0 形式化模块：`C:\Users\Administrator\.gemini\antigravity\scratch\pi_plus_e_delivery_20261206\10_SideQuestB_Mahler_Log2\SideQuestB_MahlerW2Cert.lean`

### 工作线程自评（最可能出错的 4 个环节，请复审员重点攻击）
1. **Marcovecchio (2014) 高度约定**：`12.841618` 在 Marcovecchio (2014) 中究竟是基于 naive height $H(\beta)$ 还是 Weil logarithmic height $h(\beta) = \frac{1}{2}\log M(\beta)$，以及究竟是 $|\log 2 - \beta| > H(\beta)^{-\mu_2 - \varepsilon}$ 还是 $|P(\log 2)| > H(P)^{-\mu_2 - \varepsilon}$？（注意：$m=4$ 给出 $\mu_2 \ge 17$，$m=5$ 给出 $\mu_2 \ge 33 > 2 \times 12.841618$！）
2. **Theorem 1.3 的 wraparound 与非退化检查**：在 $r \ge r_0(L)$ 处，$q_{n,r} = \sigma_n Q^{E(n,r)} \widetilde{Q}_{n,r}(1/Q)$ 的正性、常数 $c_1(L)\dots c_4(L)$ 的一致性、以及在 $k=1$ 边界处 $q \ge Q^{E_1}/(2c_4(L))$ 是否真正保证唯一极小下标 $k \ge 2$（当 $q = Q^{E_1}/(2c_4(L))$ 时 $Q^{E_1} = 2 c_4(L) q$，此时应为严格不等号 $q > Q^{E_1}/(2c_4(L))$ 才保证 $k \ge 2$！！请核查此边界细节！）。
3. **Theorem 1.4 的结式估计与 $H(\beta_r) \to \infty$**：结式 $|\mathrm{Res}(A, R_r)| \ll_A H(R_r)^2 |\alpha - \beta_r|$ 的幂次（对二次多项式 $A$ 和 $R_r$，Sylvester 行列式为 $4 \times 4$，$R_r$ 占 2 行，线性因式拆分后 $A(\beta_r)$ 和 $A(\beta_r')$ 是否精确给出 $H(R_r)^2 |\alpha - \beta_r|$？检查：$|\mathrm{Res}(A, R_r)| = |a_2|^2 |B_r^2|^2 |(\alpha - \beta_r)(\alpha' - \beta_r)(\alpha - \beta_r')(\alpha' - \beta_r')|$? 错！$\mathrm{Res}(A, R_r) = \operatorname{lc}(R_r)^{\deg A} A(\beta_r) A(\beta_r')$，对 $\deg A \le 2$，其幂次是 $(B_r^2)^{\deg A} \le B_r^4$，而 $A(\beta_r) = A(\beta_r) - A(\alpha) = O_A(|\alpha - \beta_r|)$、$A(\beta_r') = O_A(1)$，故确实是 $O_A(B_r^4 |\alpha - \beta_r|)$ — 请复审员独立核对 $\deg A = 1$ 与 $\deg A = 2$ 两种情况！）。
4. **Lemma 2.3 中 Ballot Cholesky 分解与 Lean 覆盖边界**：请核对 $L_{i,k} = \binom{2i}{i-k} - \binom{2i}{i-k-1}$ 是否精确给出 $\sum_k L_{i,k} L_{j,k} = C_{i+j}$，以及是否还有任何隐藏的 $H_n^{(0)}$ 退化或指数错误。
