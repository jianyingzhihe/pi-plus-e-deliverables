# 独立复审裁决与闭环修补记录 — Side Quest B (`SQB-01`)

- **复审子代理**：`route-reviewer`（Conversation ID: `bde7dada-b909-47f0-9879-90a9ce296fbe`）
- **原始裁决**：`CONTINUE`（主定理数学骨架通过 `[T]` 级审计，有条件认可突破；列明 6 项具体修补闭环）
- **闭环状态**：**全部 6 项修补已完成并通过二次机器复验**（`python -W error` `EXIT 0`、`lean` `EXIT 0`、`pdflatex` 0 errors / 0 warnings）。

---

## 逐项修补闭环对照表

| 编号 | 复审员发现的瑕疵 | 已落地的精确修补 | 复验状态 |
| :--- | :--- | :--- | :--- |
| 1 | `paper_mahler_log2_independence.tex` Theorem 1.3 第 318 行写 $q \ge Q^{E_1}/(2c_4(L))$，取等时 $k=2$ 不满足 $Q^{E_{k-1}} < 2c_4(L) q$ | 改为严格不等号 $q > Q^{E_1}/(2c_4(L))$ | 已修补并重编译通过 |
| 2 | Theorem 1.3 第 324 行写 $|\alpha - p/q| \ge 1/(2q Q_j) \ge 1/(2q Q_{k+1})$ 隐含假定 $Q_k \le Q_{k+1}$ | 删去多余不等式，直接由 $j \in \{k, k+1\} \Rightarrow E_j \le E_{k+1}$ 推得 $Q_j \le c_2(L) Q^{E_{k+1}} < c_2(L)(2c_4(L)q)^{\rho(L)^2}$ | 已修补并重编译通过 |
| 3 | 参考文献 `Bugeaud2013` 与 `Bugeaud2015` 期号/页码错误 | 修正为 `Ann. Sci. Éc. Norm. Supér. (4) 46 (2013), no. 6, 1005--1022` 与 `J. Théor. Nombres Bordeaux 27 (2015), no. 2, 463--482` | 已核实修正 |
| 4 | Corollary 1.5(3) 中一般 $\log\gamma$ 归属不精确；Marcovecchio 2014 高度约定需明示 | 补充 `Feldman1968`（*Mat. Sb.* 77(119), no. 3, 423–436）、`Mahler1932` 及 `Marcovecchio2009`（*Acta Arith.* 139, no. 2, 147–184，$\mu_2(\log 2) < 15.651421$），明示 naive height 约定（即使按 2009 纪录 $m \ge 4$ 亦以 $17 > 15.651421$ 严格胜出） | 已核实修正 |
| 5 | `verify_sidequestB_mahler_w2.py` Part 4 仅跑 2,500 位且缺少 $\alpha_{2,5}, \alpha_{3,10}, M_{3;(1,-2,-8)}(1/3)$，与论文 Section 5.1 的 5,000 位数据脱节 | 将 Part 4 升级为完整 5,000 位扫描（涵盖 `F_4(1/5)`, `F_8(1/10)`, `F_16(1/2)`, `F_16(1/3)`, `F_16(1/10)`, `M_{3;(1,-2,-8)}(1/3)`, `M_{3;(1,-2,-8)}(1/10)`），与论文正文逐字对齐并在 `python -W error` 下重跑 `EXIT 0` | 已同步重跑复验 |
| 6 | 第 394/398/420/428/473 行微调（$H(\beta_r) \to \infty$、$\deg A \in \{1,2\}$ 结式、$\deg\beta=1$ 高度、$\alpha_{m,Q}\beta \neq 0$、Lean 覆盖边界精确措辞） | 全部 5 处措辞同步升级，精确标注 Lean 形式化边界为判别式非平方 `disc_not_square_int` | 已修补并重编译通过 |

## 复审员独立核对核心结论摘要
- **通过 `[T]` 级逐行重推**：Lemma 2.1（不相交支撑 / 自然边界 / $D$-自动性）、Lemma 2.2（Segner mod-2 奇偶性 / Kempner 对齐）、Lemma 2.3（Ballot 反射原理与 Cholesky 分解 $L L^{\mathsf{T}} = (C_{i+j})$，含 $4\times 4$ 手工验算）、Lemma 3.1（代数余子式 Padé 逼近与单项式行列式 $\Delta_n = (H_{n+1}^{(0)})^2 u^{2n+1}$，含 $m=1, n=1,2$ 手工算例）、Theorem 1.3（补齐上述 2 处细节后完全 `[T]`）、Theorem 1.4（含原脚本未测的新边界 $m=1, Q=3, r=1$ 与 $m=1, Q=2, r=1$ 手工验算）、Lemma 4.1（含 $\deg \beta = 1$ 陷阱核查）与 Corollary 1.5。
- **独立文献核查**：确认 `arXiv:2512.12890`（Marcovecchio 2014）明示使用 naive height $H(\alpha)$，且与 Bugeaud (2011, 2013, 2015) 及 Bugeaud–Han–Wen–Yao (2016) 无撞车。
