# $\pi + e$ 深水研究现有成果与 Lean 4 形式化总交付清单（`v4`，2026-12-07）

> **GitHub 公开仓库**：https://github.com/jianyingzhihe/pi-plus-e-deliverables  
> **一键验收脚本**：[REPRODUCE_ALL.ps1](REPRODUCE_ALL.ps1)  
> **数学状态与诚实边界。** $\pi + e$ 是否无理仍是公开问题。本 `v4` 版本已完成 v2/v3 勘误所揭全部公式修复、第 13–18 篇剩余 6 篇完整数学复审、Lean 4 六处升级修复，以及**全部 15 篇受影响 LaTeX 论文正文的逐条校订与 PDF 重编译**（0 错误 0 警告）。完整追踪记录见[数学错误修复记录](数学错误修复记录.md)与[第三版数学修复与复审任务表](第三版数学修复与复审任务表.md)。仍明确保留为公开未证的两处边界：① 第 11 篇七阶微分系统的解析连接/Stokes 矩阵待求（旧 $5\times 5$ 矩阵仅保留为 5 斜率子模型的独立代数校验）；② 第 12 篇 $Q\ge 1001$ 的全范围 Worley 证明与替代 $3^j$ 消去算子待建（已证范围限于 $2\le Q\le 1000$、全 $Q$ 整除下界、修复后 $4\arctan$ $2$-进界及超多项式 Möbius 排斥定理）。

---

## 一、18 篇文稿总表（`v4` 终版）

| # | 文件夹 | PDF 文稿 | `v4` 校订后核心结论与诚实边界 | 认证与形式化状态 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | `01_S1_ChowlaSelberg_Unscaled` | [Wei-Chowla-Selberg-gamma-quotients.pdf](01_S1_ChowlaSelberg_Unscaled/Wei-Chowla-Selberg-gamma-quotients.pdf) | 9 组未缩放 Chowla–Selberg 伽马商无理指数（$\mathrm{CS}(-4)<11.9177$ 等） | `cs4_bound.py` + Arb + 15 文件 Lean 4 |
| **2** | `02_S2_MuPiSqrt3_Record_4p2172` | [paper_mu_pi_sqrt3.pdf](02_S2_MuPiSqrt3_Record_4p2172/paper_mu_pi_sqrt3.pdf) (12 pp.) | **$\mu(\pi/\sqrt{3}) \le 4.21720352$**（严格优于 Androsenko 2015 `4.2304648579...`） | 2,629 盒 `mpmath.iv` + `S2_MuPiSqrt3Cert.lean` |
| **3** | `03_S3_Hyperbolic_E_Rigidity` | [S3_hyperbolic_E_rigidity.pdf](03_S3_Hyperbolic_E_Rigidity/S3_hyperbolic_E_rigidity.pdf) (12 pp.) | **Brody 双曲仿射簇刚性 $V(\mathbf{E})=V(\overline{\mathbb{Q}})$**、根式充要判据、$\mathcal{R}(\xi)$ 分类与零上同调 $\mathbf{E}^\times$（已注明可单位分解根式特例归功 Fraccaro–Lapierre 2026 + LW） | `verify_S3_examples.py` + `S3_HyperbolicERigidityCore.lean` |
| **4** | `04_S4_CoPisot_FourExponentials` | [S4_copisot_four_exponentials.pdf](04_S4_CoPisot_FourExponentials/S4_copisot_four_exponentials.pdf) (10 pp.) | **全次数共-Pisot / 共-Salem 四指数定理**（安全向下舍入阈值 `1.3821026529989` / `1.4722457151016`；加入一维秩 2 反例 `(4,7,4,49)` 并明确二维椭圆无展宽为经验观察） | 50 位 `mpmath.iv` + `test_S4_padic_widening.py` + `S4_CoPisotFourExpCore.lean` |
| **5** | `05_A1_Clausen_3F2_Measures` | [paper_clausen_3f2_measures.pdf](05_A1_Clausen_3F2_Measures/paper_clausen_3f2_measures.pdf) (17 pp.) | **四级 Clausen ${}_3F_2$ 与 $h=1,2$ 显式 $\omega_2$**（已修正 ODE 四倍因子、$\beta_2$ 与换基矩阵第三行并在 Lean 4 认证；纯 $\mathbb{Q}$ $\mathrm{CS}(-4)\le 11.6362$, $\mathrm{CS}(-19)\le 13.2035$ 保留） | 80 位 `mpmath.iv` + `A1_Clausen3F2Cert.lean` |
| **6** | `08_Paper6_B1_Resonance_qm` | [paper_B1_resonance_qm.pdf](08_Paper6_B1_Resonance_qm/paper_B1_resonance_qm.pdf) (16 pp.) | **无限共振序列 $q_m^m+q_m=1$**：$\mathrm{tr.deg}=3$、$s=2$ 权二分降维与双层有效测度爆破阶 | 500 位脚本 + `B1_ResonanceQmCert.lean` |
| **7** | `09_Paper7_A2_Carlitz_Pellarin` | [paper_carlitz_pellarin_rigidity.pdf](09_Paper7_A2_Carlitz_Pellarin/paper_carlitz_pellarin_rigidity.pdf) (15 pp.) | **正特征 Carlitz/Pellarin 刚性（去重 Denis 1995/Thakur）**：精确双次数 $\deg_X P + \deg_Y P \le q$ 界定、无限线性 $\tau$-秩、全 $H$ 测度、多重 zeta 超 Dirichlet | 113,287 零浮点断言 + `A2_CarlitzPellarinCert.lean` |
| **8** | `10_SideQuestB_Mahler_Log2` | [paper_mahler_log2_independence.pdf](10_SideQuestB_Mahler_Log2/paper_mahler_log2_independence.pdf) (11 pp.) | **Catalan–Mahler 模 2 对齐突破**：$\mu=2$ 且 $w_2^*\ge 2^m$ $\implies$ **$\log 2+\alpha, \pi+\alpha, e^r+\alpha\notin\mathbb{Q}$**（统一修正安全向上舍入阈值 `< 12.8416182`） | 9,500 位 + `route-reviewer` + `SideQuestB_MahlerW2Cert.lean` |
| **9** | `11_NegativeParam_Record_Hunt` | [paper_mu_ln2.pdf](11_NegativeParam_Record_Hunt/paper_mu_ln2.pdf) (8 pp.) | **无条件 $\mu(\log 2)\le 3.574553902326874$**（直接锚定 **Marcovecchio 2014 定理 7.1** + 全区间 $[0,1)$ 上 $S_0 \equiv S_{\ge 1}$，由 Pillar 4 双围道全路径独立互验，$C_{\log}=+1/84$） | 65 位 `mpmath.iv`（6 支柱含直接 Thm. 7.1 Krawczyk 与全路径）+ `MuLn2Record.lean` |
| **10** | `12_Methodology_and_ShortNotes` | [paper_ai_math_verification_methodology.pdf](12_Methodology_and_ShortNotes/paper_ai_math_verification_methodology.pdf) (8 pp.) | **AI 辅助丢番图证明审计方法论**：双预言机测谎仪（补 $\lambda$-缩放求导约束）、隐藏真 bug 尸检与 4 代码库 Lean 4 实质分类 | `verify_paper8_audit_metrics.py` |
| **11** | `12_Methodology_and_ShortNotes` | [shortnote_siegel_lie_wall_and_jossen.pdf](12_Methodology_and_ShortNotes/shortnote_siegel_lie_wall_and_jossen.pdf) (9 pp.) | **短注 1**：全亏格 Siegel 李代数比值壁垒 $K/n>4$、修正 $\pi$ 符号与**极小七阶微分算子 $L_7$**（旧 $5\times 5$ 仅作 5 斜率子模型独立代数验算，七阶 Stokes 矩阵公开未决）与 Lambert-$W$ 反模型 | `verify_shortnote1.py` |
| **12** | `12_Methodology_and_ShortNotes` | [shortnote_effective_bilateral_EG_distance.pdf](12_Methodology_and_ShortNotes/shortnote_effective_bilateral_EG_distance.pdf) (7 pp.) | **短注 2**：修正低阶 Padé 与线性 $F_m\propto F_0$；区间认证有限范围 $2\le Q\le 1000$（$Q\ge 1001$ 标为诊断）、**全 $Q\ge 2$ 整除下界定理**、修复后 $4\arctan$ $2$-进律（撤回普通差分 $3^j$ 主张）及**全 $Q$ 超多项式 Möbius 排斥定理** | `verify_shortnote2_quantitative_EG.py` |
| **13** | `13_Clog_Radar_Zeta3_Zeta2_Ln3` | [paper_mu2_log2_record.pdf](13_Clog_Radar_Zeta3_Zeta2_Ln3/paper_mu2_log2_record.pdf) (5 pp.) | **无条件 $\mu_2(\log 2)\le 12.8416181305131$**（锚定 Marcovecchio 2014 **定理 7.1**，$C_{\log}=+7/360$，已修正正文三处公式并补全 $O(1)$ 阶梯积分归约证明） | 65 位 `mpmath.iv` + `Mu2Log2Record.lean` |
| **14** | `13_Clog_Radar_Zeta3_Zeta2_Ln3` | [paper_ln3_linindep_record.pdf](13_Clog_Radar_Zeta3_Zeta2_Ln3/paper_ln3_linindep_record.pdf) (6 pp.) | **无条件线性无关测度 $(1,\ln 2,\ln 3)\le 4.115714$ 与 $\mu(\ln 3)\le 5.115714$**（新多项式 $P_9$，已补全 BLS 引理 4 的常数因子 `70` 并做精确有理核查） | 55 位 `mpmath.iv` + `Ln3LinIndepRecord.lean` |
| **15** | `13_Clog_Radar_Zeta3_Zeta2_Ln3` | [paper_zeta3_rv01_record.pdf](13_Clog_Radar_Zeta3_Zeta2_Ln3/paper_zeta3_rv01_record.pdf) (4 pp.) | **无条件 Rhin–Viola 界 $\mu(\zeta(3))\le B_{1021} < 5.5138799720$**（$C_{\log}=+10927/319770$，$N^*=1021$；已严格区分上界区间与真实值，并限定 $N^*$ 为扫描范围内最优） | 45 位 `mpmath.iv` + `Zeta3RV01Record.lean` |
| **16** | `13_Clog_Radar_Zeta3_Zeta2_Ln3` | [paper_zeta2_twotale_record.pdf](13_Clog_Radar_Zeta3_Zeta2_Ln3/paper_zeta2_twotale_record.pdf) (4 pp.) | **无条件双故事耦合界 $\mu(\zeta(2))\le B_{\mathrm{new}} < 5.01937003$**（已核验精确 Whipple $q_n+\hat q_n=0$ 与 $p_n+\hat p_n=0$、Giraudin 引理 3 精确 $K$ 式、上界与真值区分及 19 位区间精度） | 50 位 `mpmath.iv` + `Zeta2TwoTaleRecord.lean` |
| **17** | `14_FussCatalan_Higher_Mahler` | [paper_higher_degree_catalan_mahler.pdf](14_FussCatalan_Higher_Mahler/paper_higher_degree_catalan_mahler.pdf) (14 pp.) | **高次模 2 Catalan–Mahler 家族**：精确 $\mu=2$、全 $(d,Q,r)$ 精确 $d$ 次不可约、$w_d^*\to\infty$ 及双次数 $(a,b)$ 代数关系排除（统一向上舍入阈值 `< 12.8416182`, `< 25.6832364`） | 6,200 位 + `FussCatalanHigherMahlerCert.lean` |
| **18** | `15_Hyperbolic_Mahler_Rigidity` | [paper_mahler_variety_rigidity.pdf](15_Hyperbolic_Mahler_Rigidity/paper_mahler_variety_rigidity.pdf) (19 pp.) | **Mahler 值环双曲/对数一般型簇刚性 $V(\mathbf{M}_{q,\alpha})=V(\overline{\mathbb{Q}})$**（已修合数 $q$ 分解 $D=D_qd$ 与分圆扭转消去并在 Lean 4 认证、补全 $(\mathrm{TM}(\alpha))^{1/m}$ 完整证明、精确单位群刻画与张量积下降） | 9/9 套件 + `MahlerRigidityCore.lean` |

---

## 二、统一纯 `Init` Lean 4.16.0 项目（`06_Lean4_Standalone_Deliverables`）

- 涵盖全部 **14 大核心模块** + 自动化公理闸门 `VerifyAllAxioms.lean`；
- `lake build` **0 错误 0 警告**；`VerifyAllAxioms.lean` 自动审计 **552 条证明声明（397 公开 + 155 私有），其中 226 条仅依赖标准 Lean 内核公理 `[propext, Quot.sound]`，`FORBIDDEN_HITS = 0`**（0 `sorryAx`、0 `Classical.choice`、0 `Lean.ofReduceBool`、0 `Lean.trustCompiler`、0 Mathlib）。
