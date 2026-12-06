# 待办备忘（Option 2 Backlog）：基于已建成深水工具的现实可突破子问题清单

> 记录依据：用户明确指示「刚刚第二个选项可以记录一下，后面再做」。  
> 状态：**已归档待办（Pending）**，随时可切换启动。

---

## 一、我们已建成的可复用精确武器库（Phases 1–92.3，166+ PASS 脚本）

1. **精确加权 $Q$-范数 SNF / HNF 协体积引擎**（`p86_01_weighted_norm_exact_snf_audit.py`）
   - 支持任意 $(K_1, K_2, m)$ 与 $Q$-加权格的精确 Hermite Normal Form（HNF）计算与 Bost–Arakelov 斜率评估。
2. **2D 保守矩阵场（CMF）扩展上同调求解器 + Adjoint Kernel 定理**（`p91_01`–`p92_03`）
   - 给定任意一对 2D CMF，自动精确求解有理极点扩张群 $H^1 = Z^1 / B^1$，并沿任意斜率 $(a, b)$ 精确计算整数化 $\delta_{\rm CMF}$ 与 80 位纯 Decimal-GS LLL 极限识别。
3. **无损 80 位纯 Decimal-GS LLL 整数关系引擎 + 45 万级向量化发现框架**（`p90_01`–`p92_03`）
   - 覆盖 Rank-2 PCF、Rank-3 递推、非交换 $2\times 2$ 矩阵 PCF、非多项式（指数/阶乘/二项式）GCF、二元对角序列与复高斯参数超几何函数。
4. **CDT / Bost–Charles / 过收敛 $G$-函数与 $D$-模零点估计与保形映射数值引擎**（Phases 60–86）。

---

## 二、存在真实可突破窗口的候选子问题（按可行性排序）

### 候选 B1：同 Gevrey 级（纯 $G$-函数或纯 $E$-函数）2D CMF 非分裂扩张的无理性 / 无理度 $\delta_{\rm CMF} > 0$ 搜索
- **为什么现实可行**：Phase 92.1 证明了跨 Gevrey 级扩张（$\mathrm{CMF}_e$ 与 $\mathrm{CMF}_\pi$）因清分母 $(2x+2y+3)$ 导致 $(2n)!/n! \to \infty$，必然 $\delta_{\rm CMF} \le -1.13 < 0$；但**同 Gevrey 级**（例如 $\mathrm{CMF}_{\pi}$ 与 $\mathrm{CMF}_{\log 2}$、$\mathrm{CMF}_{\zeta(2)}$、$\mathrm{CMF}_{\arctan(1/Q)}$ 之间的有理极点 $H^1$ 非分裂扩张，或 $\mathrm{CMF}_e$ 与 $\mathrm{CMF}_{e^{1/q}}$ / Bessel $E$-函数 CMF 的非分裂扩张）**不存在 Gevrey 级失配**！
- **目标**：用已建好的 2D CMF 上同调引擎，系统扫描同 Gevrey 级非分裂 Rank-3 / Rank-4 CMF 扩张，寻找 **$\delta_{\rm CMF} > 0$ 的新无理数定理或更紧的无理度上界**（如改进 $\mu(\pi/\sqrt{3})$、$\mu(\ln 2)$、$\mu(\arctan(1/Q))$、或发现新的带显式 $\delta > 0$ 的 $G$-周期常数）。

### 候选 B2：基于多点/斜率优化 CMF + CDT 过收敛的经典 $G$-常数定量无理度上界 $\mu(\alpha)$ 改进
- **目标常数**：$\mu(\ln 2)$（当前纪录 $3.57455391$，Marcovecchio 2009 / Zudilin）、$\mu(\ln 3)$（$5.1162$）、$\mu(\pi)$（$7.103205334137$，Zeilberger–Zudilin 2020）、$\mu(\pi/\sqrt{3})$（$4.230464$）、$\mu(\zeta(2))$（$5.09541179$）或特定小有理点 $\mu(\arctan(1/q))$、$\mu(\ln(1+1/q))$。
- **武器**：用我们的 2D CMF 多斜率轨迹 $(a n, b n)$ + Salikhov/Zudilin 型超几何群作用（$W(D_5)$ / $W(E_6)$）+ 精确 $p$-adic 阶数（素因子消去 $\Phi_n$）搜索，寻找超越现有文献的超几何/CMF 逼近族。

### 候选 B3：纯 $E$-函数或带小参数的混合常数有效无理度 / 线性无关性
- **目标**：例如利用我们已建好的精确 $Q$-范数 SNF / Nilpotent $\delta^k$-冻结机制，针对弱混合常数或带 $E$-函数多点值（如 $e, e^{1/2}, I_0(1), I_1(1), \operatorname{erf}(1)$ 及其线性组合）构造新的有效线性无关测度（effective linear independence measure），或检验同 Gevrey-1 级 $E$-函数 CMF 扩张是否能给出 $e^{1/2} I_0(1/2)$ 等 Bessel-指数混合常数的显式无理度上界。

---

## 三、已排除的无效子目标（避坑记录）
- **Class #1 Rank-4 CMF ($e\sqrt{\pi}\operatorname{erf}(1)$)**（已于 `p92_01` 实测）：沿 7 条斜率 $(1,1)\dots(3,2)$ 均有 $\delta_{\rm CMF} \in [-1.73, -1.13] < 0$，因跨 Gevrey 级分母 $(2x+2y+3)$ 无法直接证无理。
- **单变量 / 粗块 Bost–Arakelov 攻 $\log(1+1/Q) + e$ 或 $4\arctan(1/Q) + e$**（已于 `p86_01` 证明）：全参数扫描比值严格 $< 0.814 < 1$（趋近 $1 - 1/\sqrt{\log Q} < 1$），同样受 Bost–Charles/CDT 不可突破屏障限制。
