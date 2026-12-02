# LEADS — 线索台账

规则：每轮派 ≥3 路侦察，线索卡汇总到本表，只挑 **1 条**作本轮主线；其余排队；已否决的保留不删。

| 编号 | 线索 | 证据 | 状态 | 来源 | 备注 |
|---|---|---|---|---|---|
| L-001 | Mathlib Parseval 齐备：`hasSum_sq_fourierCoeff`（`AddCircle.lean:438`）、`tsum_sq_fourierCoeff`（:451）、`hasSum_sq_fourierCoeffOn`（:457，区间版）、`tsum_sq_fourierCoeffOn`（:472） | 文件:行已核 | **已验证** | A | 但只给**全群等式**；对真子集 𝔪 只能得平凡上界 `∫_𝔪‖S‖² ≤ Σ|aₙ|²` |
| L-002 | **`hasSum_sq_fourierCoeffOn`（:457）是 M2 最合适的 Parseval 入口**——它吃 `f : ℝ → ℂ` + `MemLp`，与 `S(α)` 在 `[0,1]` 的写法零摩擦 | `AddCircle.lean:457` | **已验证** | A | M2 建议落点 |
| L-003 | **Mathlib 无 minor arc 基础设施**：`largeSieve` 0 命中；无 Farey 分割、无 Gallagher 引理、无 `S(α)` 对象；`SelbergSieve` 是**组合上界筛**（`Finset ℕ` 权重和），非解析大筛 | 全库 grep | **已验证** | A | M2 边界定案 |
| L-004 | `ZMod.dft` 只有代数恒等式（`dft_dft`、`dft_apply`），**无 `dft` 版 Parseval**、无跨模数求和 | `ZMod.lean:87/106/176` | **已验证** | A | 单 q 正交性可用 |
| **L-005** | **`840` 的唯一入口是 `M`**：`goldbachWeight_lower_of_split` 结论是 `A − M ≤ goldbachWeight N`，`eps` 只改主项系数。配合 `singularSeriesTrunc_seven_ge_one`（Q=7，𝔖≥1）即可闭环，**无需任何新解析数论** | 已编译 | **已验证（本轮主线）** | B | `majorArc_main_term_840` / `_seven` / `goldbachWeight_pos_of_1682` |
| L-006 | 𝔖_Q(N) ≥ 1.3203 对所有偶数 N（含 p=2 因子）；Q=7 时 1.3672；等号在 N=2^k | 数值表 | **已验证** | C | **p=2 约定是唯一致命分歧点**：跳过 p=2 则差 2 倍、下界 0.66 < 1。我们的 `singularFactor` 用 `if p ∣ N then p/(p-1)`，偶数 N 时 `f_2=2` ✓ |
| L-007 | 𝔖 无上界（~∏p/(p-1)），**不能当常数上界用**；奇数 N 时 𝔖=0 | 数值 | **已验证** | C | 输入必须校验偶数 |
| L-008 | **Büthe 2018 的 `0.94` 是误差系数**：`|x − ψ(x)| ≤ 0.94√x`，区间 `11 < x ≤ 10¹⁹`。**不是区间常数** | arXiv:1511.02032v2 原文逐字 | **已验证** | D | DOI 10.1090/mcom/3264，Math. Comp. 87 (2018) no.312 |
| L-009 | `𝔖(N) ≥ 2C₂ = 1.3203236316`（C₂ 孪生素数常数）**只对偶数**，且须写乘积形式 `2C₂∏_{p\|N,p>2}(p−1)/(p−2)` | 文献 | **已验证** | D | 出处 Hardy–Littlewood 1923，Acta Math. 44 |
| L-010 | **`Montgomery–Vaughan《Multiplicative Number Theory I》不含圆法章节**——不能挂该书编号作 minor arc 依据 | 文献核对 | **已验证** | D | 避免伪引 |
| L-011 | 二素数 minor arc 靠 `|T| ≪ min(N, ‖α‖⁻¹)` 的**逐点界** + `∫|S|²` 均值，不需要 `𝔪` 上 `|S|²` 的 power saving | 文献 | **已验证** | D | 与 L-005 互补：M2 的 M 实际量级可能比 `NlogN` 更小 |
| **L-012** | **M2 封顶**：`Parseval/sup` 路线给 `M ≍ Q·N·log N`，`Q=√N` 时 `N^{3/2}logN`；**硬下界 `Ω(N·log N)`**（即使 Q=1），故对二元 Goldbach 必然不够 | 已编译 `minor_budget_caps_out` | **已验证** | B | 二元需 Vaughan+Weyl（3000–4000 行）或陈氏（3000–5000 行） |
| **L-013** | 数值：`∫_𝔪\|S\|² ≈ 0.16 N log N`（占谱总量 17.8%）；`∫_𝔪\|S\|²\|T\| ≈ 0.17 N log²N`——**不是 `N^{3/2}`**（`B/N^{3/2}` 从 0.203 单调降到 0.098） | 数值表 | **已验证** | C | 0.138·N^{3/2} 只是 N=10⁴ 的巧合 |
| **L-014** | **`Q=√N` + 弧宽 `1/(qQ)` 时 `𝔪 = ∅`**（major 覆盖 100%）——Farey 相邻分数必有 `q+q' > Q`，弧半径和 > 间距。必须把分母上界降到 `Q/2` 才有非空 minor arc | 数值+解析 | **已验证** | C | 任何引用 Q=√N 的数值结果都会得 0 |

## 状态图例

**待验证** / **已验证** / **已否决**（附理由）/ **排队**

## 本轮主线

**L-005**（已完成）：`majorArc_main_term_840` / `_seven` / `goldbachWeight_pos_of_1682`，exit 0。

## 排队（下一轮候选）

- **L-002**：M2 —— 用 `hasSum_sq_fourierCoeffOn` 建 `∫_𝔪‖S‖² ≤ Σ|aₙ|²` 的基线（可证）
- **L-011**：M2 —— 若走逐点界路线，`M` 的量级可能低于 `NlogN`，值得先算清
- M3 前置：`goldbachException` 改为「偶数 N」
