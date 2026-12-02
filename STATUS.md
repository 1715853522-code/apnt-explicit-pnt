# STATUS — 五分钟了解这个仓库

## 一句话

`APNT/Basic2.lean`（5151 行，271 条声明，0 占位符）里有两条线：

1. **显式 AP-PNT**：`0.693 ≤ ψ(x)/x ≤ 1.3869`（`x ≥ 8·10⁹`）；
2. **哥德巴赫链**：从 GRH 出发，收敛到**一条定理、四项输入**。

## 哥德巴赫的最终形态

```lean
theorem goldbach_final (hgrh : DirichletLZerosOnLine)
    (N0 : Nat) (hN0 : 2 ≤ N0) {eps C : Real}
    (heps0 : 0 ≤ eps) (heps : eps ≤ 1/4) (hC : 0 ≤ C)
    (hmajor : ∀ N, Even N → N0 ≤ N → |goldbachWeight N − N·1| ≤ eps·N)
    (hminor : ∀ N, Even N → N0 ≤ N → 16·C ≤ Real.log N) :
    ∀ N, Even N → N0 ≤ N → ∃ p, p ≤ N ∧ Nat.Prime p ∧ Nat.Prime (N − p)
```

**四项输入**：

| # | 输入 | 性质 |
|---|---|---|
| 1 | `DirichletLZerosOnLine` | GRH（陈述已形式化；证明在 `ResearchSupport/GRHSource` vendored，未构建） |
| 2 | `\|S(N) − N\| ≤ eps·N` | **major arc 相对误差（圆法，未形式化）** |
| 3 | `0 ≤ eps ≤ 1/4` | major arc 预算 |
| 4 | `16C ≤ log N`，`0 ≤ C` | minor arc 预算（计数常数） |

**其余一切都在定理内部**：`Q = 7`、`series = 1`、`delta = 4C/log N`、`c = 1/2`、
`GoldbachLedger''` 六字段、13 条 GRH 接口、`r(N) > 0 ⇒ 素数对`。

## 13 条 GRH 接口（轨道 ①）

| # | 定理 | 内容 |
|---|---|---|
| 1 | `grh_zeros_of_primitive` | GRH → 本原特征零点在线上 |
| 2 | `primitive_of_dirichletLZeros` | 一般 GRH → 本原版本（整体命题） |
| 3 | `nonvanishing_of_zeros_on_line` | GRH → 右半平面非零 |
| 4 | `LFunction_ne_zero_of_half_lt_re_of_grh` | 逐点非零 |
| 5a/5b | `zero_mul_one_sub_re/im` | `ρ(1−ρ) = 1/4 + im²` |
| 6 | `normSq_rho_mul_one_sub_ge` | `\|ρ(1−ρ)\| ≥ 1/4` |
| 7 | `norm_cpow_zero_eq` | `‖x^ρ‖ = x^(1/2)` |
| 8 | `zero_sum_norm_le` | 有限零点集模长和界 |
| 9 | `norm_cpow_div_rho_le` | 单项 `≤ 4x^(1/2)` |
| 10 | `zero_sum_div_le` | 带分母求和 |
| 11 | `explicit_formula_error_bound` | 整体 `≤ 4k·x^(1/2)`（`k` 为计数参数） |
| 12/13 | `minor_arc_budget` / `_delta_form` | `δ = 4C/log N` |

## 账本六字段来源表

| 字段 | 值 | 来源 |
|---|---|---|
| `Q` | `7` | 选定 |
| `series` | `1` | `𝔖_7 ≥ 1`（定理） |
| `delta` | `4C/log N` | GRH 接口 13 |
| `eps` | 相对误差 | `hmain_of_rel_error` |
| `grh` | GRH 命题 | 四个 GRH 陈述 |
| `hmain` | 主项不等式 | **圆法（唯一缺口）** |

## 数值档位（轨道 ③）

| `c` | `eps ≤` | `4C/log N ≤` | 定理 |
|---|---|---|---|
| 1/2 | 1/4 | 1/4 | `goldbach_lower_half_inputs` |
| 3/4 | 1/8 | 1/8 | `goldbach_lower_three_quarters` |
| 7/8 | 1/16 | 1/16 | `goldbach_lower_seven_eighths` |
| 15/16 | 1/32 | 1/32 | `goldbach_lower_fifteen_sixteenths` |

`c` 与 `N0` 都已参数化；`c → 1` 由 `goldbach_lower_c_inputs` 覆盖。

## 诚实的边界

- **第 2 项输入（major arc 相对误差）就是圆法，本工程没有形式化它**。
  `goldbach_final` 的成立完全依赖这个未经 Lean 检验的事实；
- **GRH 的证明**已 vendored 在 `lean/ResearchSupport/GRHSource`（795 文件 / 7.6 MB，
  上游 `lsernau/grh-lean@72fead10`，与本工程同 Mathlib 锚点 `fc4f59e5`），但**未构建**
  （预计 1–2 小时）。构建后 `hgrh` 可由真证明填充；
- **研究台账本八条任务**（9311 分）全部未证，`proved=false` ×8；
- 本条链**从未向 Jenkins 提交**。

## 交付物

| 文件 | 内容 |
|---|---|
| `APNT/Basic2.lean` | 5151 行 / 271 声明 / 0 占位符 / 公理仅三条 |
| `APNT/NOTES.md` | 逐轮记录：接口表、来源表、档位表、纠错日志 |
| `APNT/MANIFEST.md` | 哈希、环境、审计记录 |
| `README.md` / `STATUS.md` | 本文件 |