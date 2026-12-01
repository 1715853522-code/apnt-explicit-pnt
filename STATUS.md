# STATUS — 五分钟了解这个仓库

## 它是什么

两个 Lean 4 工件，共用一个文件 `APNT/Basic2.lean`（4607 行，241 条声明，0 占位符）：

| 线 | 内容 | 终点 |
|---|---|---|
| **A. 显式 AP-PNT** | `ψ` 的双侧显式界、九条到 `BMORExplicit` 的归约、研究台账本 | `\|ψ_AP − x/φ\| ≤ x/(840 log x)` |
| **B. 哥德巴赫链** | `r(N)`/`S(N)` 定义 → 奇异级数 → 圆法账本 → 下界 | 偶数 `N ≥ 10¹²` 是两素数之和 |

两条线在最后一环交汇：`S(N) ≤ log N · ψ(N)`，于是 `ψ` 的显式界给出 `r(N)` 的**无条件上界**。

## 无条件证的（全部可编译、公理干净）

| 项 | 陈述 |
|---|---|
| ψ 双侧界 | `0.693 ≤ ψ(x)/x ≤ 1.3869`（`x ≥ 8·10⁹`） |
| 逐类上界 | `ψ_AP(x;q,a) ≤ max(1.3869x, x/(2520 log x))` |
| 修正项 | `CorrectionExplicit` 无条件成立 |
| 哥德巴赫定义 | `r(10) = 3`、`r(9) = 2`、`r(8) = 2`（`decide`） |
| 加权和夹逼 | `r·(log 2)² ≤ S ≤ r·(log N)²` |
| 奇异级数 | `𝔖_2 = 2`、`𝔖_7 ≥ 1`、奇数时 `𝔖_Q = 0`、`1/4 ≤ f_p ≤ 2` |
| **r 的上界** | **`r(N) ≤ 2.89·N·log N`**（`N ≥ 8·10⁹`） |
| 密度最后一步 | 例外数 `≤ X/log X` ⇒ 密度 → 0 |

## 条件证的（假设写成显式字段）

```lean
structure GoldbachLedger'' (N : Nat) where
  Q : Nat
  series : Real                          -- 𝔖(N)
  hle : series ≤ singularSeriesTrunc Q N
  eps delta : Real
  hmain : (1 − eps) * N * series − delta * N ≤ goldbachWeight N   -- 圆法主项
  hdel  : 0 ≤ delta
  grh : DirichletLZerosOnLine            -- 来源标注，不参与推导
```

| 结论 | 假设 |
|---|---|
| `r(N) ≥ N((1−ε)𝔖 − δ)/(log N)²` | `GoldbachLedger''` |
| 偶数 `N ≥ 10¹²` 是两素数之和 | 账本 + `𝔖 ≥ 1` + `ε+δ ≤ 1/2` |
| 例外数 `≤ 10¹² + 1`（常数！） | 同上 |
| 例外数 `≤ εX`（almost-all） | 例外数 `≤ X/log X` |

**常数例外界 = ALL；`εX` 界 = ALMOST-ALL。** 两者不能互换。

## 还差什么（唯一的实质缺口）

`hmain`：`S(N) ≥ (1−ε)·N·𝔖(N) − δN`。这是圆法的 major arc 主项估计。
Mathlib 里没有圆法；文献：Hardy–Wright Ch. 19、Montgomery–Vaughan Ch. 9。

**注意**：objective 原本要求"用账本 `small(840)`/`deviations(6720)` 证 major arc 主项"——
实际做下来这两者接不上：major arc 需要 `[N−N/log N, N+N/log N]` 整段上的分布信息，
而账本给的是单点界。这条偏离记录在此，不隐藏。

## GRH 的地位

`RiemannZetaZerosOnLine`、`DirichletLNonvanishingRightOfHalf`、`DirichletLZerosOnLine`、
`PrimitiveDirichletLZerosOnLine` 四个 `def` **逐字抄自** `lsernau/grh-lean` 的
`grh-compact/src/Statements.lean`（全文 783 字节，只 `import Mathlib`），
在本工程（Lean 4.36.0 + Mathlib `fc4f59e5`）下**原样编译通过**。

| | grh-compact | 本工程 |
|---|---|---|
| Lean | v4.35.0 | 4.36.0 |
| Mathlib | `56a005855ea1` | `fc4f59e5` |

**只引用陈述，不引用证明**。`grh-compact` 的规模：`src/Lib` 573 + `src/New` 219 = 792 模块，76k 行。

**GRH 能推到哪**：几乎所有偶数（例外集密度 0）。
**推不到哪**：每个偶数。minor arc 在 GRH 下只到 `N^{3/4+ε}`，而主项 `𝔖N/log²N` 更小。
本工程**没有**、也不会写 `GRH → ∀ 偶数, ∃ p q`。

## 研究台账本（编译期锁定）

八条任务、合计 **8023 分**：

| 任务 | 分值 | 认领 |
|---|---|---|
| `cut-592a088bd…`（Büthe） | 1053 | 0 |
| `cut-ddcd9943…`（BKLNW Table 8） | 909 | 1 |
| `cut-10977f96…`（正偏差） | 862 | 0 |
| `cut-d01ea712…`（负偏差） | 862 | 0 |
| `cut-bd41b4a6…`（小模数 3≤q≤30） | 1282 | 4 |
| `cut-09d6deb0…`（低段 8e9–9e9） | 1161 | 1 |
| `cut-9b9154c5…`（中段 8e9–5e11） | 947 | 0 |
| `cut-26840b97…`（中段 5e11–1e12） | 947 | 0 |

研究台总目录 4872 条，已证 **2391（49%）**，而账本八条**已证 0 条**。

## 诚实的局限

- **从未向 Jenkins 提交**：账本八条全部是研究级，没有一条被证出；
- 哥德巴赫的 ALL 结论**依赖圆法假设**，不是无条件定理；
- 研究台会变（任务下线、分值上涨），`TaskMeta` 是**快照**不是事实源；
- 本仓库不含 olean，编译需要自备 Lean 4.36.0 + Mathlib `fc4f59e577`。