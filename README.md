# apnt-explicit-pnt

显式 AP-PNT 与**条件化哥德巴赫链**的 Lean 4 工件。

两条主线，都在一个文件 `APNT/Basic2.lean` 里：

1. **ψ 的显式双侧界**：`0.693 ≤ ψ(x)/x ≤ 1.3869`（`x ≥ 8·10⁹`），以及九条到 `BMORExplicit` 的归约路径；
2. **哥德巴赫链**：从 `r(N)`/`S(N)` 的定义到"大偶数是两素数之和"（条件于圆法输入），
   外加**无条件**的 `r(N) ≤ 2.89·N·log N`。

## 60 秒上手

```bash
git clone https://github.com/1715853522-code/apnt-explicit-pnt
cd apnt-explicit-pnt
python scripts/guard.py           # 秒级自检：0 占位符 / 指纹一致 / 工单一致
```

（编译需要 Lean 4.36.0 + Mathlib `fc4f59e577`；本仓库不含 olean，只含源文件。）

## 现在有什么

| 项 | 数值 |
|---|---|
| 主文件 | `APNT/Basic2.lean`，**4607 行**，**241 条声明**（202 定理/引理、29 定义、9 结构） |
| 占位符 | **0** |
| 公理 | 逐条核验：仅 `propext` / `Classical.choice` / `Quot.sound` |
| ψ 显式界 | `0.693 ≤ ψ(x)/x ≤ 1.3869`（`x ≥ 8·10⁹`） |
| 归约路径 | 九条到 `BMORExplicit`（三路 / 二路 / 预算 / `q ≤ 10` 前沿） |
| 哥德巴赫 | `r(N)`/`S(N)` 定义、奇异级数、条件下界、**无条件上界**、例外集 |

## 哥德巴赫部分（新增）

| 定理 | 陈述 | 条件 |
|---|---|---|
| `goldbachWeight_nonneg` | `0 ≤ S(N)` | 无 |
| `goldbachRep_mul_log2_sq_le_weight` | `r(N)·(log 2)² ≤ S(N)` | 无 |
| `goldbachWeight_le_rep_mul_log_sq` | `S(N) ≤ r(N)·(log N)²` | 无 |
| `singularSeriesTrunc_two` | `𝔖_2(N) = 2`（`N` 偶） | 无 |
| `singularSeriesTrunc_seven_ge_one` | `𝔖_7(N) ≥ 1`（`N` 偶） | 无 |
| `singularSeriesTrunc_eq_zero_of_odd` | `𝔖_Q(N) = 0`（`N` 奇） | 无 |
| `goldbachRep_ten` | `r(10) = 3` | 无（`decide`） |
| `goldbachRep_le_13869` | `r(N) ≤ 2.89·N·log N` | **无** |
| `goldbach_lower_of_ledger''` | `r(N) ≥ N((1−ε)𝔖 − δ)/(log N)²` | `GoldbachLedger''` |
| `goldbach_large_even_relaxed` | 偶数 `N ≥ 10¹²` 是两素数之和 | `GoldbachLedger''`，`ε+δ ≤ 1/2` |
| `goldbachException_le_const` | 例外数 `≤ 10¹² + 1` | `GoldbachLedger''` |
| `almost_all_goldbach` | 例外数 `≤ εX`（最终） | 例外数 `≤ X/log X` |

## 还差什么

**一个缺口**：`GoldbachLedger''` 的 `hmain`（major arc 主项 `S(N) ≥ (1−ε)N𝔖 − δN`）。
这是圆法输入，Mathlib 里没有；文献：Hardy–Wright Ch. 19、Montgomery–Vaughan Ch. 9。

**GRH**：`RiemannZetaZerosOnLine` / `DirichletLZerosOnLine` 等四个陈述逐字抄自
`lsernau/grh-lean` 的 `grh-compact`（783 字节），**只引用陈述，不引用证明**
（其 toolchain 为 Lean 4.35.0 + Mathlib `56a00585`，与本工程 4.36.0 + `fc4f59e5` 不兼容）。
GRH 只支撑"几乎所有偶数"，**推不出**"每个偶数"。

## 研究台账本（编译期锁定）

八条任务、合计 **8023 分**，`ledger_total : ledgerPoints = 8023 := by decide`。
`DeskLedger` 六字段填满后，`ledger_bmor_full` 给出完整定义域上的 BMOR。

详见 [`STATUS.md`](STATUS.md) 与 [`APNT/NOTES.md`](APNT/NOTES.md)。