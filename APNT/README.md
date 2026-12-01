# APNT — 显式 AP-PNT 与条件化哥德巴赫链（Lean 4）

单文件 `Basic2.lean`：**4607 行，241 条声明**（202 定理/引理 + 29 定义 + 9 结构），**0 占位符**，
公理仅 `propext` / `Classical.choice` / `Quot.sound`。

## 构建

    cd <goldbach-proofs>/lean
    lake env lean APNT\Basic2.lean     # 直接检查（约 45–160 s）
    lake build APNT                    # 需先在 lakefile.toml 加 [[lean_lib]] name = "APNT"

Lean 4.36.0 + Mathlib `fc4f59e577`。

## 两条主线

### A. 显式 AP-PNT

* ψ 双侧界：`psi_lower_explicit_693 : 0.693·x ≤ ψ x`、`psi_upper_explicit_13869 : ψ x ≤ 1.3869·x`（`x ≥ 8·10⁹`）
* 修正项无条件：`correctionExplicit_holds`
* 九条归约：`bmor_of_components` / `bmor_of_two` / `bmor_of_pnt_and_equi` / `bmor_of_chi` /
  `bmor_of_budgets` / `bmor_of_three_budgets` / `bmor_q10_budgets` / `bmor_q10_relaxed` / `bmor_q10_pnt59`
* 逐类：`psiAP_le_max`、`psiAP_le_max_quant`、`psiAP_zero_class_le`、`coprime_part_ge`

### B. 哥德巴赫链

| 层 | 关键声明 |
|---|---|
| 定义 | `goldbachRep`、`goldbachWeight`、`goldbachException` |
| 无条件 | `goldbachWeight_nonneg`、`goldbachRep_mul_log2_sq_le_weight`、`goldbachWeight_le_rep_mul_log_sq`、`goldbachRep_ten`、`psi`/`Λ` 对接、`goldbachRep_le_13869`（`r ≤ 2.89·N·log N`） |
| 奇异级数 | `singularFactor`、`singularSeriesTrunc`、`singularSeriesTrunc_two`、`singularSeriesTrunc_seven_ge_one`、`singularSeriesTrunc_eq_zero_of_odd`、`singularFactor_bounds` |
| 账本 | `GoldbachLedger'`、`GoldbachLedger''`、`goldbach_lower_of_ledger''` |
| 条件结论 | `goldbach_large_even_relaxed`、`goldbachRep_ge_one`、`goldbachException_le_const`、`almost_all_goldbach` |
| GRH | `RiemannZetaZerosOnLine`、`DirichletLNonvanishingRightOfHalf`、`DirichletLZerosOnLine`、`PrimitiveDirichletLZerosOnLine` |

## 唯一的实质缺口

`GoldbachLedger''.hmain`：`(1−ε)·N·𝔖(N) − δN ≤ S(N)`（圆法 major arc 主项）。
Mathlib 无圆法；文献：Hardy–Wright Ch. 19、Montgomery–Vaughan Ch. 9。

## GRH 的地位

四个 `def` 逐字抄自 `lsernau/grh-lean` 的 `grh-compact/src/Statements.lean`（783 字节），
在本工程下原样编译。**只引用陈述，不引用证明**（其 toolchain 为 Lean 4.35.0 + Mathlib `56a00585`）。
GRH 支撑"几乎所有偶数"，**推不出**"每个偶数"。

## 文件

| 文件 | 内容 |
|---|---|
| `Basic2.lean` | 全部内容（4607 行） |
| `NOTES.md` | 逐轮记录：分层、账本演化、逐字核对、踩坑、数值表 |
| `CORRECTION.md` | 修正项完整证明链 |
| `MANIFEST.md` | 哈希、环境、验证记录 |
| `ImportTest.lean` | `import APNT.Basic2` 冒烟测试 |