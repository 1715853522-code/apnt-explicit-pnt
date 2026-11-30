# APNT — 显式 AP-PNT 的 Lean 4 骨架

目标命题：`|ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x)`，`3 ≤ q ≤ 105`，`x ≥ 8·10⁹`。

## 构建

    cd goldbach-work/lean
    lake build APNT          # 然后 import APNT.Basic2
    lake env lean APNT/Basic2.lean

Lean 4.36.0 + Mathlib `fc4f59e577`。

## 状态

* 1955 行，91 条声明，0 占位符
* 公理：`propext`、`Classical.choice`、`Quot.sound`（91 条逐条核验）
* SHA-256：`6029A006CC40729F7854DC3D12FFD4B3FA878EFCDBA529CB8D2C21480B0D6795`

## 归约结构（九条路径）

| 定理 | 输入 | 结论域 |
|---|---|---|
| `bmor_of_components` | PNT 1/3、χ 1/3、C 1/3 | q ≤ 105 |
| `bmor_of_two` | PNT 1/3、χ 1/3 | q ≤ 105 |
| `bmor_of_pnt_and_equi` | PNT 1/3、等分布 2/3 | q ≤ 105 |
| `bmor_of_pnt_and_chi` | PNT、χ | q ≤ 105 |
| `bmor_of_budgets` | `a + b ≤ 1` | q ≤ 105 |
| `bmor_of_three_budgets` | `a + b + c ≤ 1` | q ≤ 105 |
| `bmor_q10_budgets` | `a + b ≤ 7/9` | q ≤ 10 |
| `bmor_q10_relaxed` / `bmor_q10_pnt59` | 前沿的两个端点 | q ≤ 10 |

无条件闭合：`correctionExplicit_holds`、`correction_q10`、`nonPrincipal_of_card_one`。
未闭合（研究级）：`PsiExplicit`、`NonPrincipalExplicit q`（q ≥ 3）。