# APNT — 显式 AP-PNT 的 Lean 4 骨架

目标命题：`|ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x)`，`3 ≤ q ≤ 105`，`x ≥ 8·10⁹`
（哥德巴赫研究台 `L-goldbach-fixed-ap-bmor-psi` 路线的解析输入）。

## 构建与复用

    cd D:\goldbach-work\lean
    lake env lean APNT\Basic2.lean      # 直接检查
    lake build APNT                     # 生成 olean 后可 import APNT.Basic2

Lean 4.36.0 + Mathlib `fc4f59e577`。

## 状态

* 行数 1205，声明 68，占位符 0
* 公理：`propext`、`Classical.choice`、`Quot.sound`
* SHA-256：`1A09919E850101A6BF53EB3686BAAC9A34276C4A1BAC02E7C6AB801EB880B617`

## 主定理

    bmor_of_two      : PsiExplicit → (∀ q, NonPrincipalExplicit q) → BMORExplicit
    cut_task_of_two  : 同上 ⇒ 研究台下发的拆题冻结命题

## 已闭合（无条件）

* `correctionExplicit_holds`：修正项 `C(x,q) ≤ x/(2520·log x)`（组合计数 + ω≤3 + 数值不等式）
* `nonPrincipal_of_card_one` / `nonPrincipal_two`：平凡特征情形（q ∈ {1,2}）
* `psiAP_tendsto` / `psiAP_asymptotic` / `psiAP_error_eventually`：定性侧（接 Mathlib 的 PNT-AP）
* `psi_div_tendsto_of_explicit`：定量 ⇒ 定性
* `sum_psiAP_ge`：类平均的显式下界 `0.693x − log(x+2)`
* `psiAP_le_log4_sqrt`：显式上界 `1.386x + 2√x·log x`

## 未闭合（研究级）

* `PsiExplicit`：显式 PNT，相对精度 `1/(2520·log x)`（`psiExplicit_relative`）
* `NonPrincipalExplicit q`（q ≥ 3）：逐特征显式界（`nonPrincipal_of_each` 已归约）

## 文件

| 文件 | 作用 |
|---|---|
| `Basic2.lean` | Lean 主体 |
| `MANIFEST.md` | 哈希、环境、验证记录 |
| `CORRECTION.md` | 修正项完整证明链 |
| `NOTES.md` | 七层结构 + 复用方式 + 踩坑清单 + 数值差距表 |
| `README.md` / `README.en.md` | 中英文清单 |
| `ImportTest.lean` | `import APNT.Basic2` 冒烟测试 |

## 声明清单

- `psiAP`
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- `:`
- ``
- ``
- `:`
- `psiTwist`
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- `psiNonCoprime`
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- `:`
- ``
- `:`
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- `:`
- ``
- ``
- `:`
- ``
- ``
- ``
- ``
- `:`
- `:`
- `:`
- ``
- ``
- ``
- ``
- ``
- ``
- ``
- `:`
- `:`
- ``
- `:`
- ``
- ``
- `:`
- ``