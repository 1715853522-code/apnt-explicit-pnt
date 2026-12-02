# STATE — 一页纸状态（下一轮从这里读）

> 本文件是**唯一的状态入口**。NOTES.md（230 KB）只追加、不整读；检索用 grep。

## 当前层

**L3 — 圆法接口**（M1 里程碑接近完成）

## 里程碑完成度

| 里程碑 | 交付物 | 完成度 | 下一动作 |
|---|---|---|---|
| **M1** 圆法接口 | `CircleMethodSplit` / `goldbachWeight_lower_of_split` / `goldbachWeight_pos_of_split` / `exists_prime_pair_of_split` / **`majorArc_main_term_840` / `_seven` / `goldbachWeight_pos_of_1682`** | **100%** | ✅ 完成（840 → 阈值 N ≥ 1682） |
| **M2** minor 预算 | `goldbachWeight_lower_of_minor_budget` + **`goldbachWeight_pos_of_logN_budget`**（缺口 = `C·logN < (1−ε)𝔖`）+ **`minor_budget_caps_out`**（封顶：`C·N·logN > 1.32N`） | **45%** | 封顶已证；二元需 Vaughan+Weyl（3000–4000 行）或陈氏——**标注外部输入** |
| **M3** 例外计数 | — | **10%** | 先改 `goldbachException` 为「偶数 N」，再证 `≤ X/log X` |
| **M4** 合成 | — | **0%** | 依赖 M1–M3 |

## 账本依赖表（`DeskLedger` 五字段）

| 字段 | 依赖 | 性质 |
|---|---|---|
| `deviations` | `deviations_of_grh_pi`（π²/6，余量 3.27×）或 `deviations_of_grh`（常数 2） | GRH + `hEF` |
| `small` | `bmor_of_pi_sqrt`（π²/6，余量 2.84×）或 `small_of_grh`（常数 2） | GRH + `hEF` |
| `lowRange` | `lowRange_of_grh` | 平凡 |
| `bklnw` | `bklnw_of_grh` | GRH + 零点集 |
| **`buthe`** | **外部输入（Büthe 2018, Math. Comp. 87）** | **文献** |

## 未证假设（全部已标注形状）

| 名称 | 形状 | 状态 |
|---|---|---|
| **`hEF`** | `∀ q a x, … → ∃ 零点集, \|ψ_AP − x/φ\| ≤ ‖∑ x^ρ/(ρ(1−ρ))‖` | **建模简化**：零点集只覆盖平凡特征（ζ），q>1 时数学上不完备 |
| `hpsirel` | `∀ x ∈ [e⁴⁰,e¹⁰⁰], \|ψ x − x\| ≤ 2√x` | 一元版，同 `hEF` |
| `hbuthe` | `−(0.94√x) ≤ ψ x − x`（`[10¹⁰,10¹⁹]`） | 外部输入（文献） |
| `hgrh` | `DirichletLZerosOnLine` | 陈述已形式化；vendored 证明构建失败（API 漂移 + 内存） |

## 关键数值（可复查）

| 量 | 值 |
|---|---|
| `π²/6` | 1.6449（`pi_sq_div_six_lt` 给 `< 1.65375`） |
| `840` 界临界点 | `x* = 8.026·10⁸ < 8·10⁹`，余量 **2.84×** |
| `6720` 界临界点 | `x* = 7.676·10¹⁰ < 10¹²`，余量 **3.27×** |
| 三预算缺口临界 | `x* = 9.0296·10⁹`（缺口带宽 1.03·10⁹） |
| `∑1/(1/4+γ²)` 真值 | 0.046191（RH 下），我们最好给 1.32（growth 最坏情形） |

## 下一步（3 条，按优先）

1. ~~M1 → 100%~~ ✅ 已完成（`majorArc_main_term_840` + `_seven` + `goldbachWeight_pos_of_1682`）
2. **M3 前置**：改 `goldbachException` 为「偶数 N」——否则 `#{N≤X : r(N)=0} ≥ X/2 ≫ X/log X` 使断言为假
3. **M2**：Parseval 路线把 `M` 具体成 `C·N·log N`

## 验证口径

每轮：`lake env lean APNT\Basic2.lean` exit 0、0 `sorry`、0 非标准 axiom、`guard.py` 五项 OK、远端 = staging。
每 10 轮全量审计；每 50 轮阶段总结。
