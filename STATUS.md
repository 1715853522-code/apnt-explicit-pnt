# STATUS — 五分钟了解这个仓库

## 它是什么

显式 AP-PNT（算术级数上的 von Mangoldt 显式界）的 Lean 4 工件。
目标命题是哥德巴赫研究台 `L-goldbach-fixed-ap-bmor-psi` 路线的解析输入：

    |ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x),   3 ≤ q ≤ 105, gcd(a,q)=1, x ≥ 8·10⁹

本仓库**没有**证出这条命题，也不声称证出了。它做的是三件别的事：

1. 把能证的部分证到底（显式双侧界、归约结构、修正项）；
2. 把不能证的部分**精确地写成假设**（`DeskLedger` 的六个字段）；
3. 证明这些假设**恰好**对应研究台上已发布的任务（双向桥）。

## 已证什么（全部可编译、公理干净）

| 项 | 内容 |
|---|---|
| `ψ` 的显式双侧界 | `0.692 ≤ ψ(x)/x ≤ 1.3883`（x ≥ 8·10⁹） |
| `ψ_AP` 的上界 | `ψ_AP ≤ 1.3883x`；零类 `ψ_AP(x;q,0) ≤ x/(2520·log x)` |
| 修正项 | `CorrectionExplicit` **无条件成立**（组合计数 + `ω(q)≤3` + 数值不等式） |
| 归约路径 | 九条到 `BMORExplicit`：三路 1/3、二路、预算自由、`q ≤ 10` 前沿 |
| 逐类结构 | 既约类 ≤ ψ−C、非既约类 ≤ C、鸽巢、逐类夹逼（条件性） |

规模：3000+ 行、155+ 条声明、0 占位符、公理仅 `propext / Classical.choice / Quot.sound`。

## 还差什么（账本，编译期锁定）

```lean
structure DeskLedger where
  buthe      : ∀ x, 10^10 ≤ x → x ≤ 10^19 → -(0.94√x) ≤ ψ x - x
  bklnw      : ∀ x, e^40 ≤ x → x ≤ e^100 → |ψ x - x| < 1.93378e-8 * x
  deviations : ∀ q a x, 31 ≤ q ≤ 105 → … → |ψ_AP x q a - x/φ| ≤ x/(6720 log x)
  small      : ∀ q a x, 3 ≤ q ≤ 30 → … → |ψ_AP x q a - x/φ| ≤ x/(840 log x)
  lowRange   : ∀ q a x, … → 8·10⁹ ≤ x ≤ 10¹² → |ψ_AP x q a - x/φ| ≤ 4√x + log x
```

对应研究台八条任务、合计 **7314 分**：

| 任务 | 分值 | 认领数 |
|---|---|---|
| `cut-592a088bd…`（Büthe） | 965 | 0 |
| `cut-ddcd9943…`（BKLNW Table 8） | 820 | 0 |
| `cut-10977f96…`（正偏差） | 773 | 0 |
| `cut-d01ea712…`（负偏差） | 773 | 0 |
| `cut-bd41b4a6…`（小模数 3≤q≤30） | 1193 | 4 |
| `cut-09d6deb0…`（低段 8e9–9e9） | 1072 | 2 |
| `cut-9b9154c5…`（中段 8e9–5e11） | 859 | 0 |
| `cut-26840b97…`（中段 5e11–1e12） | 859 | 0 |

## 为什么这些任务证不了（诚实说明）

它们全部依赖 **ζ 零点表**或**零点自由区**，Mathlib 里两者都没有：
`ZeroFreeRegion` 全库 0 处命中，`NumberTheory/LSeries/WeakPNT.lean` 只有渐近陈述。

这不是"再努力一点"能补的缺口，是**论文级形式化**（月级工作量）。

## 你可以怎么用

| 你的角色 | 该做什么 |
|---|---|
| 想推进研究台 | 领一条上面的任务；证出来后用 `small_of_desk` / `bklnw_of_desk` / `deviations_of_desk` / `lowRange_of_desk` / `buthe_of_desk` 填进 `DeskLedger` |
| 想用本工件的结论 | `L.deliver` 一次给出五条研究台冻结命题的原样陈述 |
| 想检查它没骗人 | `python scripts/guard.py`（秒级：0 占位符 / 指纹 / 工单一致） |
| 想自己编译 | `lake exe cache get && lake build APNT`（Lean 4.36.0 + Mathlib `fc4f59e577`） |

## 六层结构

```
第 1 层  数学      显式界、九条归约路径、逐类二分
第 2 层  账本      DeskLedger（6 字段 = 8 条任务）
第 3 层  交付      DeskDeliveries + DeskLedger.deliver
第 4 层  元数据    TaskMeta（id/分值/认领数/区间/常数/去处）+ 四条 rfl/decide 自校验
第 5 层  守卫      scripts/guard.py + ci/guard.yml
第 6 层  对齐      八格双向桥（任务 ⇄ 账本，编译器验证）
```

## 诚实的局限

- **从未向 Jenkins 提交过任何证明**——整份工件里没有一条能在当前 Mathlib 下证完的研究台命题；
- 账本的六个字段**全部**是研究级假设，没有一条已经填上；
- 研究台会变（两天内任务总数 1789 → 1446，分值普涨），所以 `TaskMeta` 是**快照**，不是事实源。