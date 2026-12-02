# STATUS — 五分钟了解这个仓库

## 一句话

`APNT/Basic2.lean`：**7064 行，354 条声明**（301 定理/引理 + 40 定义/结构），
**0 占位符**，公理仅 `propext` / `Classical.choice` / `Quot.sound`。

两条线都从 GRH 出发，都到了 Mathlib 的能力边界。

## A. ψ 的显式界

| 定理 | 内容 | 条件 |
|---|---|---|
| `psi_lower_explicit_693` | `0.693·x ≤ ψ(x)` | **无条件**（x ≥ 8·10⁹） |
| `psi_upper_explicit_13869` | `ψ(x) ≤ 1.3869·x` | **无条件** |
| **`psi_grh_two_sided`** | **`(1−ε)x ≤ ψ(x) ≤ (1+ε)x`**（`x ≥ 4/ε²`） | GRH + 显式公式 |
| `psi_lower_grh_9999` / `psi_upper_grh_10001` | `0.9999x ≤ ψ ≤ 1.0001x` | 同上，`ε = 10⁻⁴` |

**相对误差从 50% 压到 0.01%**（条件于 GRH）。

## B. 哥德巴赫链

`goldbach_lower_four_inputs`：四项输入 → `(3/4 − 2/√N)·N/(log N)² ≤ r(N)`。

## C. 研究台账本（9311 分）

`DeskLedger` 有 5 个字段（对应研究台下发的 8 条任务）。**其中 4 个已由 GRH 推出**：

| 字段 | 定理 | 状态 |
|---|---|---|
| `deviations` | `deviations_of_grh` | ✅ |
| `small` | `small_of_grh` | ✅ |
| `lowRange` | `lowRange_of_grh` | ✅ |
| `bklnw` | `bklnw_of_grh` | ✅ |
| `buthe` | — | ❌ 见下 |

```lean
theorem deskLedger_of_grh_final
    (hpsi : ∀ q a x, 3 ≤ q → q ≤ 105 → … → |ψ(x;q,a) − x/φ(q)| ≤ 2·x^(1/2))
    (hpsirel : ∀ x, e^40 ≤ x → x ≤ e^100 → |ψ x − x| ≤ 2·√x)
    (hbuthe : …) : DeskLedger
```

## D. `BMORExplicit`（研究台核心任务）

```lean
theorem bmor_of_explicit_formula (hgrh) (hEF : ∀ q a x, …) : BMORExplicit
```

**两条数值假设都已被证掉**：

| 曾经是假设 | 现在 |
|---|---|
| `hbound : 2√x ≤ x/(840 log x)` | ✅ `bmor_hbound`，**无条件** |
| `hpsi` 的 `2√x` | ✅ `psiAP_abs_le_two_sqrt`，由接口 31 推出 |

## E. 第一个零点计数

```lean
noncomputable def zetaZeroCount (T : Real) : Nat :=
  (Metric.closedBall 0 T ∩ riemannZetaZeros).ncard
theorem zetaZeroCount_finite (T) : …
theorem zetaZeroCount_mono {T₁ T₂} (h : T₁ ≤ T₂) : …
```

接的是 Mathlib 2026 新增的 `NumberTheory/LSeries/ZetaZeros.lean`。

## 诚实的边界：两条路被实测排除

| 缺口 | 排除方式 | 需要什么 |
|---|---|---|
| **`hrepr`**（圆法） | grep 全 Mathlib：Poisson 求和 / 指数和 / Vinogradov **全无** | 上述三件套 |
| **`buthe`**（`c ≤ 0.94` 的 ψ 下界） | Mathlib 无零点计数、无辐角原理、**连"临界带内存在零点"都没证** | 复 Stirling + 辐角原理 + ζ 凸界 |
| **`hgrh`**（GRH 本身） | `lake build GRHCompact` 实测失败：API 漂移（3 个模块）+ 内存不足（15.7 GB vs 24 GB） | 更小的机器负载或上游适配 |

**三条缺口都不是"补几个引理"能解决的。**

## 验证

七次全量审计（第 10/20/30/40/50/70/80 轮）全部通过：
0 `sorry`、0 `Prop := True`、0 `admit`、0 非标准公理、guard 五项检查、远端与 staging 逐字节一致。

## 交付物

| 文件 | 内容 |
|---|---|
| `APNT/Basic2.lean` | 7064 行 / 354 声明 |
| `APNT/NOTES.md` | 逐轮记录 + 侦察汇总 + 纠错日志 |
| `APNT/MANIFEST.md` | 哈希、环境、审计链 |
| `scripts/guard.py` | 五项结构守卫 |