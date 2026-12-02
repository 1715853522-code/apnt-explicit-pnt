# APNT — 显式 AP-PNT 与条件化哥德巴赫链（Lean 4）

单文件 `APNT/Basic2.lean`：**5763 行，297 条声明**（0 占位符），
公理仅 `propext` / `Classical.choice` / `Quot.sound`。

## 五分钟入口

读 [`STATUS.md`](STATUS.md)。它给出当前最强定理的完整签名、五项输入、以及诚实的边界。

## 两条线

### A. 显式 AP-PNT

`0.693 ≤ ψ(x)/x ≤ 1.3869`（`x ≥ 8·10⁹`），九条归约到 `BMORExplicit`。

### B. 哥德巴赫链（从 GRH 出发）

**36 条接口**，收敛到一条定理、**五项输入**：

```lean
theorem goldbach_lower_sharp_c (hgrh : DirichletLZerosOnLine)
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    (hN : Even N) (hN2 : 2 ≤ N) (hN64 : 64 ≤ N)
    {n : Nat} (f : Fin n → Complex)
    (hzero : ∀ k, 0 < (f k).re ∧ (f k).re < 1 ∧ L χ (f k) = 0)
    (hgrowth : ∀ k, (k : ℝ) + 1 ≤ |(f k).im|)
    (hrepr : |S(N) − N| ≤ ‖∑_{k<n} N^(f k)/((f k)(1−f k))‖) :
    (3/4 − 2/√N)·N/(log N)² ≤ r(N)
```

| # | 输入 | 性质 |
|---|---|---|
| 1 | `hgrh` | GRH |
| 2 | `hN`/`hN2`/`hN64` | 纯数值 |
| 3 | `hzero` | 零点在带内 |
| 4 | `hgrowth` | 增长条件（可检验） |
| 5 | `hrepr` | **显式公式（唯一实质缺口）** |

`eps = 2/√N` 与 `c = 3/4 − 2/√N` 都是**定义**，不是假设。

## 四次真实的假设减少

| 轮 | 假设 | 变化 |
|---|---|---|
| 32 | `hzero` 的 `re < 1` | 由 GRH + `re ≥ 1` 非零推出 |
| 35 | `htail : ∑1/t² ≤ 2` | 换成增长条件 |
| 39 | `heps0`/`heps` | `eps` 定义为 `2/√N` |
| 42 | `hC`/`hminor` | `C` 定义为 `log N/16` |
| 44 | `c = 1/2` | `eps = 2/√N` 使 `c` 升到 `3/4 − 2/√N` |

## 诚实的边界（逐项标注"是不是免费的"）

| 输入 | 是 GRH 的推论吗 | 说明 |
|---|---|---|
| `hgrh` | — | GRH 陈述已形式化；**证明** vendored 但未构建 |
| `hN` / `hN64` | 否 | 纯数值，调用者代入 |
| `hzero` | 否 | 零点定义；其中 `re < 1` **已由 GRH 推出** |
| **`hgrowth`** | **不是** | GRH 不限制虚部。真实零点经验上轻松满足（ζ 前几个零点高 14.13、21.02、… 而要求仅 `k+1`），但这是**经验断言而非定理**；弱于任何零点密度估计；**非空**（有 Lean 模型） |
| **`hrepr`** | 不是 | **显式公式 = 圆法**，Mathlib 完全没有 |

**`hgrowth` 与 `hrepr` 是两条真正的内容假设。** 其余三项不是本工件的负担。

其他已知边界：研究台账本八条任务全部未证；从未向 Jenkins 提交。

## 构建

    cd <repo>/lean
    lake env lean APNT\Basic2.lean     # ~45 s

Lean 4.36.0 + Mathlib `fc4f59e577`。

## 文件

| 文件 | 内容 |
|---|---|
| `APNT/Basic2.lean` | 全部内容（5763 行） |
| `APNT/NOTES.md` | 逐轮记录：接口表、纠错日志、审计 |
| `APNT/MANIFEST.md` | 哈希、环境、验证记录 |
| `STATUS.md` | 五分钟概览 |
| `ci/guard.yml` + `scripts/guard.py` | 结构守卫 |