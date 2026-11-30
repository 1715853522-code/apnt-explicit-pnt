# 修正项 `CorrectionExplicit` 的完整证明链

这是整份形式化里唯一一段**从零到闭合、不依赖任何研究级输入**的部分：`ψ_AP` 与 `x/φ(q)` 之间那个"共享素因子修正项" `C(x,q)`，最终被压到预算的 1/3 以内。下面按 Lean 定理名逐步展开。

---

## 1. 修正项的定义

    C(x,q) = ∑_{n ≤ x, gcd(n,q) > 1} Λ(n)

对应 `psiNonCoprime x q`。它来自特征分解里主特征的那一项：主特征 `χ₀` 在非单位处取 0，于是

    ψ(x,1) = ψ(x) − C(x,q)

即 `psiTwist_one_eq`。把它代进 `φ(q)·ψ_AP = ∑_χ χ̄(a)·ψ(x,χ)`，就得到三段分解 `psiAP_eq_main_add`。

---

## 2. 组合计数：只有素数幂会贡献

`Λ(n) ≠ 0` 当且仅当 `n` 是素数幂（`vonMangoldt_ne_zero_iff` + `isPrimePow_nat_iff`）。给出

    exists_prime_pow_of_vonMangoldt_ne_zero :
      Λ n ≠ 0 → ∃ p k, p.Prime ∧ 0 < k ∧ p^k = n

再加上"非既约必有公共素因子"（`exists_prime_dvd_of_not_coprime`，用 `Nat.exists_prime_and_dvd` 作用于 `gcd n q`），得到：修正项里的每个非零贡献，其底数 `p` 都整除 `q`。

于是支撑集落在

    ⋃_{p | q} { p^(k+1) : k < log₂x + 1 }

上。用 `Finset.card_biUnion_le` + `Finset.card_image_le` 数基数：

    card_primePowers_le :
      |{n ≤ x : ¬Coprime n q ∧ Λ n ≠ 0}| ≤ ω(q)·(log₂x + 1)

---

## 3. 逐项压到 log x

对 `n ≤ x` 有 `Λ(n) ≤ log n ≤ log x`（`vonMangoldt_le_log` + `Real.log_le_log`），所以

    psiNonCoprime_le_card :
      C(x,q) ≤ ω(q)·(log₂x + 1)·log x

---

## 4. `ω(q) ≤ 3`（q ≤ 105）

四个不同素数的乘积至少是 `2·3·5·7 = 210`：

    prod_ge_210_of_four_primes

证明用 `Finset.orderEmbOfFin` 把 `t` 按大小序嵌入 `Fin 4`，逐个推 `e 0 ≥ 2`、`e 1 ≥ 3`、`e 2 ≥ 5`、`e 3 ≥ 7`（每一步用素性排除 4、6）。

若 `ω(q) ≥ 4`，取四元子集 `t`，则 `210 ≤ t.prod id ∣ q`，故 `210 ≤ q ≤ 105`，矛盾：

    card_primeFactors_le_three : q ≤ 105 → ω(q) ≤ 3

---

## 5. 数值不等式（唯一需要具体常数的一步）

要证（`x ≥ 8·10⁹`）：

    3·(log₂x + 1)·log x ≤ x / (2520·log x)

三步：

1. **`log₂x + 1 ≤ 2·log x`**（`natLog_add_one_le`）
   由 `2^(log₂x) ≤ x` 取对数得 `log₂x·log 2 ≤ log x`；用 `log 2 ≥ 0.693`
   得 `1/log 2 ≤ 1.45`，再用 `log x ≥ log 8 = 3·log 2 ≥ 2.079` 吸收 `+1`。

2. **`log x ≤ 16·x^(1/16)`**（`Real.log_le_rpow_div`，`t = 1/16`）
   于是 `log³x ≤ 4096·x^(3/16)`，代回得

       15120·log³x ≤ 61 931 520·x^(3/16)

3. **`x^(13/16) ≥ 61 931 520`**
   因为 `x ≥ 8·10⁹ ≥ 4¹⁶`，故 `x^(1/16) ≥ 4`，从而 `x^(13/16) ≥ 4¹³ = 67 108 864`。
   于是 `61 931 520·x^(3/16) ≤ x^(13/16)·x^(3/16) = x`。

这就是 `numeric_bound`。**指数取 `1/8` 会得到约 `10¹¹` 的阈值，差一个量级；取 `1/16` 刚好落在 `8·10⁹` 以内，余量 8%。**

---

## 6. 总装

    correction_of_card_bound : ω(q) ≤ 3 → 数值不等式 → C ≤ x/(2520·log x)
    correction_of_numeric    : 3 ≤ q ≤ 105 → C ≤ x/(2520·log x)
    correctionExplicit_holds : CorrectionExplicit      -- 无条件

`CorrectionExplicit` 原定义量化了 `q ≤ 105`（含 `q = 0`），而 `q = 0` 时
`Coprime n 0 ↔ n = 1`，修正项等于 `ψ(x) − Λ(1) ≈ x`，命题为假。已改为 `3 ≤ q → q ≤ 105`。

---

## 依赖图

    psiNonCoprime (定义)
        ├─ exists_prime_pow_of_vonMangoldt_ne_zero
        ├─ exists_prime_dvd_of_not_coprime
        └─ card_primePowers_le ──► psiNonCoprime_le_card
                                        │
    prod_ge_210_of_four_primes ──► card_primeFactors_le_three
                                        │
    natLog_add_one_le ──► numeric_bound ─┴──► correction_of_card_bound
                                                   │
                                        correctionExplicit_holds
