# MANIFEST — APNT 工件归档

## 环境

| 项 | 值 |
|---|---|
| Lean | 4.36.0 (x86_64-w64-windows-gnu, commit 611c117b) |
| Lake | 5.0.0-src+611c117 |
| Mathlib | `fc4f59e577`（v4.36.0 钉版） |
| olean 缓存 | 4.2 GB（`cache.mathlib.org`） |
| 仓库 | `CGandGameEngineLearner/goldbach-proofs` @ `49c9ae6` |
| 本地路径 | `D:\goldbach-work\lean\APNT` |

## 文件

| 文件 | 大小 | SHA-256（前 16 位） |
|---|---|---|
| `Basic2.lean` | 376.6 KB | `d50f6b6fb8a5cde1…` |
| `CORRECTION.md` | 4 KB | `74f1a69b8dac9b47…` |
| `ImportTest.lean` | 0.2 KB | `bf346cf640f50267…` |
| `NOTES.md` | 220.9 KB | `2e3d45d2793fb432…` |
| `README.en.md` | 2.6 KB | `7ca42785b8df31e5…` |
| `README.md` | 1.2 KB | `95b75766bf23d7fe…` |

`Basic2.lean` 完整 SHA-256：`D50F6B6FB8A5CDE132EC150F3E3A5DFFD0C596301AA6717952189CF675BC2887`

## 验证记录（2026-11-30）

    lake env lean APNT\Basic2.lean
    → exit 0，约 33 s

    lake build APNT        （临时注册 `[[lean_lib]]`，构建后还原 lakefile.toml）
    → Build completed successfully (18254 jobs)，155 s
    → git status 干净

    import APNT.Basic2 + #check
    → 通过（见 ImportTest.lean）

    #print axioms（全部 91 条声明，逐条）
    → 91/91 均为 [propext, Classical.choice, Quot.sound]
    → 非标准公理 0 条，sorryAx 0 处

## 规模

| 指标 | 值 |
|---|---|
| 行数 | 7549 |
| 声明数 | 373 |
| 占位符 | 0 |
| 公理 | 仅 Lean 标准三条 |

## 定理清单（按层）

1. 定义与边界：`psiAP`、`sum_range_vonMangoldt_eq_psi`、`psiAP_one_zero`、
   `psiAP_eq_Icc`、`psiAP_zero`、`psiAP_one`、`psiAP_mono`、`psiAP_mod`、`psiAP_nonneg`
2. 弱上界：`psiAP_le_psi`、`psiAP_le_primeCounting_mul_log`、`psiAP_le_log4`、`psiAP_le_log4_sqrt`、`psi_le_log4_add_sqrt`、`sum_psiAP_eq_psi`、`sum_psiAP_ge`
3. 特征：`complexIsSepClosed`、`psiTwist`、`char_orthogonality`、`one_apply_nat`、
   `psiTwist_one`、`norm_psiTwist_le_psi`、`psiTwist_one_eq`
4. 分解：`totient_mul_psiAP`、`psiAP_eq_inv_totient_mul_sum`、`psiAP_eq_main_add`
5. 修正项：`psiNonCoprime`、`psi_eq_coprime_add_not`、`exists_prime_pow_of_vonMangoldt_ne_zero`、
   `exists_prime_dvd_of_not_coprime`、`card_primePowers_le`、`psiNonCoprime_le_card`、
   `prod_ge_210_of_four_primes`、`card_primeFactors_le_three`、`natLog_add_one_le`、
   `numeric_bound`、`correction_of_card_bound`、`correction_of_numeric`、`correctionExplicit_holds`
6. 接口与归约：`PsiExplicit`、`NonPrincipalExplicit`、`CorrectionExplicit`、`BMORExplicit`、
   `cut_of_bmor`、`cut_task_of_bmor`、`bmor_of_two`、`cut_task_of_two`、`bmor_of_components`、`nonPrincipal_of_each`、`nonPrincipal_one`、
   `PsiExplicitMul`、`psiExplicit_iff_mul`、`psiExplicit_relative`
7. 定性：`psiAP_tendsto`、`psiAP_asymptotic`、`psiAP_one_tendsto`、`psiAP_error_eventually`、`psi_div_tendsto_of_explicit`

## 未闭合（研究级）

* `PsiExplicit`：显式 PNT。相对误差形式为 `|ψ(x)−x|/x ≤ 1/(2520·log x)`（`psiExplicit_relative`），
  阈值 `8·10⁹`。Mathlib 只有 `θ(x) ≤ log 4·x` 与定性的 PNT。
* `NonPrincipalExplicit q`：逐特征显式界（等价于 Dirichlet L 函数的零点自由区）。
  `nonPrincipal_of_each` 已把 χ-和归约到单特征，`nonPrincipal_one` 已闭合 `q = 1`。

## 复现

    git clone https://github.com/CGandGameEngineLearner/goldbach-proofs
    cd goldbach-proofs/lean
    lake exe cache get
    lake env lean APNT/Basic2.lean

`APNT/` 未提交到仓库（`.git/info/exclude` 中），本目录即完整副本。
## 周期性全量验证（Round 37）

    lake env lean APNT\Basic2.lean  → exit 0, 250 s
    #print axioms（全部命题型声明）  → 155 条，全部 [propext, Classical.choice, Quot.sound]
    非标准公理                        → 0 条
    sorry / axiom 关键字              → 0 处
    guard.py                          → GUARD OK

注：文件里另有 17 条结构/非命题定义（DeskLedger、TaskMeta、psiAP 等），
#print axioms 对非命题不适用，故未纳入上述 155 条计数。
## 全量审计（Round 10 / 新目标第 10 轮）

    sorry 出现次数           0
    Prop := True 出现次数     0
    axiom 关键字             0
    admit                    0
    guard.py                 GUARD OK
    远端 vs 本地（3 文件）     字节数全部一致
    MANIFEST 数字 vs 实际      行数 4910 = 4910，声明 262 = 262

    #print axioms（262 条声明）：
      216 条仅 [propext, Classical.choice, Quot.sound]
        0 条非标准公理
       46 条不依赖任何公理（rfl / decide 类）

注：脚本用 `Select-String 'error'` 统计报错时会命中两个**定理名**（`psiAP_error_eventually`、
`explicit_formula_error_bound`），属误报；实际编译 exit 0。
## 全量审计（第 30 轮，第三次）

    sorry / Prop := True / axiom / admit   全部 0
    guard.py                               GUARD OK
    远端 vs 本地（4 文件）                  字节数全部一致
    MANIFEST 数字 vs 实际                   5477 行 / 286 声明，一致
    接口名核对（26 条）                     **0 条缺失**

    #print axioms（247 条 theorem/lemma）：
      240 条仅 [propext, Classical.choice, Quot.sound]
        0 条非标准公理
        0 条编译错误

本次新增检查项：**接口名核对**——把 NOTES 接口表里的 26 个名字逐个 grep，
确认代码里都存在。结果 0 缺失，说明文档与代码没有脱节。
## 全量审计（第 40 轮，第四次）

    sorry / Prop := True / axiom / admit   全部 0
    guard.py                               GUARD OK
    远端 vs 本地（4 文件）                  字节数全部一致
    MANIFEST 数字 vs 实际                   5742 行 / 296 声明，一致
    接口名核对（35 条）                     0 条缺失

    #print axioms（257 条 theorem/lemma）：
      250 条仅 [propext, Classical.choice, Quot.sound]
        0 条非标准公理
        0 条编译错误
## 全量审计（第 50 轮，第五次）

    sorry / Prop := True / axiom / admit   全部 0
    guard.py                               GUARD OK
    远端 vs 本地（5 文件）                  字节数全部一致
    MANIFEST 数字 vs 实际                   5901 行 / 300 声明，一致
    接口名核对（39 条）                     0 条缺失（第 48 轮已核）

    #print axioms（261 条 theorem/lemma）：
      254 条仅 [propext, Classical.choice, Quot.sound]
        0 条非标准公理
        0 条编译错误

五次审计（第 10、20、30、40、50 轮）全部通过。
## 全量审计（第 60 轮，第六次）

    sorry / Prop := True / axiom / admit   全部 0
    guard.py                               GUARD OK
    远端 vs 本地（5 文件）                  字节数全部一致
    MANIFEST 数字 vs 实际                   5981 行 / 306 声明，一致
    接口名核对（45 条）                     0 条缺失（第 58 轮）

    #print axioms（267 条 theorem/lemma）：
      260 条仅 [propext, Classical.choice, Quot.sound]
        0 条非标准公理
        0 条编译错误

六次审计（第 10/20/30/40/50/60 轮）全部通过。