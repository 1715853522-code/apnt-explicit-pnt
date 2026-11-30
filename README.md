# apnt-explicit-pnt

显式 AP-PNT 的 Lean 4 工件：**已证到哪、还差什么、差的东西值多少分**，三件事都写在这一个仓库里。

目标命题（哥德巴赫研究台 `L-goldbach-fixed-ap-bmor-psi` 路线的解析输入）：

    |ψ(x;q,a) − x/φ(q)| ≤ x / (840 · log x),   3 ≤ q ≤ 105, gcd(a,q)=1, x ≥ 8·10⁹

## 60 秒上手

    git clone https://github.com/1715853522-code/apnt-explicit-pnt
    cd apnt-explicit-pnt
    python scripts/guard.py        # 秒级自检：0 占位符 / 指纹一致 / 工单不注水

    # 有 Mathlib 缓存时（Lean 4.36.0，Mathlib fc4f59e577）：
    lake exe cache get
    lake build APNT
    lake env lean APNT/ImportTest.lean

## 现在有什么

| 项 | 数值 |
|---|---|
| 主文件 | `APNT/Basic2.lean`，2859 行，146 条声明 |
| 占位符 | 0 |
| 公理 | 声明逐一核验：`propext` / `Classical.choice` / `Quot.sound` |
| 已证的显式界 | `0.692 ≤ ψ(x)/x ≤ 1.3883`（x ≥ 8·10⁹） |
| 归约路径 | 九条到 `BMORExplicit`（三路/二路/预算/前沿） |

## 还差什么（账本，编译期锁定）

```lean
structure DeskLedger where
  buthe      : ∀ x, 10^10 ≤ x → x ≤ 10^19 → -(0.94√x) ≤ ψ x - x
  bklnw      : ∀ x, e^40 ≤ x → x ≤ e^100 → |ψ x - x| < 1.93378e-8 * x
  deviations : ∀ q a x, 31 ≤ q ≤ 105 → … → |ψ_AP x q a - x/φ| ≤ x/(6720 log x)
  small      : ∀ q a x, 3 ≤ q ≤ 30 → … → |ψ_AP x q a - x/φ| ≤ x/(6720 log x)
```

填满这四个字段，`ledger_psi_lower` / `ledger_psi_both` / `ledger_bmor` / `ledger_bmor_all` 四条推论自动到手
（`ledger_bmor_all` 覆盖 **3 ≤ q ≤ 105 全模数**）。

| 研究台任务 | 分值 | 区间 | 常数 |
|---|---|---|---|
| Büthe 型下界 | 740 | [10¹⁰, 10¹⁹] | 0.94√x |
| BKLNW Table 8 | 632 | [e⁴⁰, e¹⁰⁰] | 1.93378e-8·x |
| 逐类正偏差 | 548 | 31≤q≤105, x≥10¹² | x/(6720 log x) |
| 逐类负偏差 | 548 | 同上 | x/(6720 log x) |
| 小模数偏差 | 968 | 3≤q≤30, x≥10¹² | x/(6720 log x)（显式零点表） |

合计 **3436** 分（`ledgerPoints`，由 `ledger_total : ledgerPoints = 3436` 在编译期锁定）。

## 四层结构

```
第 1 层  数学    142 条声明：显式界、字符分解、修正项、九条归约路径
第 2 层  接口    DeskLedger：剩余义务 = 一个三字段结构体
第 3 层  元数据  TaskMeta + ledgerReport + 四条 rfl/decide 自校验
第 4 层  守卫    scripts/guard.py + ci/guard.yml（秒级，CI 就绪）
```

## 为什么发布

BMOR 的剩余输入是论文级形式化（显式 PNT / L 函数零点自由区），短期做不完。
本仓库把**已经做完的 2800 行**、**还差的三条可结算任务**、以及**两者之间的蕴含关系**
全部机器化，避免后来者重复前 2800 行，也让"缺什么"不再靠口头描述。

许可证：代码部分随 Lean/Mathlib 生态惯例（Apache-2.0）。