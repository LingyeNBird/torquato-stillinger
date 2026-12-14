# 工作记录

> 注：本文件为截至 2026-11-30 的历史阶段工作记录（当时 `Audit.lean` 共 91 条声明）。后续新增的 `StrongJamming`、完整三维 `Laminate3D*`/`Kendall` 模块与 Palomar `Challenge`/`Solution` 提交结构（当前共 93 个库模块、130 条审计声明）请以仓库根目录的 `README.md` 与 `proof.md` 为准。

最后更新：2026-11-30。全部结果都已在 Lean 中证明。`bash scripts/verify.sh` 通过，
`Audit.lean` 共 91 条声明，只用标准公理（propext, Classical.choice, Quot.sound）。
编译内存上限为 `-M 7168`。

论文暂不写；本文件记录已完成的结果、证明要点、数值证据和未解决的问题。

---

## 1. 结果总表

### 1.1 原始猜想的证伪（`TorquatoStillinger/*.lean`）

Σ7 孪晶层状堆积：非重叠、一致饱和、严格阻塞（局部/集体/全局），但不超均匀；
确定性 Ω(R⁴)，Bernoulli 随机版 Ω(R³)。

### 1.2 替换层序的超均匀判据（两字母替换，λ₁ > 1 为 PF 特征值，λ₂ 为第二特征值）

| \|λ₂\| | 例子 | 结论 | 方差阶 | Lean |
|---|---|---|---|---|
| > 1 | abbbb/a | 不超均匀 | σ²(R_j) ≍ (λ₁^j \|λ₂\|^j)² = R^{2+2β}，β = ln\|λ₂\|/ln λ₁ | `disproof_nonPisot_substitution`, `nonPisot_variance_order` |
| = 1 | 倍周期 a→ab, b→aa | 不超均匀 | σ² ≍ R²（无对数） | `periodDoubling_not_hyperuniform`, `periodDoubling_variance_order` |
| < 1 | 周期 ABAB、Thue–Morse | 超均匀 | σ² = O(R^{3/2}) | `periodic_variance_rate`, `thueMorse_variance_rate` |
| < 1 | Fibonacci | 超均匀 | σ² = O(R^{3/2} log² R) | `fibonacci_variance_rate` |
| < 1 | 任意周期层序 | 超均匀 | o(R²) | `periodic_laminate_hyperuniform` |

数值上，三个超均匀例子都满足 σ² ≈ R（class I），见 §4。

### 1.3 三维（`TorquatoStillinger/Laminate3D/`）

**`lam3D_not_hyperuniform`**：平面为二维周期 Σ7 层状堆积，按 Pisot 替换 a ↦ aaaaab, b ↦ ab
（λ₂ = 3 − √5，纯点谱）的不动点高度堆叠，得到的三维点集不超均匀。沿 R = λ₁^K R₀，
σ² ≳ λ₁^{4K}λ₂^{2K} = R^{4+2β}（4 + 2β ≈ 3.67 > 3）。二维中 Pisot 层状堆积都超均匀，因此阈值依赖维数，
猜想为 |λ₂| < λ₁^{1−d/2}。详见 `notes/laminate3d.md`。

### 1.4 其他结构性结果

- **重复性反例**：非 Pisot 层序线性重复（常数 6250），点集为重复 Delone 集
  （`disproof_nonPisot_repetitive`）。
- **超均匀性不是局部性质**：对任意半径 ρ，存在周期层序 ω₁，使其堆积与非 Pisot 堆积的
  ρ-patch 完全相同，但前者超均匀、后者不超均匀（`local_indistinguishability`）。
  因此任何只依赖有界半径局部构型的"无缺陷"定义都救不了 2021 年的修正猜想。
- **维数阈值**：一维点集的阈值是 |λ₂| < √λ₁，二维层状堆积的阈值是 |λ₂| < 1。
  倍周期在一维超均匀，在二维层状中不超均匀。

---

## 2. 方差分解与通用工具

N − μ = A(x₂) + E(x)：

- 竖直部分 A：弦长求和；
- 水平部分 E：行内锯齿误差，对任意 ω，box 平均 E² ≤ 8000 R^{3/2}
  （`horizontal_bound`、`horizontal_bound_general`）。

通用上界接口（`VarUpper.lean`）：

- `var_upper_eps`：若每个覆盖窗口上 |Σ epsBlk| ≤ V，则 σ² ≤ 2V² + 64000 R^{3/2}；
- `var_upper_main`：同上，但假设的是主项 |Σ ψ·G| ≤ T；
- `var_upper`：主项由 ψ 窗口差异 + Abel 求和控制；
- `main_abel`、`vert_upper_main`、`vert_upper`。

---

## 3. 本轮新增结果的证明要点

### 3.1 非 Pisot 的精确阶（`NonPisotOrder.lean`）

- 上界：ψ 窗口和 ≤ 2(−λ₂)^{J+2} Q₀（`omegaSub_window_bound`），代入 `var_upper`；
- 下界：沿 R_j = 60λ₁^j 取已有的证书下界。

### 3.2 倍周期 σ² ≍ R²（`BVRiemann.lean`、`PDSharp.lean`、`PDSharpMain.lean`）

直接用 Abel 求和只得到 O(R² log² R)（`PDOrder.lean`），去掉对数的步骤如下。

1. **超块递推（精确恒等式）**：k 级超块 [2^k m, 2^k(m+1))，Ψ_k(m) 为其 ψ 和，
   P_k(m) = Y(2^k m)。偶数号超块全等，故 P_k(2m+1) = P_k(2m) + H_k，并且
   J_k = J_{k+1} − E_k，E_k = Σ_m Ψ_k(2m+1)·Hsh_{H_k}(P_{k+1}(m) − y)（`JJ_step`）。
2. **一致有界**：[1, 2^k] 中 b 的个数为 (2^k − (−1)^k)/3，所以 |Ψ_k| ≤ (4/3)dψ。
3. **仿射分解**：Ψ_k(2m+1) 与 k+1 级步长都是同一个末字母 β_m 的仿射函数。
   把系数写成 A·步长 + B·(β − β̄)，其中 |A| = O(2^{−k})：A 部分是 Riemann 和
   （∫Hsh = 0），B 部分用 Abel 求和（差异为 O(K − k)）。
4. **单调分解**：Hsh = hU − hV，两者都是 ℝ 上单调、取值在 [0, V] 的函数，V ≲ √(RΔ)。
5. **几何求和**：|E_k| ≲ (71 + 11(K − k))·√(R 2^k)，对 k 求和为 O(R)。
   下界 `pd_variance_lower_seq` 从原来的反证证明中抽出。

### 3.3 Pisot 一侧的速率（`PisotRate.lean`、`FibRate.lean`、`PisotRateLog.lean`）

- `VertHypQ`：在 `VertHyp` 基础上要求 W 窗口和一致有界。
  在 `vertical_packing` 中取 τ = 1/(2R^{1/4})、ℓ₀ = ⌈√R⌉，得 |A| ≤ C R^{3/4}（`vertical_rate`）。
  配对构造 `vertHyp_of_pairs` 现在直接给出 `VertHypQ`，覆盖 ABAB 与 Thue–Morse。
- **Fibonacci**：二阶窗口和是 log 增长，不是有界。
  - 多层前缀界 `pre_bound`：k 级超块起点处 |S| ≤ C₁ r^k，超块长度 ≤ φ^{k+1}，
    r φ = 1，所以每层只贡献常数，前缀和 ≤ B(k+1)；
  - 长度不超过一个最小超块的窗口至多跨两个超块（`window_tiles`）；
  - 层数 J + 1 ≤ 3 + 3 log ℓ（`level_of_length`），得 `SF_window_log`；
  - 定量 Reduction（`W_window_of_S`）：W 窗口 ≤ |h₀|·(S 窗口) + 常数；
  - `vertical_rate_log`：竖直部分 O(R^{3/4} log R)，`var_rate_log`：σ² = O(R^{3/2} log² R)。

---

## 4. 数值证据（`experiments/`）

| 脚本 | 结论 |
|---|---|
| `split_variance.py` | 所有序列 mean(E²) ≈ R¹；Pisot rms(A) ≈ R^{0.5}；临界 A ≈ R；非 Pisot A ≈ R^{1+β} |
| `pd_order_scan.py` | 倍周期 rms(A)/R ∈ [0.21, 0.23]，sup\|A\|/R 有界，R = 50 … 6400（log R 周期振荡） |
| `second_order_windows.py` | Σ(S − S̄) 的窗口和：TM、周期有界；Fibonacci 等 det = ±1 的情形约 log ℓ；aaab/ab（det = 2）约 ℓ^{0.5}，与理论 α = 1 + ln\|λ₂\|/ln λ₁ ≈ 0.56 一致 |
| `horizontal_pair_cancel.py` | 水平部分各对贡献的绝对值之和 ≈ R^{3/2}，但对伙伴行求和后只有 ≈ R |

---

## 5. 未解决的问题与已知障碍

### 5.1 水平部分 O(R^{3/2}) → O(R)（已尝试，暂时放弃）

- 单对 (r, r′) 的"和型"项 κ(Σw ± Δα) 在中点有驻相点，贡献精确为 √R 量级。
  现有证明对 r′ 取绝对值求和，得 R · √R = R^{3/2}。
- 数值表明不同 r′ 的驻相相位相互抵消，总和只有 R（`horizontal_pair_cancel.py`）。
- 要证明这种抵消，需要控制行位置集合在 O(1) 频率上的指数和，本质上是层序的衍射结构。
  用一阶、二阶离散差异做分部积分都会退回 R^{3/2}，因为远处伙伴行的相位以单位频率振荡。
  对任意 ω 一般不可能证明 O(R)。**（已推翻，2026-11-30：x 方向 Fourier + y 方向大筛对任意分离行序给出 O(R)，见 `notes/large_sieve.md`。）**
- 可行但代价高的子情形：周期层状堆积在两个方向都是周期的，可以用二维环面 Parseval
  加上 |χ̂_R(k)|² ≲ R/|k|³（√ 边缘的分部积分）证明 σ² ≍ R。Mathlib 缺少二维环面傅里叶
  工具，预计数千行，而且只覆盖周期情形。

因此超均匀一侧的指数 3/2 是方法造成的，不是堆积本身的性质。

### 5.2 其他候选方向

- **任意两字母本原替换的一般定理**（替代现有的逐例证明）：
  - |λ₂| < 1 一侧需要 Gottschalk–Hedlund 型论证与唯一遍历性；
  - |λ₂| > 1 一侧需要不依赖数值证书的通用下界；
  - 工作量大。
- **|det| > 1 的 Pisot 替换**（例如 aaab/ab）：二阶窗口和按 ℓ^α 增长，
  预测竖直部分方差 ≈ R^{2α}，即使水平部分做到 R，也可能不是 class I。
  这是一个有趣的数值/理论问题。
- **Kendall 晶体界（已形式化，`TorquatoStillinger/Kendall/`）**：矩形晶体（基点集 `bs`，周期 T₁,T₂）
  的圆盘计数在一个周期胞上的均方偏差满足
  `∫₀¹∫₀¹ (cK − |bs|πρ²/(T₁T₂))² ≤ kendallC·ρ`（`kendall_crystal`，仅标准公理）。
  路线：二阶 van der Corput（`VdCGen`）→ 圆盘傅里叶变换 |χ̂(ξ)| ≤ (4/π)√(ρ/|ξ|)/|ξ|（`DiskFT`、`Slices`）
  → 周期展开（`Unfold`、`Crystal`）→ 系数公式（`Coeff`）→ Mathlib 环面 Parseval（`Parseval`）。
  Σ7 周期平面识别为 30 点晶体（`sigma7_eq_lattice`），得到 `plane_kendall`：σ²(ρ) ≤ Cρ（二维周期层状
  结构的线性方差上界，改进了此前的 ρ^{3/2}），以及对所有 ρ ≥ 0 的 `plane_bound_lin`。
- **大筛方法（2026-11-30）**：x 方向 Fourier + y 方向大筛，水平部分对任意分离层序都是 O(R)（二维）
  和 O(R²)（三维对齐平面）。见 `notes/large_sieve.md`。
  - **三维 TM 层状结构超均匀（已形式化，`Laminate3DTM/`）**：σ² = O(R²)。
    这是三维阈值超均匀一侧的形式化例子。
- **三维 aaab/ab 不超均匀（已形式化，`Laminate3DQ2/`）**：λ₂ = 2 − √2 ≈ 0.586，接近阈值 0.541；
  竖直方差约 R^{3.13}，必须用 Kendall 界把水平部分压到 R³。见 `notes/laminate3d.md` §7。
- **三维层状结构**：不超均匀一侧已对 a⁵b/ab 与 aaab/ab 形式化；超均匀一侧需层间抵消；三维阻塞构造未做。见 `notes/laminate3d.md`。

---

## 6. 复现

```bash
bash scripts/verify.sh   # 逐模块构建（-M 7168）、卫生检查（无 sorry/axiom）、公理审计
```

单个模块：`lake --old env lean -M 7168 TorquatoStillinger/Pisot/<File>.lean`。
