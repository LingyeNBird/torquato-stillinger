# 水平部分的新方法：x 方向 Fourier + y 方向大筛（2026-11-30）

## 1. 结论（数学上已证明，Lean 待做）

**定理（水平 L² 界）.** 设各行高度 yₙ 两两相距 ≥ δ，第 n 行是一维格 x₀ₙ + Lℤ（偏移 x₀ₙ 任意）。
令 E(x, y) = 圆盘计数 − Σₙ chordₙ / L（即减去对 x 的平均）。则对 M ≥ R：

  (1 / (2ML)) ∫_{−M}^{M} ∫_0^L E² dx dy ≤ C(δ, L) · R · (1 + R/M)。

**与层序无关**：周期、Pisot、非 Pisot，甚至随机行序都成立。
因此二维层状结构的方差 = 竖直部分 + O(R)，超均匀与否、以及速率，**完全由竖直部分决定**。
这推翻了 `WORKLOG.md` §5.1 中"对任意 ω 一般不可能证明 O(R)"的判断。

数值验证：`experiments/horizontal_large_sieve.py`，随机行序、随机偏移，水平均方 ≈ 0.24 R（R = 10…160）。

## 2. 证明

1. **x 方向 Fourier.** 一维格上区间计数误差的 Fourier 级数给出
   E(x, y) = Σ_{k≠0} e(−kx/L) · L⁻¹ · Σₙ aₙ φ_k(yₙ − y)，其中 aₙ = e(k x₀ₙ / L)，
   φ_k(t) = sin(2πk h(t)/L)/(πk)，h(t) = √(R² − t²)₊。
   对 x 用 Parseval，得到 avg_x E² = L⁻² Σ_{k≠0} |Σₙ aₙ φ_k(yₙ − y)|²。
2. **y 方向 Plancherel.** 对有限和是精确等式：
   ∫ |Σₙ aₙ φ(y − yₙ)|² dy = ∫ |φ̂(ξ)|² |S(ξ)|² dξ，其中 S(ξ) = Σₙ aₙ e(ξ yₙ)。
   这里 φ̂_k(ξ) = L⁻¹ χ̂_R(k/L, ξ) 就是圆盘的 Fourier 变换。
3. **大筛（Gallagher / Montgomery–Vaughan）.** 若 yₙ 两两相距 ≥ δ 且 |aₙ| ≤ 1，
   则对任意单位区间 J 有 ∫_J |S|² ≤ (1 + 1/δ) N。
   离散版本（环面上）可以用 Fejér 核证明：对角项给出 (H+1)N，
   非对角项 ≤ N · π²/(12 (H+1) δ′²)。
4. **圆盘衰减**（已形式化：`double_C_bound`）：|χ̂_R(K)|² ≤ (16/π²) R / |K|_∞³。
   于是 Σ_j sup_{[j, j+1]} |φ̂_k|² ≲ R / k²，再对 k ≠ 0 求和，得到 O(R)。
   N ≈ 2M/δ̄ 由 1/(2M) 归一化抵消。
5. **交叉项.** E 对 x 在一个周期上的平均恰为 0，所以 σ² = avg A² + avg E²，其中 A 是竖直部分。

**关键点**：此前只在 x 方向用 Fourier，在 y 方向做逐点分部积分，丢掉了 y 平均中的 L² 结构。
远处伙伴行的相位抵消，正是 |S(ξ)|² 在单位区间上的平均有界（大筛）这一事实。

## 3. 推论与方向

- **二维**：周期与 Thue–Morse 层序（竖直部分 O(R)）应为 class I，σ² ≍ R。
  一般 Pisot 情形 σ² = O(R) + 竖直部分。
- **三维（对齐的相同平面，如 `lam3D`）**：同样的论证，平面内用二维格 Fourier，竖直方向用大筛，
  再加三维球的变换衰减 |B̂_R(K)| ≲ R |K|⁻²，水平部分为 O(R²)，同样对任意层序成立。
  因此三维超均匀 ⇔ 竖直部分为 o(R³)，阈值 |λ₂| < λ₁^{−1/2} 的超均匀一侧也归结为竖直问题。
  竖直部分由 A₃ = R(D₂(R) + D₂(−R)) − ∫D₂ 控制；对 TM、周期层序，D₂ 有界。
- 三维球变换衰减需要旋转不变性：沿 K 方向切片得 ∫ π(R² − s²) e(|K|s) ds，
  分部积分两次即可，Mathlib 有线性等距保测度。

## 4. 形式化计划

1. `Kendall/LargeSieve.lean`：离散大筛（Fejér 核）。
2. 推广 Kendall：晶体的"去 x 平均"计数，Parseval 只保留 n₀ ≠ 0 的系数；
   |c_n|² = (T₁T₂)⁻² IC(ξ)² |Σ_b e(n·b/T)|²，按 n₁ 分块后用大筛。
3. 把任意 ω 的 Σ7 层状结构在窗口内周期化（高度 P ≥ 2M + 2R），作为晶体处理；
   再接到现有的"竖直 + 水平"分解上，替换 `Horizontal.lean` 中的 8000 R^{3/2}。

## 5. 进展（2026-11-30）

- ✅ `Kendall/LargeSieve.lean`：`large_sieve`，有序、间距 ≥ δ、跨度 ≤ P/2 的序列，
  Σ_{t≤Q} |S(j₀ + t)|² ≤ 8N(Q + 1 + P/δ)（Fejér 平方，Σ 1/k² ≤ 2）。
- ✅ `Kendall/HorizLS.lean`：`horiz_crystal`，对任意行偏移，去 x 平均后的晶体计数满足
  ∫∫ fH² ≤ (T₁T₂)⁻²·(16/π²)ρ·8N(⌈T₂⌉ + 1 + T₂/δ)·c⁻³·Σ′‖v‖⁻³。
  证明链：环面 Parseval → 系数 |c_n|² = (IC/T₁T₂)² |S(n₁)|²，其中 n₀ = 0 一列精确为零
  （Fubini）→ n₁ 方向按长度 ⌈T₂⌉ + 1 分块 → 每块用大筛 → 块权 m_j⁻³ ≤ c⁻³‖(n₀, j)‖⁻³。

## 6. 三维超均匀一侧：路线

三维对齐平面模型 lam3D（平面 = 周期 Σ7，高度 Y_n 任意分离）：

- **水平**：平面晶体 Fourier（k ∈ 对偶格，k ≠ 0）+ 竖直方向大筛，需要
  |B̂_R(K)| ≲ R/|K|² + 1/|K|³。按坐标切片只能得到 R^{3/2}|K|^{-3/2}，平方求和是 R³ log R，差一个对数，
  **必须用旋转不变性**：B̂_R(K) = ∫_{−R}^{R} π(R² − s²) cos(2π|K|s) ds
  = 4π(sin aR − aR cos aR)/a³（a = 2π|K|）。
  Lean：EuclideanSpace ℝ (Fin 3) 上 `LinearIsometryEquiv.measurePreserving`，
  再用 `reflection_sub` 把 K 映到 |K|e₃。
- **竖直**：G(t) = π(R² − t²)₊，分部积分两次后精确等于 2R(D₂(y+R) + D₂(y−R)) − 2∫D₂。
  TM：D₂ 有界，A₃ = O(R)；Fibonacci：D₂ = O(log)。因此 σ² = O(R²)（TM），即超均匀。
- 计划：A. 三维球 Fourier 界；B. 三维晶体（平面基 × 高度）的环面 Parseval 加大筛；
  C. TM 堆叠的 D₂ 有界；D. 接到 `boxVar3`。

### 6.1 进展与实现路线（2026-11-30）

- ✅ A. `Kendall/Ball3.lean`：`ball3_ft_bound`，|∫_{|v|≤R} cos(2πK·v)| ≤ R/(π|K|²) + 1/(2π²|K|³)
  （在 WithLp 2 (ℝ × WithLp 2 (ℝ×ℝ)) 中用 Householder 反射把 K 转到 e₁，再 Fubini，
  截面面积用 `InnerProductSpace.volume_closedBall_of_dim_even`）。
- B 的实现不重建三维 Parseval，而是复用二维链：
  - B1：固定 y，E(y, ·) = Σᵢ (cKc_{ρᵢ} − mean)，二维 Parseval，
    系数 = A⁻¹ S_b(k) Σᵢ IC(ρᵢ(y), k)；
  - B2：∫_y Σ′_k = Σ′_k ∫_y（`integral_tsum_of_summable_integral_norm`）；
  - B3：y 方向周期化，一维 Parseval（取 x 方向为常数，套用 `parseval_gen`），
    系数 ĝ(j/P) S_h(j)，其中 ĝ(ξ) = ∫ cos(2πξt) IC(√(R² − t²), k) dt = ball3F(R, ξ, k)；
    再用大筛分块、`ball3_ft_bound`，以及 ℤ³ 上的 `ZLattice.summable_norm_rpow`。

### 6.2 进展（2026-11-30，续）

- ✅ B 完成：`Kendall/Horiz3.lean` 中 `horiz3_torus`。平面 = 任一平面晶体，堆叠在任意分离的高度
  （周期化，周期 P）；环面上的平面内误差满足
  ∫₀¹∫∫ Fsum² ≤ 2(|bs|/A)² · P⁻² · 8N(⌈P⌉ + 1 + P/δ) · Cw3 · Σ_{v∈ℤ³} ‖v‖⁻⁴ = O(R²)，与层序无关。
  组件：`coef_Fsum_le`（B1）、`ball3F_slice`、`Phi_coef`、`Phi_sq_bound`（B3）、
  `summable_Z3`（ZLattice）、`mk3_ge`，以及 `integral_tsum_of_summable_integral_norm` 交换求和与积分。

### 6.3 TM 竖直部分：证明思路（待形式化）

记 G(t) = (R² − t²)₊，Q 为它在窗口内的二次延拓，mⱼ(w) 为平面位置的 j 阶矩减去密度项
（与 Laminate3D 的 momP 相同）。对 TM（σ(a) = ab，σ(b) = ba，λ = ℓ_a + ℓ_b）：
- 对任意词 w′，m₀(σ(w′)) = 0，m₁(σ(w′)) = κ·L（κ = m₁(σx)/λ 与 x 无关），
  m₂(σ(w′)) = κL² + Σ_x r(x) = κL² + O(n)。
- TM（以及它的反转）的任意因子都是 u·σ(w′)·v，|u|, |v| ≤ 1，因此 m₀ = O(1)，m₁ − κL = O(1)，
  m₂ − κL² = O(L)。
- 窗口内部用二次展开：Q(s)m₀ + Q′(s)m₁ + (Q″/2)m₂ = κ(Q(e) − Q(s)) + O(R)；s、e 靠近窗口边缘，
  那里 Q = O(R)；边界上的两块 tile 贡献 O(R)。因此 A₃ = O(R)，σ²_vert = O(R²)。
- 与水平部分 O(R²) 合起来：**三维 TM 层状结构超均匀**（σ² = O(R²) = o(R³)）。

### 6.4 完成（2026-11-30）：三维 TM 层状结构超均匀

`Laminate3DTM/`（命名空间 `TM3`）：
- `VerticalTM.lean`：
  - `lattice_G`（中点法则）：|Σ_k G(kλ + c) − 4R³/(3λ)| ≤ 9Rλ；
  - `Y_even`：TM 配对给出 Y(2k) = kλ；
  - `antisym_sum`：TM 符号逐对相消；
  - `vert_TM`：|Σ G(Yₙ − y) − 8R³/(3λ)| ≤ 18Rλ + 10R|d| + |d|λ。
- `Model.lean`：沿用 Laminate3D/Model，平面高度换成 `blockBaseY omegaTM`。
- `Bridge.lean`：
  - H1（方框 → 周期胞）；
  - H2（与环面 Fsum 只差有限个 x₁，零测集）；
  - H3（高度积分）。
- `Main.lean`：`boxVar3_TM_le`：σ² ≤ C_tot R²；`lam3D_TM_hyperuniform`。

### 6.5 通用判据（2026-11-30）

`Laminate3DGen/`（命名空间 `Gen3`）中，结构 `Stack` 描述任意层序（间距在 1 与 G 之间）。
- `boxVar3_le`：σ² ≤ 2V² + Ch·R²，V 是竖直部分 |κ₂ Svert − μ| 的一致上界。
- `isHyperuniform3_of_vertical`：竖直部分为 o(R^{3/2}) ⇒ 超均匀。
- `lam3D_TM_hyperuniform'`：TM 作为特例重新导出。
因此对齐平面的三维层状结构，超均匀性完全归结为一维的竖直问题。

### 6.6 二阶差异判据与 Fibonacci（2026-11-30）

- `vert_gen`：若 Yₙ = α·n + eₙ，|eₙ − ē| ≤ E，且窗口和 ≤ A(1 + log(ℓ+1))，则竖直部分为
  |Σ G(Yₙ − y) − 4R³/(3α)| ≤ Vbd = O(R log R)。
  证明：与格点 α·n + ē 比较（`lattice_G`）；内部点集是整数区间，用 Abel 求和配合窗口和；
  边界项用 Lipschitz 界和计数控制。
- `fib3D_hyperuniform`：取 Y = blockBaseY omegaF。两字母的块高可写成 h(x) = α + β·ψ_F(x)，
  所以 Y = α·n + β·S_F(n)，再用已有的 `SF_bounded` 和 `SF_window_log`。
- 由此，阈值 |λ₂| < λ₁^{-1/2} 的超均匀一侧已有 TM（λ₂ = 0）和 Fibonacci（λ₂ = −0.618）两例；
  非超均匀一侧有 a⁵b/ab 和 aaab/ab 两例。
