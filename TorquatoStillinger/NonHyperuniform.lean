module

public import TorquatoStillinger.Stress
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section


/-!
# Non-Hyperuniformity Counterexamples in the `Sigma7Packing` Family

This module proves that the `Sigma7Packing ω` family violates hyperuniformity in **two**
independent, maximally strong ways (both deterministic and random-ensemble):

1. **Deterministic counterexample (`ω_run`)**:
   An explicit infinite binary sequence `ω_run : ℤ → Bool` of alternating growing runs of
   Block A (`H = 6`, density `ρ_A ≈ 1.0146`) and Block B (`H = 9`, density `ρ_B ≈ 1.0574`),
   which:
   * has a well-defined centered-box number density `ρ̄ = 30 / (L (h_A + h_B)) ≈ 1.0398`,
   * yet for **every** large radius `R ≥ 4000` and **every** candidate mean `μ : ℝ`,
     its spatial number variance over `[-M, M]²` satisfies
     `(1 / (2 M)²) ∫_{[-M, M]²} (N(x, R) - μ)² dx ≥ c · R⁴` for all sufficiently large `M`!
     Hence `σ_N²(R) / R² → +∞` (giant `Ω(R⁴)` number fluctuations — maximally non-hyperuniform).

2. **i.i.d. Bernoulli random slab ensemble (`bernoulliEnsembleVar`)**:
   Sampling each block type `ω n ∈ {false, true}` independently and uniformly at random
   together with a uniform horizontal phase `x₀ ∈ [0, L)`, **every** realization is a valid,
   uniformly saturated, strictly jammed infinite sphere packing, while the ensemble variance
   of the number of sphere centers in `B(0, R)` satisfies
   `Var(N(B_R)) ≥ c' · R³` for all sufficiently large `R` (so `Var(N(B_R)) / R² → +∞`).
-/

namespace TorquatoStillinger

open MeasureTheory Set Filter
open scoped ENNReal Topology

private lemma list_sum_le_const_mul_length {α : Type*} (l : List α) (f : α → ℝ) (C : ℝ)
    (h : ∀ x ∈ l, f x ≤ C) :
    (l.map f).sum ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

private lemma hA_gt_four : 4 < hA := by
  rw [hA_eq, lt_div_iff₀ s7_pos]
  nlinarith only [s2_bounds.1, s3_bounds.1, s7_bounds.2]

private lemma hA_lt_46 : hA < 46 / 10 := by
  rw [hA_eq, div_lt_iff₀ s7_pos]
  nlinarith only [s2_bounds.2, s3_bounds.1, s3_bounds.2, s7_bounds.1]

private lemma hA_lt_five : hA < 5 := by linarith only [hA_lt_46]

private lemma hB_gt_six : 6 < hB := by
  rw [hB_eq, lt_div_iff₀ s7_pos]
  nlinarith only [s2_bounds.1, s3_bounds.1, s7_bounds.2]

private lemma hB_lt_65 : hB < 65 / 10 := by
  rw [hB_eq, div_lt_iff₀ s7_pos]
  nlinarith only [s2_bounds.2, s3_bounds.1, s3_bounds.2, s7_bounds.1]

private lemma hB_lt_seven : hB < 7 := by linarith only [hB_lt_65]

private lemma blockHeight_le_seven (b : Bool) : blockHeight b ≤ 7 :=
  le_trans (blockHeight_le_hB b) (le_of_lt hB_lt_seven)

private lemma L_gt_two : 2 < L := by unfold L; linarith only [s7_bounds.1]

private lemma L_lt_three : L < 3 := by unfold L; linarith only [s7_bounds.2]

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma two_dvd_mul_pred (n : ℕ) : 2 ∣ n * (n - 1) := by
  cases n with
  | zero => exact ⟨0, rfl⟩
  | succ m =>
    simp only [Nat.add_sub_cancel]
    simpa [Nat.mul_comm] using two_dvd_mul_succ m

/-! ### Section 1: Ball Point-Counting, Disk Volume, and Cell-Partition Bounds -/

/-- Closed Euclidean disk of radius `R` centered at `x` in `Vec2 = ℝ × ℝ`. -/
def closedDisk (x : Vec2) (R : ℝ) : Set Vec2 :=
  {p : Vec2 | distSq p x ≤ R ^ 2}

/-- Points of `X` falling inside the closed disk of radius `R` centered at `x`. -/
def ballSet (X : Set Vec2) (x : Vec2) (R : ℝ) : Set Vec2 :=
  X ∩ closedDisk x R

/-- Exact number of points of `X` inside the closed disk `B(x, R)`. -/
noncomputable def ballCount (X : Set Vec2) (x : Vec2) (R : ℝ) : ℕ :=
  (ballSet X x R).ncard

lemma measurableSet_closedDisk (x : Vec2) (R : ℝ) : MeasurableSet (closedDisk x R) := by
  have hcont : Continuous (fun p : Vec2 => distSq p x) := by
    unfold distSq normSq dot vsub
    fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

/-- Exact 2D Lebesgue area of `closedDisk x R` is `π R²` (for `R ≥ 0`). -/
lemma volume_closedDisk (x : Vec2) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedDisk x R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  let z0 : ℂ := ⟨x.1, x.2⟩
  have hpre : Complex.measurableEquivRealProd ⁻¹' closedDisk x R = Metric.closedBall z0 R := by
    ext z
    simp only [Set.mem_preimage, closedDisk, Set.mem_setOf_eq, Metric.mem_closedBall,
      Complex.measurableEquivRealProd_apply, Complex.dist_eq, Complex.norm_def,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im, z0]
    unfold distSq normSq dot vsub
    dsimp only
    constructor
    · intro h
      have hnonneg : 0 ≤ (z.re - x.1) * (z.re - x.1) + (z.im - x.2) * (z.im - x.2) := by
        nlinarith [sq_nonneg (z.re - x.1), sq_nonneg (z.im - x.2)]
      calc Real.sqrt ((z.re - x.1) * (z.re - x.1) + (z.im - x.2) * (z.im - x.2))
          ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt h
        _ = R := Real.sqrt_sq hR
    · intro h
      have hsq : Real.sqrt ((z.re - x.1) * (z.re - x.1) + (z.im - x.2) * (z.im - x.2)) ^ 2 ≤ R ^ 2 := by
        nlinarith [Real.sqrt_nonneg ((z.re - x.1) * (z.re - x.1) + (z.im - x.2) * (z.im - x.2))]
      rwa [Real.sq_sqrt (by nlinarith [sq_nonneg (z.re - x.1), sq_nonneg (z.im - x.2)])] at hsq
  have hmp := Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_closedDisk x R).nullMeasurableSet
  rw [← hmp, hpre, Complex.volume_closedBall]
  rw [← ENNReal.ofReal_pow hR, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

/-- Triangle inequality for `distSq` on `Vec2`, transported from `EuclideanSpace ℝ (Fin 2)`. -/
lemma distSq_triangle_le {a b c : Vec2} {r1 r2 : ℝ} (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (h1 : distSq a b ≤ r1 ^ 2) (h2 : distSq b c ≤ r2 ^ 2) :
    distSq a c ≤ (r1 + r2) ^ 2 := by
  have hd1 : dist (vec2ToEuc a) (vec2ToEuc b) ≤ r1 := by
    rw [dist_vec2ToEuc]
    calc Real.sqrt (distSq a b) ≤ Real.sqrt (r1 ^ 2) := Real.sqrt_le_sqrt h1
      _ = r1 := Real.sqrt_sq hr1
  have hd2 : dist (vec2ToEuc b) (vec2ToEuc c) ≤ r2 := by
    rw [dist_vec2ToEuc]
    calc Real.sqrt (distSq b c) ≤ Real.sqrt (r2 ^ 2) := Real.sqrt_le_sqrt h2
      _ = r2 := Real.sqrt_sq hr2
  have hd3 : dist (vec2ToEuc a) (vec2ToEuc c) ≤ r1 + r2 :=
    le_trans (dist_triangle _ _ _) (add_le_add hd1 hd2)
  rw [dist_vec2ToEuc] at hd3
  have hsq : (Real.sqrt (distSq a c)) ^ 2 ≤ (r1 + r2) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (distSq a c)]
  rwa [Real.sq_sqrt (distSq_nonneg a c)] at hsq

/-- Rectangular fundamental cell `[m L, (m+1) L) × [Y_n, Y_{n+1})` for block cell `(n, m)`. -/
noncomputable def cellRect (ω : ℤ → Bool) (n m : ℤ) : Set Vec2 :=
  Set.Ico ((m : ℝ) * L) (((m : ℝ) + 1) * L) ×ˢ Set.Ico (blockBaseY ω n) (blockBaseY ω (n + 1))

lemma measurableSet_cellRect (ω : ℤ → Bool) (n m : ℤ) : MeasurableSet (cellRect ω n m) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma volume_cellRect (ω : ℤ → Bool) (n m : ℤ) :
    volume (cellRect ω n m) = ENNReal.ofReal (L * blockHeight (ω n)) := by
  unfold cellRect
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      blockBaseY_succ]
  have h1 : ((m : ℝ) + 1) * L - (m : ℝ) * L = L := by ring
  have h2 : blockBaseY ω n + blockHeight (ω n) - blockBaseY ω n = blockHeight (ω n) := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (le_of_lt L_pos)]

lemma cellRect_disjoint (ω : ℤ → Bool) {p q : ℤ × ℤ} (hpq : p ≠ q) :
    Disjoint (cellRect ω p.1 p.2) (cellRect ω q.1 q.2) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ hp hq
  unfold cellRect at hp hq
  simp only [Set.mem_prod, Set.mem_Ico] at hp hq
  have hm : p.2 = q.2 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (p.2 : ℝ) + 1 ≤ (q.2 : ℝ) := by exact_mod_cast (by omega : p.2 + 1 ≤ q.2)
      have : ((p.2 : ℝ) + 1) * L ≤ (q.2 : ℝ) * L := mul_le_mul_of_nonneg_right hle (le_of_lt L_pos)
      linarith
    · have hle : (q.2 : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast (by omega : q.2 + 1 ≤ p.2)
      have : ((q.2 : ℝ) + 1) * L ≤ (p.2 : ℝ) * L := mul_le_mul_of_nonneg_right hle (le_of_lt L_pos)
      linarith
  have hn : p.1 = q.1 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : blockBaseY ω (p.1 + 1) ≤ blockBaseY ω q.1 :=
        blockBaseY_mono ω (by omega : p.1 + 1 ≤ q.1)
      linarith
    · have hle : blockBaseY ω (q.1 + 1) ≤ blockBaseY ω p.1 :=
        blockBaseY_mono ω (by omega : q.1 + 1 ≤ p.1)
      linarith
  exact hpq (Prod.ext hn hm)

lemma exists_cellRect (ω : ℤ → Bool) (z : Vec2) : ∃ n m : ℤ, z ∈ cellRect ω n m := by
  obtain ⟨n, hn1, hn2⟩ := exists_block_of_y ω z.2
  refine ⟨n, ⌊z.1 / L⌋, ?_, ⟨hn1, hn2⟩⟩
  have h1 : (⌊z.1 / L⌋ : ℝ) ≤ z.1 / L := Int.floor_le (z.1 / L)
  have h2 : z.1 / L < (⌊z.1 / L⌋ : ℝ) + 1 := Int.lt_floor_add_one (z.1 / L)
  constructor
  · exact (le_div_iff₀ L_pos).mp h1
  · exact (div_lt_iff₀ L_pos).mp h2

/-- Every site in `blockCellSites ω n m` lies within vertical interval `[Y_n, Y_{n+1})` and
within Euclidean distance `14` of every point in `cellRect ω n m`. -/
lemma sitePos_y_in_block (ω : ℤ → Bool) (i : Site ω) :
    blockBaseY ω i.blk ≤ (sitePos ω i).2 ∧ (sitePos ω i).2 < blockBaseY ω (i.blk + 1) := by
  rcases i with ⟨n, isD, k, hk, m⟩
  unfold sitePos
  rw [blockBaseY_succ]
  unfold blockHeight slabSpan
  have hk_le : (k : ℝ) ≤ ((blockH (ω n) - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ blockH (ω n) - 1)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdy := dy1_pos
  have hsy := sy_pos
  cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · constructor <;> nlinarith
  · constructor <;> nlinarith

lemma sitePos_cellRect_distSq_le (ω : ℤ → Bool) (n m : ℤ) (i : Site ω)
    (hi : i.blk = n ∧ i.horz = m) {z : Vec2} (hz : z ∈ cellRect ω n m) :
    distSq (sitePos ω i) z ≤ 14 ^ 2 := by
  have hyi := sitePos_y_in_block ω i
  rw [hi.1] at hyi
  unfold cellRect at hz
  simp only [Set.mem_prod, Set.mem_Ico] at hz
  have hhB7 : blockHeight (ω n) ≤ 7 := blockHeight_le_seven (ω n)
  have hy_diff : |(sitePos ω i).2 - z.2| ≤ 7 := by
    rw [blockBaseY_succ] at hyi hz
    rw [abs_le]; constructor <;> linarith
  have hdx1_bounds : -1 < dx1 ∧ dx1 < 0 := by
    unfold dx1
    have hs7 := s7_bounds.1
    constructor
    · rw [lt_div_iff₀ (by linarith [s7_pos])]; linarith
    · exact div_neg_of_neg_of_pos (by norm_num) (by linarith [s7_pos])
  have hL3 : L < 3 := L_lt_three
  have hx_diff : |(sitePos ω i).1 - z.1| ≤ 12 := by
    rcases i with ⟨ni, isD, k, hk, mi⟩
    dsimp only at hi
    rcases hi with ⟨rfl, rfl⟩
    have hH9 : blockH (ω ni) ≤ 9 := blockH_le_nine (ω ni)
    have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    unfold sitePos
    cases isD <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [abs_le]; constructor <;> nlinarith [L_pos]
    · have hH1_8 : ((blockH (ω ni) - 1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : blockH (ω ni) - 1 ≤ 8)
      have hH1_k : (k : ℝ) ≤ ((blockH (ω ni) - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ blockH (ω ni) - 1)
      rw [abs_le]; constructor <;> nlinarith [L_pos]
  unfold distSq normSq dot vsub
  have hx2 : ((sitePos ω i).1 - z.1) ^ 2 ≤ 12 ^ 2 := by
    have := abs_le.mp hx_diff; nlinarith
  have hy2 : ((sitePos ω i).2 - z.2) ^ 2 ≤ 7 ^ 2 := by
    have := abs_le.mp hy_diff; nlinarith
  nlinarith

lemma sitePos_x_sub_horz_L_le (ω : ℤ → Bool) (i : Site ω) :
    |(sitePos ω i).1 - (i.horz : ℝ) * L| ≤ 14 := by
  have hmem : ((i.horz : ℝ) * L, blockBaseY ω i.blk) ∈ cellRect ω i.blk i.horz := by
    unfold cellRect; simp only [Set.mem_prod, Set.mem_Ico]
    exact ⟨⟨le_rfl, by nlinarith [L_pos]⟩,
           ⟨le_rfl, by rw [blockBaseY_succ]; linarith [blockHeight_pos (ω i.blk)]⟩⟩
  have h14 := sitePos_cellRect_distSq_le ω i.blk i.horz i ⟨rfl, rfl⟩ hmem
  unfold distSq normSq dot vsub at h14; dsimp only at h14
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((sitePos ω i).2 - blockBaseY ω i.blk)]

/-- Block number density `ρ_b = 2 H_b / (L * h_b)`: exact number of sphere centers per unit area
in a pure block of type `b` (`false` = Block A, `true` = Block B). -/
noncomputable def blockDensity (b : Bool) : ℝ :=
  ((2 * blockH b : ℕ) : ℝ) / (L * blockHeight b)

lemma blockDensity_false_lt : blockDensity false < 102 / 100 := by
  unfold blockDensity blockH
  simp only [Bool.false_eq_true, ↓reduceIte]
  change (12 : ℝ) / (L * hA) < 102 / 100
  have harea : L * hA = s3 * (4 + 2 * s2) := by
    rw [hA_eq]; unfold L; field_simp [s7_ne_zero]
  have hpos : 0 < s3 * (4 + 2 * s2) := mul_pos s3_pos (by linarith [s2_pos])
  rw [harea, div_lt_div_iff₀ hpos (by norm_num)]
  nlinarith only [s2_bounds.1, s3_bounds.1]

lemma blockDensity_true_gt : (105 : ℝ) / 100 < blockDensity true := by
  unfold blockDensity blockH
  simp only [↓reduceIte]
  change (105 : ℝ) / 100 < (18 : ℝ) / (L * hB)
  have harea : L * hB = s3 * (7 + 2 * s2) := by
    rw [hB_eq]; unfold L; field_simp [s7_ne_zero]
  have hpos : 0 < s3 * (7 + 2 * s2) := mul_pos s3_pos (by linarith [s2_pos])
  rw [harea, div_lt_div_iff₀ (by norm_num) hpos]
  nlinarith only [s2_bounds.2, s3_bounds.1, s3_bounds.2]

/-- Bounding integer coordinates for any site or cell within distance `R` of `x`. -/
lemma site_coord_bound_of_dist (ω : ℤ → Bool) (x : Vec2) (R : ℝ) (hR : 0 ≤ R) (i : Site ω)
    (hi : distSq (sitePos ω i) x ≤ R ^ 2) :
    ∃ B : ℕ, -(B : ℤ) ≤ i.blk ∧ i.blk < (B : ℤ) ∧ -(B : ℤ) ≤ i.horz ∧ i.horz < (B : ℤ) := by
  have hy := sitePos_y_in_block ω i
  have hdx : |(sitePos ω i).1 - x.1| ≤ R := by
    unfold distSq normSq dot vsub at hi
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((sitePos ω i).2 - x.2)]
  have hdy : |(sitePos ω i).2 - x.2| ≤ R := by
    unfold distSq normSq dot vsub at hi
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((sitePos ω i).1 - x.1)]
  obtain ⟨B, hB⟩ := exists_nat_gt (max ((|x.2| + R + 10) / hA + 2) ((|x.1| + R + 15) / L + 2))
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hpos : (B : ℤ) ≤ -i.blk := by omega
    have hY := blockBaseY_add_nat_ge ω i.blk (-i.blk).toNat
    have hcast : i.blk + ↑((-i.blk).toNat) = 0 := by omega
    rw [hcast, blockBaseY_zero, zero_sub] at hY
    have hB_le : (B : ℝ) ≤ ((-i.blk).toNat : ℝ) := by exact_mod_cast (by omega : B ≤ (-i.blk).toNat)
    have hY' : (B : ℝ) * hA ≤ -blockBaseY ω i.blk := by nlinarith [hA_pos]
    have h1 : (|x.2| + R + 10) / hA + 2 < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    have h2 : |x.2| + R + 10 < (B : ℝ) * hA - 2 * hA := by
      have := (div_lt_iff₀ hA_pos).mp (by linarith : (|x.2| + R + 10) / hA < (B : ℝ) - 2)
      linarith
    have hhB7 : blockHeight (ω i.blk) ≤ 7 := blockHeight_le_seven (ω i.blk)
    rw [blockBaseY_succ] at hy
    have := abs_le.mp hdy
    have := le_abs_self x.2; have := neg_le_abs x.2
    linarith [hA_pos]
  · by_contra hge
    push Not at hge
    have hY := blockBaseY_add_nat_ge ω 0 i.blk.toNat
    have hcast : (0 : ℤ) + ↑(i.blk.toNat) = i.blk := by omega
    rw [hcast, blockBaseY_zero, sub_zero] at hY
    have hB_le : (B : ℝ) ≤ (i.blk.toNat : ℝ) := by exact_mod_cast (by omega : B ≤ i.blk.toNat)
    have hY' : (B : ℝ) * hA ≤ blockBaseY ω i.blk := by nlinarith [hA_pos]
    have h1 : (|x.2| + R + 10) / hA + 2 < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    have h2 : |x.2| + R + 10 < (B : ℝ) * hA := by
      have := (div_lt_iff₀ hA_pos).mp (by linarith : (|x.2| + R + 10) / hA < (B : ℝ))
      linarith
    have := abs_le.mp hdy; have := le_abs_self x.2; have := neg_le_abs x.2
    linarith
  · -- Lower bound on `i.horz`
    have hz1 : |(sitePos ω i).1 - (i.horz : ℝ) * L| ≤ 14 := sitePos_x_sub_horz_L_le ω i
    have h1 : (|x.1| + R + 15) / L + 2 < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
    have h2 : |x.1| + R + 15 < (B : ℝ) * L := by
      have := (div_lt_iff₀ L_pos).mp (by linarith : (|x.1| + R + 15) / L < (B : ℝ))
      linarith
    have := abs_le.mp hdx; have := abs_le.mp hz1; have := le_abs_self x.1; have := neg_le_abs x.1
    by_contra hlt; push Not at hlt
    have hle : (i.horz : ℝ) ≤ -(B : ℝ) := by exact_mod_cast le_of_lt hlt
    have : (i.horz : ℝ) * L ≤ -(B : ℝ) * L := by nlinarith [L_pos]
    linarith
  · have hz1 : |(sitePos ω i).1 - (i.horz : ℝ) * L| ≤ 14 := sitePos_x_sub_horz_L_le ω i
    have h1 : (|x.1| + R + 15) / L + 2 < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
    have h2 : |x.1| + R + 15 < (B : ℝ) * L := by
      have := (div_lt_iff₀ L_pos).mp (by linarith : (|x.1| + R + 15) / L < (B : ℝ))
      linarith
    have := abs_le.mp hdx; have := abs_le.mp hz1; have := le_abs_self x.1; have := neg_le_abs x.1
    by_contra hge; push Not at hge
    have hle : (B : ℝ) ≤ (i.horz : ℝ) := by exact_mod_cast hge
    have : (B : ℝ) * L ≤ (i.horz : ℝ) * L := by nlinarith [L_pos]
    linarith

/-- Uniform coordinate bound `B` covering all sites/cells within distance `R` of ANY `x ∈ [-M, M]²`. -/
lemma uniform_box_bound (ω : ℤ → Bool) (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ B : ℕ,
      (∀ x : Vec2, |x.1| ≤ M → |x.2| ≤ M → ∀ i : Site ω, distSq (sitePos ω i) x ≤ R ^ 2 →
        -(B : ℤ) ≤ i.blk ∧ i.blk < (B : ℤ) ∧ -(B : ℤ) ≤ i.horz ∧ i.horz < (B : ℤ)) ∧
      (∀ x : Vec2, |x.1| ≤ M → |x.2| ≤ M → ∀ n m : ℤ,
        (cellRect ω n m ∩ closedDisk x R).Nonempty →
        -(B : ℤ) ≤ n ∧ n < (B : ℤ) ∧ -(B : ℤ) ≤ m ∧ m < (B : ℤ)) := by
  obtain ⟨B, hB⟩ := exists_nat_gt (max ((M + R + 25) / hA + 2) ((M + R + 25) / L + 2))
  have hBA : M + R + 25 < (B : ℝ) * hA - 2 * hA := by
    have h1 : (M + R + 25) / hA + 2 < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    have := (div_lt_iff₀ hA_pos).mp (by linarith : (M + R + 25) / hA < (B : ℝ) - 2)
    linarith
  have hBL : M + R + 25 < (B : ℝ) * L - 2 * L := by
    have h1 : (M + R + 25) / L + 2 < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
    have := (div_lt_iff₀ L_pos).mp (by linarith : (M + R + 25) / L < (B : ℝ) - 2)
    linarith
  have hhB7 : ∀ b : Bool, blockHeight b ≤ 7 := blockHeight_le_seven
  have hL3 : L < 3 := L_lt_three
  have hcell_bnd : ∀ (x : Vec2), |x.1| ≤ M → |x.2| ≤ M → ∀ (n m : ℤ) (z : Vec2),
      z ∈ cellRect ω n m → distSq z x ≤ (R + 14) ^ 2 →
      -(B : ℤ) ≤ n ∧ n < (B : ℤ) ∧ -(B : ℤ) ≤ m ∧ m < (B : ℤ) := by
    intro x hx1 hx2 n m z hz hdist
    unfold cellRect at hz; simp only [Set.mem_prod, Set.mem_Ico] at hz
    have hdx : |z.1 - x.1| ≤ R + 14 := by
      unfold distSq normSq dot vsub at hdist
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.2 - x.2)]
    have hdy : |z.2 - x.2| ≤ R + 14 := by
      unfold distSq normSq dot vsub at hdist
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.1 - x.1)]
    have hx1' := abs_le.mp hx1; have hx2' := abs_le.mp hx2
    have hdx' := abs_le.mp hdx; have hdy' := abs_le.mp hdy
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hY := blockBaseY_add_nat_ge ω n (-n).toNat
      have hc : n + ↑((-n).toNat) = 0 := by omega
      rw [hc, blockBaseY_zero, zero_sub] at hY
      have hle : (B : ℝ) ≤ ((-n).toNat : ℝ) := by exact_mod_cast (by omega : B ≤ (-n).toNat)
      have hY' : (B : ℝ) * hA ≤ -blockBaseY ω n := by nlinarith [hA_pos]
      rw [blockBaseY_succ] at hz
      linarith [hhB7 (ω n), hA_pos]
    · by_contra hge; push Not at hge
      have hY := blockBaseY_add_nat_ge ω 0 n.toNat
      have hc : (0 : ℤ) + ↑(n.toNat) = n := by omega
      rw [hc, blockBaseY_zero, sub_zero] at hY
      have hle : (B : ℝ) ≤ (n.toNat : ℝ) := by exact_mod_cast (by omega : B ≤ n.toNat)
      have hY' : (B : ℝ) * hA ≤ blockBaseY ω n := by nlinarith [hA_pos]
      linarith [hA_pos]
    · by_contra hlt; push Not at hlt
      have hle : (m : ℝ) + 1 ≤ -(B : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ -(B : ℤ) + 1)
      have : ((m : ℝ) + 1) * L ≤ (-(B : ℝ) + 1) * L := by nlinarith [L_pos]
      linarith [L_pos]
    · by_contra hge; push Not at hge
      have hle : (B : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
      have : (B : ℝ) * L ≤ (m : ℝ) * L := by nlinarith [L_pos]
      linarith [L_pos]
  refine ⟨B, fun x hx1 hx2 i hi => ?_, fun x hx1 hx2 n m ⟨z, hz1, hz2⟩ => ?_⟩
  · let z : Vec2 := ((i.horz : ℝ) * L, blockBaseY ω i.blk)
    have hz_mem : z ∈ cellRect ω i.blk i.horz := by
      unfold cellRect z; simp only [Set.mem_prod, Set.mem_Ico]
      exact ⟨⟨le_rfl, by linarith [L_pos]⟩, ⟨le_rfl, by rw [blockBaseY_succ]; linarith [blockHeight_pos (ω i.blk)]⟩⟩
    have hzd : distSq z (sitePos ω i) ≤ 14 ^ 2 := by
      rw [distSq_symm]; exact sitePos_cellRect_distSq_le ω i.blk i.horz i ⟨rfl, rfl⟩ hz_mem
    have hzx : distSq z x ≤ (R + 14) ^ 2 := by
      have := distSq_triangle_le (by norm_num : (0 : ℝ) ≤ 14) hR hzd hi
      linarith
    exact hcell_bnd x hx1 hx2 i.blk i.horz z hz_mem hzx
  · have hzx : distSq z x ≤ (R + 14) ^ 2 := by
      unfold closedDisk at hz2; simp only [Set.mem_setOf_eq] at hz2
      nlinarith
    exact hcell_bnd x hx1 hx2 n m z hz1 hzx

/-- Explicit finite site-box `siteBox ω B` covering `[-B, B) × [-B, B)`. -/
def siteBox (ω : ℤ → Bool) (B : ℕ) : Finset (Site ω) :=
  ((Finset.Ico (-(B : ℤ)) (B : ℤ)) ×ˢ (Finset.Ico (-(B : ℤ)) (B : ℤ))).biUnion
    (fun p => (blockCellSites ω p.1 p.2).toFinset)

lemma mem_siteBox (ω : ℤ → Bool) (B : ℕ) (i : Site ω) :
    i ∈ siteBox ω B ↔ -(B : ℤ) ≤ i.blk ∧ i.blk < (B : ℤ) ∧ -(B : ℤ) ≤ i.horz ∧ i.horz < (B : ℤ) := by
  unfold siteBox blockCellSites
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, List.mem_toFinset,
    List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨⟨n, m⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ <;> exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases i with ⟨n, isD, k, hk, m⟩
    refine ⟨(n, m), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
    cases isD
    · left; exact ⟨⟨k, hk⟩, rfl⟩
    · right; exact ⟨⟨k, hk⟩, rfl⟩

/-- On any bounded domain `[-M, M]²`, `ballCount (Sigma7Packing ω) x R` equals the finite sum of
disk indicators over `siteBox ω B`. -/
lemma ballCount_eq_sum_indicators (ω : ℤ → Bool) (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ B : ℕ, ∀ x : Vec2, |x.1| ≤ M → |x.2| ≤ M →
      (ballCount (Sigma7Packing ω) x R : ℝ) =
      ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨B, hB, _⟩ := uniform_box_bound ω M R hM hR
  refine ⟨B, fun x hx1 hx2 => ?_⟩
  classical
  have hset : ballSet (Sigma7Packing ω) x R =
      sitePos ω '' ((siteBox ω B).filter (fun i => distSq (sitePos ω i) x ≤ R ^ 2) : Set (Site ω)) := by
    ext p
    simp only [ballSet, Sigma7Packing, closedDisk, Set.mem_inter_iff, Set.mem_range,
      Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_siteBox]
    constructor
    · rintro ⟨⟨i, rfl⟩, hd⟩
      exact ⟨i, ⟨hB x hx1 hx2 i hd, hd⟩, rfl⟩
    · rintro ⟨i, ⟨_, hd⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, hd⟩
  have hcard : ballCount (Sigma7Packing ω) x R =
      ((siteBox ω B).filter (fun i => distSq (sitePos ω i) x ≤ R ^ 2)).card := by
    unfold ballCount
    rw [hset, Set.ncard_image_of_injective _ (sitePos_injective ω), Set.ncard_coe_finset]
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hd : distSq (sitePos ω i) x ≤ R ^ 2
  · have hmem : x ∈ closedDisk (sitePos ω i) R := by
      unfold closedDisk; simp only [Set.mem_setOf_eq]; rw [distSq_symm]; exact hd
    simp [hd, Set.indicator_of_mem hmem]
  · have hnmem : x ∉ closedDisk (sitePos ω i) R := by
      unfold closedDisk; simp only [Set.mem_setOf_eq]; rw [distSq_symm]; exact hd
    simp [hd, Set.indicator_of_notMem hnmem]

/-- Measurability and integrability of `(ballCount (Sigma7Packing ω) x R - μ)²` on `[-M, M]²`. -/
lemma integrableOn_ballCount_sub_sq (ω : ℤ → Bool) (M R μ : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    IntegrableOn (fun x : Vec2 => ((ballCount (Sigma7Packing ω) x R : ℝ) - μ) ^ 2)
      (Set.Icc (-M) M ×ˢ Set.Icc (-M) M) volume := by
  obtain ⟨B, hB⟩ := ballCount_eq_sum_indicators ω M R hM hR
  set Q : Set Vec2 := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQ_fin : volume Q < ⊤ := by
    unfold Q
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  set g : Vec2 → ℝ := fun x =>
    ((∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x) - μ) ^ 2
  have hg_meas : Measurable g := by
    have hsum : Measurable (fun x : Vec2 =>
        ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x) :=
      Finset.measurable_sum _ (fun i _ =>
        measurable_const.indicator (measurableSet_closedDisk (sitePos ω i) R))
    exact (hsum.sub measurable_const).pow_const 2
  have hg_bnd : ∀ x : Vec2, ‖g x‖ ≤ (((siteBox ω B).card : ℝ) + |μ|) ^ 2 := by
    intro x
    have h0 : 0 ≤ ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x := by
      apply Finset.sum_nonneg; intro i _
      by_cases h : x ∈ closedDisk (sitePos ω i) R <;> simp [h]
    have h1 : ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x ≤
        ((siteBox ω B).card : ℝ) := by
      calc ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x
          ≤ ∑ _i ∈ siteBox ω B, (1 : ℝ) := by
            apply Finset.sum_le_sum; intro i _
            by_cases h : x ∈ closedDisk (sitePos ω i) R <;> simp [h]
        _ = ((siteBox ω B).card : ℝ) := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |(∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x) - μ| ≤
        ((siteBox ω B).card : ℝ) + |μ| := by
      have t := abs_sub (∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) x) μ
      rw [abs_of_nonneg h0] at t; linarith
    have hlo := (abs_le.mp habs).1; have hhi := (abs_le.mp habs).2
    nlinarith
  have hg_int : IntegrableOn g Q volume :=
    IntegrableOn.of_bound hQ_fin hg_meas.aestronglyMeasurable ((((siteBox ω B).card : ℝ) + |μ|) ^ 2)
      (ae_of_all _ (fun x => hg_bnd x))
  refine hg_int.congr_fun (fun x hx => ?_) hQ_meas
  unfold Q at hx; simp only [Set.mem_prod, Set.mem_Icc] at hx
  have hx1 : |x.1| ≤ M := abs_le.mpr hx.1
  have hx2 : |x.2| ≤ M := abs_le.mpr hx.2
  simp only [g, hB x hx1 hx2]

/-- **Pure-region ball-counting sandwich theorem**: if every block intersecting
`[x.2 - R - 14, x.2 + R + 14]` has type `b` (`false` = A, `true` = B), then for `R ≥ 14`,
`ρ_b · π (R - 14)² ≤ ballCount (Sigma7Packing ω) x R ≤ ρ_b · π (R + 14)²`. -/
theorem ballCount_pure_region (ω : ℤ → Bool) (b : Bool) (x : Vec2) (R : ℝ) (hR : 14 ≤ R)
    (hpure : ∀ n : ℤ, blockBaseY ω n ≤ x.2 + R + 14 → x.2 - R - 14 ≤ blockBaseY ω (n + 1) →
      ω n = b) :
    blockDensity b * (Real.pi * (R - 14) ^ 2) ≤ (ballCount (Sigma7Packing ω) x R : ℝ) ∧
    (ballCount (Sigma7Packing ω) x R : ℝ) ≤ blockDensity b * (Real.pi * (R + 14) ^ 2) := by
  classical
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 ≤ max |x.1| |x.2| := le_trans (abs_nonneg x.1) (le_max_left _ _)
  obtain ⟨B, hB_site, hB_cell⟩ := uniform_box_bound ω (max |x.1| |x.2|) (R + 14) hM0 (by linarith)
  set cells : Finset (ℤ × ℤ) := Finset.Ico (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Ico (-(B : ℤ)) (B : ℤ)
  have hcell_card : ∀ n m : ℤ, (blockCellSites ω n m).toFinset.card = 2 * blockH (ω n) := by
    intro n m
    have hnd : (blockCellSites ω n m).Nodup := by
      unfold blockCellSites
      rw [List.nodup_append]
      refine ⟨(List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)),
              (List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)), ?_⟩
      intro u hu v hv huv
      simp only [List.mem_map] at hu hv
      rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
      have := congrArg Site.isD huv; simp at this
    rw [List.toFinset_card_of_nodup hnd]
    unfold blockCellSites; simp; ring
  have hball_eq_finset :
      ballCount (Sigma7Packing ω) x R =
      ((siteBox ω B).filter (fun i => distSq (sitePos ω i) x ≤ R ^ 2)).card := by
    have hset : ballSet (Sigma7Packing ω) x R =
        sitePos ω '' ((siteBox ω B).filter (fun i => distSq (sitePos ω i) x ≤ R ^ 2) : Set (Site ω)) := by
      ext p
      simp only [ballSet, Sigma7Packing, closedDisk, Set.mem_inter_iff, Set.mem_range,
        Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_siteBox]
      constructor
      · rintro ⟨⟨i, rfl⟩, hd⟩
        have hd' : distSq (sitePos ω i) x ≤ (R + 14) ^ 2 := by nlinarith
        exact ⟨i, ⟨hB_site x (le_max_left _ _) (le_max_right _ _) i hd', hd⟩, rfl⟩
      · rintro ⟨i, ⟨_, hd⟩, rfl⟩
        exact ⟨⟨i, rfl⟩, hd⟩
    unfold ballCount
    rw [hset, Set.ncard_image_of_injective _ (sitePos_injective ω), Set.ncard_coe_finset]
  have harea_pos : 0 < L * blockHeight b := mul_pos L_pos (blockHeight_pos b)
  constructor
  · -- LOWER BOUND: `I_low = {p ∈ cells | (cellRect p ∩ closedDisk x (R - 14)).Nonempty}`
    set I_low := cells.filter (fun p => (cellRect ω p.1 p.2 ∩ closedDisk x (R - 14)).Nonempty)
    have hω_low : ∀ p ∈ I_low, ω p.1 = b := by
      intro p hp
      simp only [I_low, Finset.mem_filter] at hp
      rcases hp.2 with ⟨z, hz1, hz2⟩
      unfold cellRect at hz1; simp only [Set.mem_prod, Set.mem_Ico] at hz1
      unfold closedDisk at hz2; simp only [Set.mem_setOf_eq] at hz2
      have hdy : |z.2 - x.2| ≤ R - 14 := by
        unfold distSq normSq dot vsub at hz2
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z.1 - x.1)]
      have hdy' := abs_le.mp hdy
      exact hpure p.1 (by linarith) (by linarith)
    -- `closedDisk x (R - 14) ⊆ ⋃ p ∈ I_low, cellRect p`
    have hcov : closedDisk x (R - 14) ⊆ ⋃ p ∈ I_low, cellRect ω p.1 p.2 := by
      intro z hz
      obtain ⟨n, m, hzm⟩ := exists_cellRect ω z
      refine Set.mem_iUnion₂.mpr ⟨(n, m), ?_, hzm⟩
      simp only [I_low, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_Ico]
      have hz_big : z ∈ closedDisk x (R + 14) := by
        unfold closedDisk at hz ⊢; simp only [Set.mem_setOf_eq] at hz ⊢; nlinarith only [hz, hR]
      have hbm := hB_cell x (le_max_left _ _) (le_max_right _ _) n m ⟨z, hzm, hz_big⟩
      exact ⟨⟨⟨hbm.1, hbm.2.1⟩, ⟨hbm.2.2.1, hbm.2.2.2⟩⟩, ⟨z, hzm, hz⟩⟩
    -- Volume lower bound on `I_low.card`
    have hvol_low : Real.pi * (R - 14) ^ 2 ≤ (I_low.card : ℝ) * (L * blockHeight b) := by
      have hv1 : volume (closedDisk x (R - 14)) ≤ ∑ p ∈ I_low, volume (cellRect ω p.1 p.2) := by
        calc volume (closedDisk x (R - 14))
            ≤ volume (⋃ p ∈ I_low, cellRect ω p.1 p.2) := measure_mono hcov
          _ ≤ ∑ p ∈ I_low, volume (cellRect ω p.1 p.2) := measure_biUnion_finset_le I_low _
      rw [volume_closedDisk x (by linarith)] at hv1
      have hsum : ∑ p ∈ I_low, volume (cellRect ω p.1 p.2) =
          ENNReal.ofReal ((I_low.card : ℝ) * (L * blockHeight b)) := by
        have h1 : ∀ p ∈ I_low, volume (cellRect ω p.1 p.2) = ENNReal.ofReal (L * blockHeight b) := by
          intro p hp; rw [volume_cellRect, hω_low p hp]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hsum] at hv1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (le_of_lt harea_pos))).mp hv1
    -- Every site in every cell of `I_low` lies in `ballSet(x, R)`!
    have hsub_sites :
        I_low.biUnion (fun p => (blockCellSites ω p.1 p.2).toFinset) ⊆
        (siteBox ω B).filter (fun i => distSq (sitePos ω i) x ≤ R ^ 2) := by
      intro i hi
      simp only [Finset.mem_biUnion, List.mem_toFinset] at hi
      rcases hi with ⟨p, hp, hip⟩
      have hpm : i.blk = p.1 ∧ i.horz = p.2 := by
        unfold blockCellSites at hip
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hip
        rcases hip with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      simp only [I_low, Finset.mem_filter, cells, Finset.mem_product, Finset.mem_Ico] at hp
      rcases hp.2 with ⟨z, hz1, hz2⟩
      have hdz : distSq (sitePos ω i) z ≤ 14 ^ 2 := sitePos_cellRect_distSq_le ω p.1 p.2 i hpm hz1
      have hdx : distSq (sitePos ω i) x ≤ R ^ 2 := by
        unfold closedDisk at hz2; simp only [Set.mem_setOf_eq] at hz2
        have := distSq_triangle_le (by norm_num : (0 : ℝ) ≤ 14) (by linarith : 0 ≤ R - 14) hdz hz2
        linarith
      simp only [Finset.mem_filter, mem_siteBox]
      exact ⟨⟨by rw [hpm.1]; exact hp.1.1.1, by rw [hpm.1]; exact hp.1.1.2,
              by rw [hpm.2]; exact hp.1.2.1, by rw [hpm.2]; exact hp.1.2.2⟩, hdx⟩
    have hcard_ge : I_low.card * (2 * blockH b) ≤ ballCount (Sigma7Packing ω) x R := by
      rw [hball_eq_finset]
      have hbi : (I_low.biUnion (fun p => (blockCellSites ω p.1 p.2).toFinset)).card =
          I_low.card * (2 * blockH b) := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ p ∈ I_low, (blockCellSites ω p.1 p.2).toFinset.card = 2 * blockH b := by
            intro p hp; rw [hcell_card, hω_low p hp]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
        · intro p _ q _ hpq
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i hip hiq
          simp only [List.mem_toFinset] at hip hiq
          unfold blockCellSites at hip hiq
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hip hiq
          have h1 : i.blk = p.1 ∧ i.horz = p.2 := by rcases hip with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
          have h2 : i.blk = q.1 ∧ i.horz = q.2 := by rcases hiq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
          exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
      rw [← hbi]
      exact Finset.card_le_card hsub_sites
    have hcard_ge_r : (I_low.card : ℝ) * ((2 * blockH b : ℕ) : ℝ) ≤ (ballCount (Sigma7Packing ω) x R : ℝ) := by
      exact_mod_cast hcard_ge
    unfold blockDensity
    rw [div_mul_eq_mul_div, div_le_iff₀ harea_pos]
    have hpos2 : (0 : ℝ) ≤ ((2 * blockH b : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hvol_low, hcard_ge_r, hpos2, harea_pos]
  · -- UPPER BOUND: `I_hi = {p ∈ cells | ∃ i ∈ blockCellSites p, distSq (sitePos i) x ≤ R²}`
    set I_hi := cells.filter (fun p =>
      ∃ i ∈ blockCellSites ω p.1 p.2, distSq (sitePos ω i) x ≤ R ^ 2)
    have hω_hi : ∀ p ∈ I_hi, ω p.1 = b := by
      intro p hp
      simp only [I_hi, Finset.mem_filter] at hp
      rcases hp.2 with ⟨i, hi_mem, hd⟩
      have hpm : i.blk = p.1 ∧ i.horz = p.2 := by
        unfold blockCellSites at hi_mem
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi_mem
        rcases hi_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hyi := sitePos_y_in_block ω i; rw [hpm.1] at hyi
      have hdy : |(sitePos ω i).2 - x.2| ≤ R := by
        unfold distSq normSq dot vsub at hd
        rw [abs_le]; constructor <;> nlinarith only [hd, sq_nonneg ((sitePos ω i).1 - x.1), hR0]
      have hdy' := abs_le.mp hdy
      exact hpure p.1 (by linarith only [hyi.1, hdy'.2]) (by linarith only [hyi.2, hdy'.1])
    -- Every cell in `I_hi` is contained in `closedDisk x (R + 14)`!
    have hsub_vol : (⋃ p ∈ I_hi, cellRect ω p.1 p.2) ⊆ closedDisk x (R + 14) := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      rcases hz with ⟨p, hp, hzp⟩
      simp only [I_hi, Finset.mem_filter] at hp
      rcases hp.2 with ⟨i, hi_mem, hix⟩
      have hpm : i.blk = p.1 ∧ i.horz = p.2 := by
        unfold blockCellSites at hi_mem
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi_mem
        rcases hi_mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have hdz : distSq z (sitePos ω i) ≤ 14 ^ 2 := by
        rw [distSq_symm]; exact sitePos_cellRect_distSq_le ω p.1 p.2 i hpm hzp
      unfold closedDisk; simp only [Set.mem_setOf_eq]
      have htri := distSq_triangle_le (by norm_num : (0 : ℝ) ≤ 14) hR0 hdz hix
      linarith only [htri]
    have hvol_hi : (I_hi.card : ℝ) * (L * blockHeight b) ≤ Real.pi * (R + 14) ^ 2 := by
      have hv1 : ∑ p ∈ I_hi, volume (cellRect ω p.1 p.2) ≤ volume (closedDisk x (R + 14)) := by
        rw [← measure_biUnion_finset (fun p _ q _ hpq => cellRect_disjoint ω hpq)
          (fun p _ => measurableSet_cellRect ω p.1 p.2)]
        exact measure_mono hsub_vol
      rw [volume_closedDisk x (by linarith only [hR0])] at hv1
      have hsum : ∑ p ∈ I_hi, volume (cellRect ω p.1 p.2) =
          ENNReal.ofReal ((I_hi.card : ℝ) * (L * blockHeight b)) := by
        have h1 : ∀ p ∈ I_hi, volume (cellRect ω p.1 p.2) = ENNReal.ofReal (L * blockHeight b) := by
          intro p hp; rw [volume_cellRect, hω_hi p hp]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hsum] at hv1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Real.pi_pos.le (sq_nonneg _))).mp hv1
    -- Every site in `ballSet(x, R)` belongs to some cell in `I_hi`!
    have hsub_sites :
        (siteBox ω B).filter (fun i => distSq (sitePos ω i) x ≤ R ^ 2) ⊆
        I_hi.biUnion (fun p => (blockCellSites ω p.1 p.2).toFinset) := by
      intro i hi
      simp only [Finset.mem_filter, mem_siteBox] at hi
      have him : i ∈ blockCellSites ω i.blk i.horz := by
        rcases i with ⟨n, isD, k, hk, m⟩
        unfold blockCellSites
        simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
        cases isD
        · left; exact ⟨⟨k, hk⟩, rfl⟩
        · right; exact ⟨⟨k, hk⟩, rfl⟩
      simp only [Finset.mem_biUnion, List.mem_toFinset, I_hi, Finset.mem_filter, cells,
        Finset.mem_product, Finset.mem_Ico]
      exact ⟨(i.blk, i.horz), ⟨⟨⟨hi.1.1, hi.1.2.1⟩, ⟨hi.1.2.2.1, hi.1.2.2.2⟩⟩, ⟨i, him, hi.2⟩⟩, him⟩
    have hcard_le : ballCount (Sigma7Packing ω) x R ≤ I_hi.card * (2 * blockH b) := by
      rw [hball_eq_finset]
      refine le_trans (Finset.card_le_card hsub_sites) ?_
      refine le_trans Finset.card_biUnion_le ?_
      have h1 : ∀ p ∈ I_hi, (blockCellSites ω p.1 p.2).toFinset.card = 2 * blockH b := by
        intro p hp; rw [hcell_card, hω_hi p hp]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    have hcard_le_r : (ballCount (Sigma7Packing ω) x R : ℝ) ≤ (I_hi.card : ℝ) * ((2 * blockH b : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    unfold blockDensity
    rw [div_mul_eq_mul_div, le_div_iff₀ harea_pos]
    have hpos2 : (0 : ℝ) ≤ ((2 * blockH b : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hvol_hi, hcard_le_r, hpos2, harea_pos]

/-! ### Section 2: Explicit Deterministic Counterexample `ω_run` -/

/-- Explicit deterministic slab sequence `ω_run : ℤ → Bool` with alternating growing runs:
for each `r ≥ 1`, `[r², r² + r)` is a pure Block A run of length `r`, and `[r² + r, (r+1)²)`
is a pure Block B run of length `r + 1` (mirrored to `ℤ` via `natAbs`). -/
def ω_run (n : ℤ) : Bool :=
  let m := n.natAbs
  let r := Nat.sqrt m
  decide (r * r + r ≤ m)

lemma ω_run_pure_A (r m : ℕ) (h1 : r * r ≤ m) (h2 : m < r * r + r) :
    ω_run (m : ℤ) = false := by
  unfold ω_run
  have hsq : Nat.sqrt m = r := (Nat.eq_sqrt.mpr ⟨h1, by nlinarith⟩).symm
  simp only [Int.natAbs_natCast, hsq, decide_eq_false_iff_not, not_le]
  exact h2

lemma ω_run_pure_B (r m : ℕ) (h1 : r * r + r ≤ m) (h2 : m < (r + 1) * (r + 1)) :
    ω_run (m : ℤ) = true := by
  unfold ω_run
  have hsq : Nat.sqrt m = r := (Nat.eq_sqrt.mpr ⟨by omega, h2⟩).symm
  simp only [Int.natAbs_natCast, hsq, decide_eq_true_eq]
  exact h1

/-- Exact vertical coordinate `blockBaseY ω_run (K²)` for every `K : ℕ`:
`blockBaseY ω_run (K²) = (K (K - 1) / 2) * hA + (K (K + 1) / 2) * hB`. -/
lemma blockBaseY_ω_run_sq (K : ℕ) :
    blockBaseY ω_run ((K * K : ℕ) : ℤ) =
    ((K * (K - 1) / 2 : ℕ) : ℝ) * hA + ((K * (K + 1) / 2 : ℕ) : ℝ) * hB := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : blockBaseY ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) =
        blockBaseY ω_run ((K * K : ℕ) : ℤ) + (K : ℝ) * hA + ((K + 1 : ℕ) : ℝ) * hB := by
      -- Step 1: `[K^2, K^2 + K)` are all Block A (`false`)
      have hA_run : ∀ j : ℕ, j ≤ K →
          blockBaseY ω_run ((K * K + j : ℕ) : ℤ) = blockBaseY ω_run ((K * K : ℕ) : ℤ) + (j : ℝ) * hA := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          have hc : ((K * K + (j + 1) : ℕ) : ℤ) = ((K * K + j : ℕ) : ℤ) + 1 := by push_cast; ring
          rw [hc, blockBaseY_succ, ω_run_pure_A K (K * K + j) (by omega) (by omega)]
          change blockBaseY ω_run ((K * K + j : ℕ) : ℤ) + hA = _
          rw [ihj (by omega)]; push_cast; ring
      -- Step 2: `[K^2 + K, (K+1)^2)` are all Block B (`true`)
      have hB_run : ∀ j : ℕ, j ≤ K + 1 →
          blockBaseY ω_run ((K * K + K + j : ℕ) : ℤ) =
          blockBaseY ω_run ((K * K + K : ℕ) : ℤ) + (j : ℝ) * hB := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          have hc : ((K * K + K + (j + 1) : ℕ) : ℤ) = ((K * K + K + j : ℕ) : ℤ) + 1 := by push_cast; ring
          rw [hc, blockBaseY_succ, ω_run_pure_B K (K * K + K + j) (by omega) (by nlinarith)]
          change blockBaseY ω_run ((K * K + K + j : ℕ) : ℤ) + hB = _
          rw [ihj (by omega)]; push_cast; ring
      have heq : (K + 1) * (K + 1) = K * K + K + (K + 1) := by ring
      rw [heq, hB_run (K + 1) le_rfl, hA_run K le_rfl]
    rw [hsplit, ih]
    have hnat1 : (K + 1) * K / 2 = K * (K - 1) / 2 + K := by
      have h2a : 2 ∣ K * (K - 1) := two_dvd_mul_pred K
      have h2b : 2 ∣ (K + 1) * K := by simpa [Nat.mul_comm] using two_dvd_mul_succ K
      have hm1 := Nat.div_mul_cancel h2a
      have hm2 := Nat.div_mul_cancel h2b
      have hmul : (K + 1) * K = K * (K - 1) + 2 * K := by
        cases K with
        | zero => rfl
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    have hnat2 : (K + 1) * (K + 2) / 2 = K * (K + 1) / 2 + (K + 1) := by
      have h2a := two_dvd_mul_succ K
      have h2b := two_dvd_mul_succ (K + 1)
      have hm1 := Nat.div_mul_cancel h2a
      have hm2 := Nat.div_mul_cancel h2b
      have hmul : (K + 1) * (K + 2) = K * (K + 1) + 2 * (K + 1) := by ring
      omega
    have hr1 : (((K + 1) * (K + 1 - 1) / 2 : ℕ) : ℝ) = ((K * (K - 1) / 2 : ℕ) : ℝ) + (K : ℝ) := by
      simp only [Nat.add_sub_cancel]; exact_mod_cast hnat1
    have hr2 : (((K + 1) * (K + 1 + 1) / 2 : ℕ) : ℝ) = ((K * (K + 1) / 2 : ℕ) : ℝ) + ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat2
    rw [hr1, hr2]; ring

/-- Spatial number variance over the square `[-M, M]²` for spherical windows of radius `R`
and any candidate mean `μ : ℝ`. -/
noncomputable def boxSpatialVar (X : Set Vec2) (M R μ : ℝ) : ℝ :=
  (1 / (2 * M) ^ 2) * ∫ x in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M),
    ((ballCount X x R : ℝ) - μ) ^ 2

/-- Standard deterministic hyperuniformity predicate (Torquato–Stillinger 2003):
there exists a candidate mean function `μ : ℝ → ℝ` (typically `ρ̄ π R²`) such that
the asymptotic spatial number variance grows strictly slower than window area `R²`, i.e.,
for every `ε > 0`, eventually in `R`, for arbitrarily large `M`, `boxSpatialVar X M R (μ R) ≤ ε R²`. -/
def IsHyperuniformDeterministic (X : Set Vec2) : Prop :=
  ∃ μ : ℝ → ℝ, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀,
    ∀ M₀ : ℝ, ∃ M ≥ M₀, boxSpatialVar X M R (μ R) ≤ ε * R ^ 2

/-- **Main Deterministic Non-Hyperuniformity Theorem**:
For `Sigma7Packing ω_run`, for **every** radius `R ≥ 4000` and **every** real number `μ : ℝ`,
the spatial number variance over `[-M, M]²` satisfies
`boxSpatialVar (Sigma7Packing ω_run) M R μ ≥ (1 / 100000) * R⁴`
for all sufficiently large `M`! -/
theorem omega_run_variance_lower_bound (R : ℝ) (hR : 4000 ≤ R) (μ : ℝ) :
    ∃ M₀ : ℝ, ∀ M ≥ M₀,
      (1 : ℝ) / 100000 * R ^ 4 ≤ boxSpatialVar (Sigma7Packing ω_run) M R μ := by
  -- Step 1: Uniform pointwise gap between pure-A interiors and pure-B interiors!
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hA_hi : blockDensity false * (Real.pi * (R + 14) ^ 2) ≤ (103 / 100) * Real.pi * R ^ 2 := by
    have h1 : blockDensity false < 102 / 100 := blockDensity_false_lt
    have h2 : (R + 14) ^ 2 ≤ (103 / 102) * R ^ 2 := by nlinarith only [hR]
    calc blockDensity false * (Real.pi * (R + 14) ^ 2)
        ≤ (102 / 100) * (Real.pi * ((103 / 102) * R ^ 2)) :=
          mul_le_mul (le_of_lt h1) (mul_le_mul_of_nonneg_left h2 (le_of_lt Real.pi_pos))
            (mul_nonneg (le_of_lt Real.pi_pos) (sq_nonneg _)) (by norm_num)
      _ = (103 / 100) * Real.pi * R ^ 2 := by ring
  have hB_lo : (104 / 100) * Real.pi * R ^ 2 ≤ blockDensity true * (Real.pi * (R - 14) ^ 2) := by
    have h1 : (105 : ℝ) / 100 < blockDensity true := blockDensity_true_gt
    have h2 : (104 / 105) * R ^ 2 ≤ (R - 14) ^ 2 := by nlinarith only [hR]
    calc (104 / 100) * Real.pi * R ^ 2
        = (105 / 100) * (Real.pi * ((104 / 105) * R ^ 2)) := by ring
      _ ≤ blockDensity true * (Real.pi * (R - 14) ^ 2) :=
          mul_le_mul (le_of_lt h1) (mul_le_mul_of_nonneg_left h2 (le_of_lt Real.pi_pos))
            (mul_nonneg (le_of_lt Real.pi_pos) (by positivity)) (by linarith only [h1])
  -- Exact height of pure A run `[r^2, r^2 + r)` and pure B run `[r^2 + r, (r+1)^2)`
  have hrunA_len : ∀ r : ℕ,
      blockBaseY ω_run ((r * r + r : ℕ) : ℤ) - blockBaseY ω_run ((r * r : ℕ) : ℤ) = (r : ℝ) * hA := by
    intro r
    have haux : ∀ j : ℕ, j ≤ r →
        blockBaseY ω_run ((r * r + j : ℕ) : ℤ) = blockBaseY ω_run ((r * r : ℕ) : ℤ) + (j : ℝ) * hA := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hc : ((r * r + (j + 1) : ℕ) : ℤ) = ((r * r + j : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hc, blockBaseY_succ, ω_run_pure_A r (r * r + j) (by omega) (by omega)]
        change blockBaseY ω_run ((r * r + j : ℕ) : ℤ) + hA = _
        rw [ih (by omega)]; push_cast; ring
    linarith [haux r le_rfl]
  have hrunB_len : ∀ r : ℕ,
      blockBaseY ω_run (((r + 1) * (r + 1) : ℕ) : ℤ) - blockBaseY ω_run ((r * r + r : ℕ) : ℤ) =
      ((r + 1 : ℕ) : ℝ) * hB := by
    intro r
    have haux : ∀ j : ℕ, j ≤ r + 1 →
        blockBaseY ω_run ((r * r + r + j : ℕ) : ℤ) =
        blockBaseY ω_run ((r * r + r : ℕ) : ℤ) + (j : ℝ) * hB := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hc : ((r * r + r + (j + 1) : ℕ) : ℤ) = ((r * r + r + j : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hc, blockBaseY_succ, ω_run_pure_B r (r * r + r + j) (by omega) (by nlinarith)]
        change blockBaseY ω_run ((r * r + r + j : ℕ) : ℤ) + hB = _
        rw [ih (by omega)]; push_cast; ring
    have heq : (r + 1) * (r + 1) = r * r + r + (r + 1) := by ring
    rw [heq]; linarith [haux (r + 1) le_rfl]
  -- Choose `r0 : ℕ` so that `r0 * hA ≥ 4 * (R + 15)` (so every cycle `r ≥ r0` has wide pure interiors!)
  obtain ⟨r0, hr0⟩ := exists_nat_gt (4 * (R + 15) / hA + 2)
  have hr0_hA : 4 * (R + 15) ≤ (r0 : ℝ) * hA := by
    have := (div_lt_iff₀ hA_pos).mp (by linarith : 4 * (R + 15) / hA < (r0 : ℝ))
    linarith
  have hhA4 : 4 < hA := hA_gt_four
  have hhA46 : hA < 46 / 10 := hA_lt_46
  have hhB6 : 6 < hB := hB_gt_six
  have hhB65 : hB < 65 / 10 := hB_lt_65
  -- Threshold `M₀`: choose `K₀` huge enough that cycles `[r0, K)` occupy > 1/10 of `[0, M]` in pure-A AND pure-B interiors!
  set K0 : ℕ := 10 * (r0 + 10)
  set M0 : ℝ := blockBaseY ω_run ((K0 * K0 : ℕ) : ℤ) + 1
  refine ⟨M0, fun M hM => ?_⟩
  have hM_pos : 0 < M := by
    have h0 : 0 ≤ blockBaseY ω_run ((K0 * K0 : ℕ) : ℤ) := by
      have := blockBaseY_add_nat_ge ω_run 0 (K0 * K0)
      simp only [zero_add, blockBaseY_zero, sub_zero] at this
      linarith [mul_nonneg (Nat.cast_nonneg (K0 * K0)) (le_of_lt hA_pos)]
    linarith
  -- Find the largest `K : ℕ` with `blockBaseY ω_run (K²) ≤ M`
  have hK_ex : ∃ K : ℕ, K0 ≤ K ∧ blockBaseY ω_run ((K * K : ℕ) : ℤ) ≤ M ∧
      M < blockBaseY ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) := by
    have hup : ∃ N : ℕ, M < blockBaseY ω_run ((N * N : ℕ) : ℤ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (M / hA + 1)
      refine ⟨N, ?_⟩
      have h1 := blockBaseY_add_nat_ge ω_run 0 (N * N)
      simp only [zero_add, blockBaseY_zero, sub_zero] at h1
      have h2 : M < (N : ℝ) * hA := (div_lt_iff₀ hA_pos).mp (by linarith)
      have h3 : (N : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self N
      nlinarith [hA_pos]
    rcases hup with ⟨N, hN⟩
    have hK0_le : blockBaseY ω_run ((K0 * K0 : ℕ) : ℤ) ≤ M := by unfold M0 at hM; linarith
    have hK0_lt_N : K0 < N := by
      by_contra hge; push Not at hge
      have hle : blockBaseY ω_run ((N * N : ℕ) : ℤ) ≤ blockBaseY ω_run ((K0 * K0 : ℕ) : ℤ) :=
        blockBaseY_mono ω_run (by exact_mod_cast Nat.mul_le_mul hge hge)
      linarith
    have hstep : ∀ d : ℕ, ∀ a : ℕ, K0 ≤ a →
        blockBaseY ω_run ((a * a : ℕ) : ℤ) ≤ M →
        M < blockBaseY ω_run (((a + d) * (a + d) : ℕ) : ℤ) →
        ∃ K : ℕ, K0 ≤ K ∧ blockBaseY ω_run ((K * K : ℕ) : ℤ) ≤ M ∧
          M < blockBaseY ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) := by
      intro d
      induction d with
      | zero => intro a _ h1 h2; rw [Nat.add_zero] at h2; linarith only [h1, h2]
      | succ d ih =>
        intro a ha h1 h2
        by_cases hm : M < blockBaseY ω_run (((a + 1) * (a + 1) : ℕ) : ℤ)
        · exact ⟨a, ha, h1, hm⟩
        · have hm' : blockBaseY ω_run (((a + 1) * (a + 1) : ℕ) : ℤ) ≤ M := not_lt.mp hm
          have h2' : M < blockBaseY ω_run ((((a + 1) + d) * ((a + 1) + d) : ℕ) : ℤ) := by
            convert h2 using 3; ring
          exact ih (a + 1) (by omega) hm' h2'
    exact hstep (N - K0) K0 le_rfl hK0_le (by rwa [Nat.add_sub_cancel' (le_of_lt hK0_lt_N)])
  rcases hK_ex with ⟨K, hK_ge, hK_le, hK_gt⟩
  -- Upper bound on `M` in terms of `K`: `M ≤ 6 * (K + 1)²`
  have hM_le_K : M ≤ 6 * ((K : ℝ) + 1) ^ 2 := by
    have h1 := blockBaseY_ω_run_sq (K + 1)
    have h2a : (((K + 1) * (K + 1 - 1) / 2 : ℕ) : ℝ) ≤ ((K : ℝ) + 1) ^ 2 / 2 := by
      have : ((K + 1) * (K + 1 - 1) / 2) * 2 ≤ (K + 1) * (K + 1) := by
        calc ((K + 1) * (K + 1 - 1) / 2) * 2 ≤ (K + 1) * (K + 1 - 1) := Nat.div_mul_le_self _ 2
          _ ≤ (K + 1) * (K + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have : (((K + 1) * (K + 1 - 1) / 2 : ℕ) : ℝ) * 2 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 1) := by
        exact_mod_cast this
      linarith only [this]
    have h2b : (((K + 1) * (K + 1 + 1) / 2 : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) / 2 := by
      have : ((K + 1) * (K + 1 + 1) / 2) * 2 ≤ (K + 1) * (K + 2) := Nat.div_mul_le_self _ 2
      have : (((K + 1) * (K + 1 + 1) / 2 : ℕ) : ℝ) * 2 ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) := by
        exact_mod_cast this
      linarith only [this]
    have hK_big : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 100 ≤ K)
    rw [h1] at hK_gt
    nlinarith only [hK_gt, h2a, h2b, hhA46, hhB65, hA_pos, hB_pos, hK_big]
  -- Now split on whether `μ ≥ 1.035 * π * R²` (use pure-A strips) or `μ < 1.035 * π * R²` (use pure-B strips)!
  set Q : Set Vec2 := Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hQ_int := integrableOn_ballCount_sub_sq ω_run M R μ (le_of_lt hM_pos) (by linarith)
  set f : Vec2 → ℝ := fun x => ((ballCount (Sigma7Packing ω_run) x R : ℝ) - μ) ^ 2
  have hgap_sq : (2 / 10000) * R ^ 4 ≤ (5 / 1000 * Real.pi * R ^ 2) ^ 2 := by
    have h1 : (15 / 1000 : ℝ) * R ^ 2 ≤ (5 / 1000) * Real.pi * R ^ 2 := by
      nlinarith only [hpi3, sq_nonneg R]
    nlinarith only [h1, sq_nonneg R]
  -- Helper: given a family of disjoint horizontal strips `S_r = [-M, M] × [a_r, b_r] ⊆ Q` for `r ∈ [r0, K)`
  -- on which `f x ≥ c_val`, deduce `boxSpatialVar ≥ (1 / (2M)^2) * c_val * (2M) * ∑ (b_r - a_r)`!
  have hstrip_bound : ∀ (a b : ℕ → ℝ) (c_val : ℝ), 0 ≤ c_val →
      (∀ r ∈ Finset.Ico r0 K, a r ≤ b r ∧ 0 ≤ a r ∧ b r ≤ M) →
      (∀ r ∈ Finset.Ico r0 K, ∀ s ∈ Finset.Ico r0 K, r < s → b r < a s) →
      (∀ r ∈ Finset.Ico r0 K, ∀ x : Vec2, x ∈ Set.Icc (-M) M ×ˢ Set.Icc (a r) (b r) → c_val ≤ f x) →
      c_val * (∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M) ≤
        boxSpatialVar (Sigma7Packing ω_run) M R μ := by
    intro a b c_val hc0 hab hdisj hlow
    set E : Set Vec2 := ⋃ r ∈ Finset.Ico r0 K, (Set.Icc (-M) M ×ˢ Set.Icc (a r) (b r))
    have hE_sub : E ⊆ Q := by
      intro x hx
      simp only [E, Set.mem_iUnion, Set.mem_prod, Set.mem_Icc] at hx
      rcases hx with ⟨r, hr, hx1, hx2⟩
      have hrb := hab r hr
      exact ⟨hx1, ⟨by linarith only [hrb.2.1, hx2.1, hM_pos], by linarith only [hrb.2.2, hx2.2]⟩⟩
    have hE_meas : MeasurableSet E :=
      MeasurableSet.biUnion (Set.to_countable _) (fun _ _ => measurableSet_Icc.prod measurableSet_Icc)
    have hE_disj : Set.PairwiseDisjoint (Finset.Ico r0 K : Set ℕ)
        (fun r => Set.Icc (-M) M ×ˢ Set.Icc (a r) (b r)) := by
      intro r hr s hs hrs
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨x1, x2⟩ hxr hxs
      simp only [Set.mem_prod, Set.mem_Icc] at hxr hxs
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · linarith only [hdisj r hr s hs hlt, hxr.2.2, hxs.2.1]
      · linarith only [hdisj s hs r hr hgt, hxs.2.2, hxr.2.1]
    have hE_vol : volume E = ENNReal.ofReal ((2 * M) * ∑ r ∈ Finset.Ico r0 K, (b r - a r)) := by
      unfold E
      rw [measure_biUnion_finset hE_disj (fun _ _ => measurableSet_Icc.prod measurableSet_Icc)]
      have hterm : ∀ r ∈ Finset.Ico r0 K,
          volume (Set.Icc (-M) M ×ˢ Set.Icc (a r) (b r)) = ENNReal.ofReal ((2 * M) * (b r - a r)) := by
        intro r _
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        have h1 : M - -M = 2 * M := by ring
        rw [h1, ← ENNReal.ofReal_mul (by linarith only [hM_pos])]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun r hr =>
        mul_nonneg (by linarith only [hM_pos]) (by linarith only [(hab r hr).1])), Finset.mul_sum]
    have hint_ge : c_val * ((2 * M) * ∑ r ∈ Finset.Ico r0 K, (b r - a r)) ≤ ∫ x in Q, f x := by
      have h1 : ∫ x in E, f x ≤ ∫ x in Q, f x :=
        setIntegral_mono_set hQ_int (ae_of_all _ (fun x => sq_nonneg _)) (Eventually.of_forall hE_sub)
      have h2 : ∫ _x in E, c_val ≤ ∫ x in E, f x := by
        apply setIntegral_mono_on (integrableOn_const (by
          rw [hE_vol]; exact ENNReal.ofReal_lt_top.ne)) (hQ_int.mono_set hE_sub) hE_meas
        intro x hx
        simp only [E, Set.mem_iUnion] at hx
        rcases hx with ⟨r, hr, hxr⟩
        exact hlow r hr x hxr
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hE_vol,
          ENNReal.toReal_ofReal (mul_nonneg (by linarith)
            (Finset.sum_nonneg (fun r hr => by linarith [(hab r hr).1])))] at h2
      linarith
    unfold boxSpatialVar
    have h2M_pos : 0 < 2 * M := by linarith
    have hdiv : c_val * (∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M) =
        (1 / (2 * M) ^ 2) * (c_val * ((2 * M) * ∑ r ∈ Finset.Ico r0 K, (b r - a r))) := by
      field_simp [ne_of_gt h2M_pos]
    rw [hdiv]
    exact mul_le_mul_of_nonneg_left hint_ge (by positivity)
  -- Sum of `r` over `r ∈ Finset.Ico r0 K`: at least `K² / 3` (since `K ≥ 10 (r0 + 10)`)!
  have hsum_r_ge : (K : ℝ) ^ 2 / 3 ≤ ∑ r ∈ Finset.Ico r0 K, (r : ℝ) := by
    have h1 : ∀ N : ℕ, (∑ r ∈ Finset.range N, (r : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hsplit : ∑ r ∈ Finset.range K, (r : ℝ) =
        (∑ r ∈ Finset.range r0, (r : ℝ)) + ∑ r ∈ Finset.Ico r0 K, (r : ℝ) := by
      have hdisj : Disjoint (Finset.range r0) (Finset.Ico r0 K) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      have hunion : Finset.range r0 ∪ Finset.Ico r0 K = Finset.range K := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← Finset.sum_union hdisj, hunion]
    have hK_ge_r : (10 : ℝ) * ((r0 : ℝ) + 10) ≤ (K : ℝ) := by exact_mod_cast hK_ge
    rw [h1 K, h1 r0] at hsplit
    nlinarith
  have hsum_r_over_2M : (1 : ℝ) / 20 ≤ (∑ r ∈ Finset.Ico r0 K, (2 * (r : ℝ))) / (2 * M) := by
    have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 100 ≤ K)
    have h2 : ∑ r ∈ Finset.Ico r0 K, (2 * (r : ℝ)) = 2 * ∑ r ∈ Finset.Ico r0 K, (r : ℝ) := by
      rw [Finset.mul_sum]
    rw [h2, le_div_iff₀ (by linarith only [hM_pos])]
    nlinarith only [hsum_r_ge, hM_le_K, hK100]
  by_cases hμ : (1035 / 1000) * Real.pi * R ^ 2 ≤ μ
  · -- Case 1: Use pure-A interior strips `[Y_{r^2} + (R + 15), Y_{r^2 + r} - (R + 15)]`!
    let a : ℕ → ℝ := fun r => blockBaseY ω_run ((r * r : ℕ) : ℤ) + (R + 15)
    let b : ℕ → ℝ := fun r => blockBaseY ω_run ((r * r + r : ℕ) : ℤ) - (R + 15)
    have hlen : ∀ r ∈ Finset.Ico r0 K, 2 * (r : ℝ) ≤ b r - a r := by
      intro r hr
      simp only [Finset.mem_Ico] at hr
      have hr_ge : (r0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      have hre : b r - a r = (r : ℝ) * hA - 2 * (R + 15) := by
        dsimp only [a, b]; linarith only [hrunA_len r]
      rw [hre]
      have h1 : 2 * (R + 15) ≤ (r : ℝ) * hA / 2 := by nlinarith only [hr0_hA, hr_ge, hA_pos]
      nlinarith only [h1, hhA4, (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]
    have hge := hstrip_bound a b ((5 / 1000 * Real.pi * R ^ 2) ^ 2) (sq_nonneg _)
      (fun r hr => by
        have hl := hlen r hr
        simp only [Finset.mem_Ico] at hr
        have hY0 : 0 ≤ blockBaseY ω_run ((r * r : ℕ) : ℤ) := by
          have h := blockBaseY_add_nat_ge ω_run 0 (r * r)
          simp only [zero_add, blockBaseY_zero, sub_zero] at h
          linarith only [h, mul_nonneg (Nat.cast_nonneg (r * r)) (le_of_lt hA_pos)]
        have hYK : blockBaseY ω_run ((r * r + r : ℕ) : ℤ) ≤ blockBaseY ω_run ((K * K : ℕ) : ℤ) :=
          blockBaseY_mono ω_run (by exact_mod_cast (by nlinarith only [hr.2] : r * r + r ≤ K * K))
        exact ⟨by linarith only [hl, (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))],
               by dsimp only [a]; linarith only [hY0, hR],
               by dsimp only [b]; linarith only [hYK, hK_le, hR]⟩)
      (fun r _ s _ hrs => by
        dsimp only [a, b]
        have hle : blockBaseY ω_run ((r * r + r : ℕ) : ℤ) ≤ blockBaseY ω_run ((s * s : ℕ) : ℤ) :=
          blockBaseY_mono ω_run (by exact_mod_cast (by nlinarith only [hrs] : r * r + r ≤ s * s))
        linarith only [hle, hR])
      (fun r _ x hx => by
        simp only [Set.mem_prod, Set.mem_Icc] at hx
        have hpure : ∀ n : ℤ, blockBaseY ω_run n ≤ x.2 + R + 14 →
            x.2 - R - 14 ≤ blockBaseY ω_run (n + 1) → ω_run n = false := by
          intro n hn1 hn2
          have hn_lo : ((r * r : ℕ) : ℤ) ≤ n := by
            by_contra hlt; push Not at hlt
            have h1 : blockBaseY ω_run (n + 1) ≤ blockBaseY ω_run ((r * r : ℕ) : ℤ) :=
              blockBaseY_mono ω_run (by omega)
            have hax := hx.2.1; dsimp only [a] at hax
            linarith only [h1, hax, hn2]
          have hn_hi : n < ((r * r + r : ℕ) : ℤ) := by
            by_contra hge; push Not at hge
            have h1 : blockBaseY ω_run ((r * r + r : ℕ) : ℤ) ≤ blockBaseY ω_run n :=
              blockBaseY_mono ω_run hge
            have hbx := hx.2.2; dsimp only [b] at hbx
            linarith only [h1, hbx, hn1]
          have hn_eq : n = (n.toNat : ℤ) := by omega
          rw [hn_eq]
          exact ω_run_pure_A r n.toNat (by omega) (by omega)
        have hball := (ballCount_pure_region ω_run false x R (by linarith only [hR]) hpure).2
        have hdiff : (5 / 1000) * Real.pi * R ^ 2 ≤ μ - (ballCount (Sigma7Packing ω_run) x R : ℝ) := by
          linarith only [hball, hA_hi, hμ]
        have hpos : 0 ≤ (5 / 1000) * Real.pi * R ^ 2 := by positivity
        dsimp only [f]
        nlinarith only [hdiff, hpos])
    have hsum_ba : ∑ r ∈ Finset.Ico r0 K, (2 * (r : ℝ)) ≤ ∑ r ∈ Finset.Ico r0 K, (b r - a r) :=
      Finset.sum_le_sum hlen
    have hfrac : (1 : ℝ) / 20 ≤ (∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M) :=
      le_trans hsum_r_over_2M (div_le_div_of_nonneg_right hsum_ba (by linarith only [hM_pos]))
    have hmul : (1 : ℝ) / 100000 * R ^ 4 ≤
        (5 / 1000 * Real.pi * R ^ 2) ^ 2 * ((∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M)) := by
      have hsq0 : 0 ≤ (5 / 1000 * Real.pi * R ^ 2) ^ 2 := sq_nonneg _
      nlinarith only [hgap_sq, hfrac, hsq0]
    have hrew : (5 / 1000 * Real.pi * R ^ 2) ^ 2 * (∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M) =
        (5 / 1000 * Real.pi * R ^ 2) ^ 2 * ((∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M)) := by ring
    linarith only [hge, hmul, hrew]
  · -- Case 2: Use pure-B interior strips `[Y_{r^2 + r} + (R + 15), Y_{(r+1)^2} - (R + 15)]`!
    push Not at hμ
    let a : ℕ → ℝ := fun r => blockBaseY ω_run ((r * r + r : ℕ) : ℤ) + (R + 15)
    let b : ℕ → ℝ := fun r => blockBaseY ω_run (((r + 1) * (r + 1) : ℕ) : ℤ) - (R + 15)
    have hlen : ∀ r ∈ Finset.Ico r0 K, 2 * (r : ℝ) ≤ b r - a r := by
      intro r hr
      simp only [Finset.mem_Ico] at hr
      have hr_ge : (r0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      have hre : b r - a r = ((r + 1 : ℕ) : ℝ) * hB - 2 * (R + 15) := by
        dsimp only [a, b]; linarith only [hrunB_len r]
      rw [hre]; push_cast
      have h1 : 2 * (R + 15) ≤ (r : ℝ) * hA / 2 := by nlinarith only [hr0_hA, hr_ge, hA_pos]
      nlinarith only [h1, hA_lt_hB, hhA4, hB_pos, (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))]
    have hge := hstrip_bound a b ((5 / 1000 * Real.pi * R ^ 2) ^ 2) (sq_nonneg _)
      (fun r hr => by
        have hl := hlen r hr
        simp only [Finset.mem_Ico] at hr
        have hY0 : 0 ≤ blockBaseY ω_run ((r * r + r : ℕ) : ℤ) := by
          have h := blockBaseY_add_nat_ge ω_run 0 (r * r + r)
          simp only [zero_add, blockBaseY_zero, sub_zero] at h
          linarith only [h, mul_nonneg (Nat.cast_nonneg (r * r + r)) (le_of_lt hA_pos)]
        have hYK : blockBaseY ω_run (((r + 1) * (r + 1) : ℕ) : ℤ) ≤ blockBaseY ω_run ((K * K : ℕ) : ℤ) :=
          blockBaseY_mono ω_run (by exact_mod_cast (by nlinarith only [hr.2] : (r + 1) * (r + 1) ≤ K * K))
        exact ⟨by linarith only [hl, (Nat.cast_nonneg r : (0 : ℝ) ≤ (r : ℝ))],
               by dsimp only [a]; linarith only [hY0, hR],
               by dsimp only [b]; linarith only [hYK, hK_le, hR]⟩)
      (fun r _ s _ hrs => by
        dsimp only [a, b]
        have hle : blockBaseY ω_run (((r + 1) * (r + 1) : ℕ) : ℤ) ≤ blockBaseY ω_run ((s * s + s : ℕ) : ℤ) :=
          blockBaseY_mono ω_run (by exact_mod_cast (by nlinarith only [hrs] : (r + 1) * (r + 1) ≤ s * s + s))
        linarith only [hle, hR])
      (fun r _ x hx => by
        simp only [Set.mem_prod, Set.mem_Icc] at hx
        have hpure : ∀ n : ℤ, blockBaseY ω_run n ≤ x.2 + R + 14 →
            x.2 - R - 14 ≤ blockBaseY ω_run (n + 1) → ω_run n = true := by
          intro n hn1 hn2
          have hn_lo : ((r * r + r : ℕ) : ℤ) ≤ n := by
            by_contra hlt; push Not at hlt
            have h1 : blockBaseY ω_run (n + 1) ≤ blockBaseY ω_run ((r * r + r : ℕ) : ℤ) :=
              blockBaseY_mono ω_run (by omega)
            have hax := hx.2.1; dsimp only [a] at hax
            linarith only [h1, hax, hn2]
          have hn_hi : n < (((r + 1) * (r + 1) : ℕ) : ℤ) := by
            by_contra hge; push Not at hge
            have h1 : blockBaseY ω_run (((r + 1) * (r + 1) : ℕ) : ℤ) ≤ blockBaseY ω_run n :=
              blockBaseY_mono ω_run hge
            have hbx := hx.2.2; dsimp only [b] at hbx
            linarith only [h1, hbx, hn1]
          have hn_eq : n = (n.toNat : ℤ) := by omega
          rw [hn_eq]
          exact ω_run_pure_B r n.toNat (by omega) (by omega)
        have hball := (ballCount_pure_region ω_run true x R (by linarith only [hR]) hpure).1
        have hdiff : (5 / 1000) * Real.pi * R ^ 2 ≤ (ballCount (Sigma7Packing ω_run) x R : ℝ) - μ := by
          linarith only [hball, hB_lo, hμ]
        have hpos : 0 ≤ (5 / 1000) * Real.pi * R ^ 2 := by positivity
        dsimp only [f]
        nlinarith only [hdiff, hpos])
    have hsum_ba : ∑ r ∈ Finset.Ico r0 K, (2 * (r : ℝ)) ≤ ∑ r ∈ Finset.Ico r0 K, (b r - a r) :=
      Finset.sum_le_sum hlen
    have hfrac : (1 : ℝ) / 20 ≤ (∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M) :=
      le_trans hsum_r_over_2M (div_le_div_of_nonneg_right hsum_ba (by linarith only [hM_pos]))
    have hmul : (1 : ℝ) / 100000 * R ^ 4 ≤
        (5 / 1000 * Real.pi * R ^ 2) ^ 2 * ((∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M)) := by
      have hsq0 : 0 ≤ (5 / 1000 * Real.pi * R ^ 2) ^ 2 := sq_nonneg _
      nlinarith only [hgap_sq, hfrac, hsq0]
    have hrew : (5 / 1000 * Real.pi * R ^ 2) ^ 2 * (∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M) =
        (5 / 1000 * Real.pi * R ^ 2) ^ 2 * ((∑ r ∈ Finset.Ico r0 K, (b r - a r)) / (2 * M)) := by ring
    linarith only [hge, hmul, hrew]

/-- **Explicit deterministic non-hyperuniformity**: `Sigma7Packing ω_run` is NOT hyperuniform
(for ANY candidate mean function `μ : ℝ → ℝ`). -/
theorem omega_run_not_hyperuniform : ¬ IsHyperuniformDeterministic (Sigma7Packing ω_run) := by
  rintro ⟨μ, hμ⟩
  obtain ⟨R₀, hR₀⟩ := hμ 1 zero_lt_one
  set R : ℝ := max 4000 (max R₀ 1000)
  have hR4 : 4000 ≤ R := le_max_left _ _
  have hRR0 : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨M₀, hM₀⟩ := omega_run_variance_lower_bound R hR4 (μ R)
  obtain ⟨M, hM, hle⟩ := hR₀ R hRR0 M₀
  have hge := hM₀ M hM
  have hR2 : (4000 : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith only [hR4]
  have hR4_big : 1 * R ^ 2 < (1 : ℝ) / 100000 * R ^ 4 := by
    have : R ^ 4 = R ^ 2 * R ^ 2 := by ring
    rw [this]; nlinarith only [hR2]
  linarith only [hle, hge, hR4_big]

/-- Well-defined centered-box number density of `Sigma7Packing ω_run`:
`ρ̄ = 30 / (L (h_A + h_B)) = 30 / (√3 (11 + 4√2)) ≈ 1.0398`. -/
noncomputable def rhoBarRun : ℝ := 30 / (L * (hA + hB))

/-- `Sigma7Packing ω_run` has a well-defined finite centered-box number density `rhoBarRun`
over centered squares `[-M, M]²` as `M → ∞`. -/
theorem omega_run_has_uniform_density :
    Filter.Tendsto
      (fun M : ℝ => ((Sigma7Packing ω_run ∩ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)).ncard : ℝ) / (2 * M) ^ 2)
      Filter.atTop (nhds rhoBarRun) := by
  -- Use symmetry `ω_run (-n) = ω_run n`, `blockBaseY_ω_run_sq`, and `sitePos_y_in_block`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hhA4 : 4 < hA := hA_gt_four
  have hhA46 : hA < 46 / 10 := hA_lt_46
  have hhB6 : 6 < hB := hB_gt_six
  have hhB65 : hB < 65 / 10 := hB_lt_65
  have hL2 : 2 < L := by unfold L; linarith [s7_bounds.1]
  have hL3 : L < 3 := by unfold L; linarith [s7_bounds.2]
  -- Exact site count per horizontal period in blocks `0 ≤ n < K²`: `12 * (K(K-1)/2) + 18 * (K(K+1)/2) = 15 K² + 3 K`!
  have hsites_sq : ∀ K : ℕ,
      (∑ n ∈ Finset.range (K * K), (2 * blockH (ω_run (n : ℤ)) : ℕ)) = 15 * (K * K) + 3 * K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hsplit : ∑ n ∈ Finset.range ((K + 1) * (K + 1)), (2 * blockH (ω_run (n : ℤ)) : ℕ) =
          (∑ n ∈ Finset.range (K * K), (2 * blockH (ω_run (n : ℤ)) : ℕ)) +
          12 * K + 18 * (K + 1) := by
        have hA : ∀ j : ℕ, j ≤ K →
            ∑ n ∈ Finset.range (K * K + j), (2 * blockH (ω_run (n : ℤ)) : ℕ) =
            (∑ n ∈ Finset.range (K * K), (2 * blockH (ω_run (n : ℤ)) : ℕ)) + 12 * j := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hj
            rw [show K * K + (j + 1) = (K * K + j) + 1 by omega, Finset.sum_range_succ,
                ω_run_pure_A K (K * K + j) (by omega) (by omega), ihj (by omega)]
            simp [blockH]; omega
        have hB : ∀ j : ℕ, j ≤ K + 1 →
            ∑ n ∈ Finset.range (K * K + K + j), (2 * blockH (ω_run (n : ℤ)) : ℕ) =
            (∑ n ∈ Finset.range (K * K + K), (2 * blockH (ω_run (n : ℤ)) : ℕ)) + 18 * j := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hj
            rw [show K * K + K + (j + 1) = (K * K + K + j) + 1 by omega, Finset.sum_range_succ,
                ω_run_pure_B K (K * K + K + j) (by omega) (by nlinarith), ihj (by omega)]
            simp [blockH]; omega
        rw [show (K + 1) * (K + 1) = K * K + K + (K + 1) by ring, hB (K + 1) le_rfl, hA K le_rfl]
      rw [hsplit, ih]; ring
  -- Mirror symmetry of `blockBaseY ω_run` for negative indices:
  -- `blockBaseY ω_run (-(n : ℤ)) = -(blockBaseY ω_run (n + 1) - hB)`!
  have hnegY : ∀ N : ℕ,
      blockBaseY ω_run (-(N : ℤ)) = -(blockBaseY ω_run ((N + 1 : ℕ) : ℤ) - hB) := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_add, Nat.cast_one, blockBaseY_zero]
      have h1 : blockBaseY ω_run 1 = blockBaseY ω_run 0 + blockHeight (ω_run 0) := blockBaseY_succ ω_run 0
      have h0 : ω_run 0 = true := by decide
      rw [h1, blockBaseY_zero, zero_add, h0]; change 0 = -(hB - hB); ring
    | succ N ih =>
      have h1 : -((N + 1 : ℕ) : ℤ) = -(N : ℤ) - 1 := by push_cast; ring
      rw [h1, blockBaseY_pred, ih]
      have hω : ω_run (-(N : ℤ) - 1) = ω_run ((N + 1 : ℕ) : ℤ) := by
        unfold ω_run
        have habs1 : (-(N : ℤ) - 1).natAbs = N + 1 := by omega
        have habs2 : ((N + 1 : ℕ) : ℤ).natAbs = N + 1 := by omega
        rw [habs1, habs2]
      rw [hω]
      have hsucc : blockBaseY ω_run ((N + 2 : ℕ) : ℤ) =
          blockBaseY ω_run ((N + 1 : ℕ) : ℤ) + blockHeight (ω_run ((N + 1 : ℕ) : ℤ)) := by
        have hc : ((N + 2 : ℕ) : ℤ) = ((N + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [hc, blockBaseY_succ]
      rw [show N + 1 + 1 = N + 2 by omega, hsucc]; ring
  -- Exact site count per period in blocks `[-K², K²)` (using `ω_run (-n) = ω_run n`):
  have hsites_symm : ∀ K : ℕ, 1 ≤ K →
      (∑ n ∈ Finset.Ico (-(K * K : ℤ)) ((K * K : ℤ)), (2 * blockH (ω_run n) : ℕ)) =
      30 * (K * K) + 6 * K - 18 + 2 * blockH (ω_run ((K * K : ℕ) : ℤ)) := by
    intro K hK
    have hsplit : Finset.Ico (-(K * K : ℤ)) ((K * K : ℤ)) =
        Finset.Ico (-(K * K : ℤ)) 0 ∪ Finset.Ico 0 (K * K : ℤ) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico (-(K * K : ℤ)) 0) (Finset.Ico 0 (K * K : ℤ)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpos_sum : ∑ n ∈ Finset.Ico (0 : ℤ) (K * K : ℤ), (2 * blockH (ω_run n) : ℕ) =
        15 * (K * K) + 3 * K := by
      have hb : ∑ n ∈ Finset.Ico (0 : ℤ) (K * K : ℤ), (2 * blockH (ω_run n) : ℕ) =
          ∑ n ∈ Finset.range (K * K), (2 * blockH (ω_run (n : ℤ)) : ℕ) := by
        refine Finset.sum_bij (fun n _ => n.toNat) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ico] at hn; simp only [Finset.mem_range]; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro y hy; simp only [Finset.mem_range] at hy
          exact ⟨(y : ℤ), by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro n hn; simp only [Finset.mem_Ico] at hn
          have : (n.toNat : ℤ) = n := by omega
          rw [this]
      rw [hb, hsites_sq K]
    have hneg_sum : ∑ n ∈ Finset.Ico (-(K * K : ℤ)) 0, (2 * blockH (ω_run n) : ℕ) =
        ∑ n ∈ Finset.Ico (1 : ℤ) ((K * K : ℤ) + 1), (2 * blockH (ω_run n) : ℕ) := by
      refine Finset.sum_bij (fun n _ => -n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro y hy; simp only [Finset.mem_Ico] at hy
        exact ⟨-y, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro n _; unfold ω_run; simp [Int.natAbs_neg]
    have hneg_val : ∑ n ∈ Finset.Ico (1 : ℤ) ((K * K : ℤ) + 1), (2 * blockH (ω_run n) : ℕ) + 18 =
        15 * (K * K) + 3 * K + 2 * blockH (ω_run ((K * K : ℕ) : ℤ)) := by
      have h1 : insert (0 : ℤ) (Finset.Ico (1 : ℤ) ((K * K : ℤ) + 1)) =
          Finset.Ico (0 : ℤ) ((K * K : ℤ) + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have h2 : insert ((K * K : ℤ)) (Finset.Ico (0 : ℤ) (K * K : ℤ)) =
          Finset.Ico (0 : ℤ) ((K * K : ℤ) + 1) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hs1 := Finset.sum_insert (f := fun n => 2 * blockH (ω_run n)) (a := (0 : ℤ))
        (s := Finset.Ico (1 : ℤ) ((K * K : ℤ) + 1)) (by simp)
      have hs2 := Finset.sum_insert (f := fun n => 2 * blockH (ω_run n)) (a := (K * K : ℤ))
        (s := Finset.Ico (0 : ℤ) (K * K : ℤ)) (by simp)
      rw [h1] at hs1; rw [h2] at hs2
      have h0 : 2 * blockH (ω_run 0) = 18 := by decide
      rw [h0] at hs1
      have hcast : ((K * K : ℕ) : ℤ) = (K * K : ℤ) := by push_cast; ring
      rw [hcast]
      rw [hpos_sum] at hs2
      omega
    have hKK : 1 ≤ K * K := Nat.mul_le_mul hK hK
    rw [hpos_sum, hneg_sum]; omega
  -- Choose `M₀` large enough (`K ≥ max 100 (10000 / ε)`)!
  obtain ⟨Kmin, hKmin⟩ := exists_nat_gt (max 100 (10000 / ε))
  set M₀ : ℝ := blockBaseY ω_run (((Kmin + 2) * (Kmin + 2) : ℕ) : ℤ) + 21
  refine ⟨M₀, fun M hM => ?_⟩
  have hM_pos : 20 < M := by
    have h0 : 0 ≤ blockBaseY ω_run (((Kmin + 2) * (Kmin + 2) : ℕ) : ℤ) := by
      have h := blockBaseY_add_nat_ge ω_run 0 ((Kmin + 2) * (Kmin + 2))
      simp only [zero_add, blockBaseY_zero, sub_zero] at h
      linarith only [h, mul_nonneg (Nat.cast_nonneg ((Kmin + 2) * (Kmin + 2))) (le_of_lt hA_pos)]
    have hM' : blockBaseY ω_run (((Kmin + 2) * (Kmin + 2) : ℕ) : ℤ) + 21 ≤ M := hM
    linarith only [h0, hM']
  -- Find `K ≥ Kmin + 2` with `Y_{K²} ≤ M < Y_{(K+1)²}`
  have hK_ex : ∃ K : ℕ, Kmin + 2 ≤ K ∧ blockBaseY ω_run ((K * K : ℕ) : ℤ) ≤ M ∧
      M < blockBaseY ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) := by
    have hup : ∃ N : ℕ, M < blockBaseY ω_run ((N * N : ℕ) : ℤ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (M / hA + 1)
      refine ⟨N, ?_⟩
      have h1 := blockBaseY_add_nat_ge ω_run 0 (N * N)
      simp only [zero_add, blockBaseY_zero, sub_zero] at h1
      have h2 : M < (N : ℝ) * hA := (div_lt_iff₀ hA_pos).mp (by linarith only [hN])
      have h3 : (N : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self N
      nlinarith only [h1, h2, h3, hA_pos]
    rcases hup with ⟨N, hN⟩
    have hK0_le : blockBaseY ω_run (((Kmin + 2) * (Kmin + 2) : ℕ) : ℤ) ≤ M := by unfold M₀ at hM; linarith only [hM]
    have hK0_lt_N : Kmin + 2 < N := by
      by_contra hge; push Not at hge
      have hle : blockBaseY ω_run ((N * N : ℕ) : ℤ) ≤ blockBaseY ω_run (((Kmin + 2) * (Kmin + 2) : ℕ) : ℤ) :=
        blockBaseY_mono ω_run (by exact_mod_cast Nat.mul_le_mul hge hge)
      linarith only [hK0_le, hle, hN]
    have hstep : ∀ d a : ℕ, Kmin + 2 ≤ a →
        blockBaseY ω_run ((a * a : ℕ) : ℤ) ≤ M →
        M < blockBaseY ω_run (((a + d) * (a + d) : ℕ) : ℤ) →
        ∃ K : ℕ, Kmin + 2 ≤ K ∧ blockBaseY ω_run ((K * K : ℕ) : ℤ) ≤ M ∧
          M < blockBaseY ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) := by
      intro d
      induction d with
      | zero => intro a _ h1 h2; rw [Nat.add_zero] at h2; linarith only [h1, h2]
      | succ d ih =>
        intro a ha h1 h2
        by_cases hm : M < blockBaseY ω_run (((a + 1) * (a + 1) : ℕ) : ℤ)
        · exact ⟨a, ha, h1, hm⟩
        · have hm' := not_lt.mp hm
          have h2' : M < blockBaseY ω_run ((((a + 1) + d) * ((a + 1) + d) : ℕ) : ℤ) := by
            convert h2 using 3; ring
          exact ih (a + 1) (by omega) hm' h2'
    exact hstep (N - (Kmin + 2)) (Kmin + 2) le_rfl hK0_le (by rwa [Nat.add_sub_cancel' (le_of_lt hK0_lt_N)])
  rcases hK_ex with ⟨K, hK_ge, hK_le, hK_gt⟩
  -- Compare `M` to `(K² / 2) * (hA + hB)`!
  have hY_sq_bounds : ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) ^ 2 / 2 - (t : ℝ)) * (hA + hB) ≤ blockBaseY ω_run ((t * t : ℕ) : ℤ) ∧
      blockBaseY ω_run ((t * t : ℕ) : ℤ) ≤ ((t : ℝ) ^ 2 / 2 + (t : ℝ)) * (hA + hB) := by
    intro t ht
    rw [blockBaseY_ω_run_sq t]
    have h2a : 2 ∣ t * (t - 1) := two_dvd_mul_pred t
    have h2b : 2 ∣ t * (t + 1) := two_dvd_mul_succ t
    have hr1 : ((t * (t - 1) / 2 : ℕ) : ℝ) = ((t : ℝ) ^ 2 - (t : ℝ)) / 2 := by
      have hmul : (t * (t - 1) / 2) * 2 = t * (t - 1) := Nat.div_mul_cancel h2a
      have hcast : ((t * (t - 1) / 2 : ℕ) : ℝ) * 2 = (t : ℝ) * ((t : ℝ) - 1) := by
        have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht]; norm_num
        rw [← hsub]; exact_mod_cast hmul
      linarith only [hcast]
    have hr2 : ((t * (t + 1) / 2 : ℕ) : ℝ) = ((t : ℝ) ^ 2 + (t : ℝ)) / 2 := by
      have hmul : (t * (t + 1) / 2) * 2 = t * (t + 1) := Nat.div_mul_cancel h2b
      have hcast : ((t * (t + 1) / 2 : ℕ) : ℝ) * 2 = (t : ℝ) * ((t : ℝ) + 1) := by
        exact_mod_cast hmul
      linarith only [hcast]
    rw [hr1, hr2]; constructor <;> nlinarith only [hA_pos, hB_pos, (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ))]
  have hM_lo : ((K : ℝ) ^ 2 / 2 - (K : ℝ)) * (hA + hB) ≤ M :=
    le_trans (hY_sq_bounds K (by omega)).1 hK_le
  have hM_hi : M ≤ (((K : ℝ) + 1) ^ 2 / 2 + ((K : ℝ) + 1)) * (hA + hB) :=
    le_of_lt (lt_of_lt_of_le hK_gt (by simpa using (hY_sq_bounds (K + 1) (by omega)).2))
  set N_in : ℕ := (K - 1) * (K - 1)
  set N_out : ℕ := (K + 2) * (K + 2)
  set m_in_lo : ℤ := ⌈(-M + 15) / L⌉
  set m_in_hi : ℤ := ⌊(M - 15) / L⌋
  set m_out_lo : ℤ := ⌊(-M - 15) / L⌋
  set m_out_hi : ℤ := ⌈(M + 15) / L⌉ + 1
  have hK100 : 100 ≤ K := by
    have h1 : (100 : ℝ) < (Kmin : ℝ) := lt_of_le_of_lt (le_max_left _ _) hKmin
    have h2 : 100 ≤ Kmin := by exact_mod_cast le_of_lt h1
    omega
  have hY_in_hi : blockBaseY ω_run (N_in : ℤ) ≤ M := by
    have hle : (K - 1) * (K - 1) ≤ K * K := Nat.mul_le_mul (Nat.sub_le K 1) (Nat.sub_le K 1)
    have h1 : blockBaseY ω_run (N_in : ℤ) ≤ blockBaseY ω_run ((K * K : ℕ) : ℤ) :=
      blockBaseY_mono ω_run (by exact_mod_cast hle)
    linarith only [h1, hK_le]
  have hY_in_lo : -M ≤ blockBaseY ω_run (-(N_in : ℤ)) := by
    rw [hnegY N_in]
    have hle : (K - 1) * (K - 1) + 1 ≤ K * K := by
      cases K with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; nlinarith only [hK100]
    have h1 : blockBaseY ω_run ((N_in + 1 : ℕ) : ℤ) ≤ blockBaseY ω_run ((K * K : ℕ) : ℤ) :=
      blockBaseY_mono ω_run (by exact_mod_cast hle)
    linarith only [h1, hK_le, hB_pos]
  have hY_out_hi : M < blockBaseY ω_run (N_out : ℤ) := by
    have hle : (K + 1) * (K + 1) ≤ (K + 2) * (K + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h1 : blockBaseY ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) ≤ blockBaseY ω_run (N_out : ℤ) :=
      blockBaseY_mono ω_run (by exact_mod_cast hle)
    linarith only [h1, hK_gt]
  have hY_out_lo : blockBaseY ω_run (-(N_out : ℤ) + 1) < -M := by
    have hNout1 : 1 ≤ N_out := Nat.mul_pos (by omega) (by omega)
    have hcast : -(N_out : ℤ) + 1 = -((N_out - 1 : ℕ) : ℤ) := by omega
    rw [hcast, hnegY (N_out - 1)]
    have hsub : N_out - 1 + 1 = N_out := by omega
    rw [hsub]
    have hgap : blockBaseY ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) + hB < blockBaseY ω_run (N_out : ℤ) := by
      have h1 := blockBaseY_add_nat_ge ω_run (((K + 1) * (K + 1) : ℕ) : ℤ) (N_out - (K + 1) * (K + 1))
      have hdiff_eq : N_out = (K + 1) * (K + 1) + (2 * K + 3) := by unfold N_out; ring
      have h2 : (((K + 1) * (K + 1) : ℕ) : ℤ) + ↑(N_out - (K + 1) * (K + 1)) = (N_out : ℤ) := by omega
      rw [h2] at h1
      have h3 : (3 : ℝ) ≤ ((N_out - (K + 1) * (K + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 ≤ N_out - (K + 1) * (K + 1))
      nlinarith only [h1, h3, hhA4, hhB65]
    linarith only [hgap, hK_gt]
  -- Construct exact Finsets `S_in` and `S_out` of `Site ω_run`!
  classical
  let makeBox : ℤ → ℤ → ℤ → ℤ → Finset (Site ω_run) := fun a b c d =>
    (Finset.Ico a b ×ˢ Finset.Ico c d).biUnion (fun p => (blockCellSites ω_run p.1 p.2).toFinset)
  have hcard_box : ∀ a b c d : ℤ,
      (makeBox a b c d).card =
      ((Finset.Ico c d).card) * (∑ n ∈ Finset.Ico a b, (2 * blockH (ω_run n) : ℕ)) := by
    intro a b c d
    unfold makeBox
    rw [Finset.card_biUnion]
    · rw [Finset.sum_product]
      have hcell : ∀ n m : ℤ, (blockCellSites ω_run n m).toFinset.card = 2 * blockH (ω_run n) := by
        intro n m
        have hnd : (blockCellSites ω_run n m).Nodup := by
          unfold blockCellSites
          rw [List.nodup_append]
          refine ⟨(List.nodup_finRange _).map (fun x y h => Fin.ext (by simp at h; exact h)),
                  (List.nodup_finRange _).map (fun x y h => Fin.ext (by simp at h; exact h)), ?_⟩
          intro u hu v hv huv
          simp only [List.mem_map] at hu hv
          rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
          have := congrArg Site.isD huv; simp at this
        rw [List.toFinset_card_of_nodup hnd]; unfold blockCellSites; simp; ring
      have h1 : ∀ n ∈ Finset.Ico a b,
          ∑ m ∈ Finset.Ico c d, (blockCellSites ω_run n m).toFinset.card =
          (Finset.Ico c d).card * (2 * blockH (ω_run n)) := by
        intro n _
        rw [Finset.sum_congr rfl (fun m _ => hcell n m), Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    · intro p _ q _ hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hip hiq
      simp only [List.mem_toFinset] at hip hiq
      unfold blockCellSites at hip hiq
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hip hiq
      have h1 : i.blk = p.1 ∧ i.horz = p.2 := by rcases hip with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have h2 : i.blk = q.1 ∧ i.horz = q.2 := by rcases hiq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hmem_box : ∀ a b c d : ℤ, ∀ i : Site ω_run,
      i ∈ makeBox a b c d ↔ a ≤ i.blk ∧ i.blk < b ∧ c ≤ i.horz ∧ i.horz < d := by
    intro a b c d i
    unfold makeBox blockCellSites
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, List.mem_toFinset,
      List.mem_append, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨⟨n, m⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      rcases i with ⟨n, isD, k, hk, m⟩
      refine ⟨(n, m), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
      cases isD
      · left; exact ⟨⟨k, hk⟩, rfl⟩
      · right; exact ⟨⟨k, hk⟩, rfl⟩
  have hx_near : ∀ i : Site ω_run, |(sitePos ω_run i).1 - (i.horz : ℝ) * L| ≤ 14 :=
    sitePos_x_sub_horz_L_le ω_run
  set S_in := makeBox (-(N_in : ℤ)) (N_in : ℤ) m_in_lo m_in_hi
  set S_out := makeBox (-(N_out : ℤ)) (N_out : ℤ) m_out_lo m_out_hi
  set Target : Set Vec2 := Sigma7Packing ω_run ∩ (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)
  have hsub_in : sitePos ω_run '' (S_in : Set (Site ω_run)) ⊆ Target := by
    rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.mem_coe, S_in, hmem_box] at hi
    refine ⟨⟨i, rfl⟩, ?_, ?_⟩
    · have h1 := abs_le.mp (hx_near i)
      have hlo : (-M + 15) / L ≤ (m_in_lo : ℝ) := Int.le_ceil _
      have hhi : (m_in_hi : ℝ) ≤ (M - 15) / L := Int.floor_le _
      have hlo' : -M + 15 ≤ (m_in_lo : ℝ) * L := (div_le_iff₀ L_pos).mp hlo
      have hhi' : (m_in_hi : ℝ) * L ≤ M - 15 := (le_div_iff₀ L_pos).mp hhi
      have hi_lo : (m_in_lo : ℝ) ≤ (i.horz : ℝ) := by exact_mod_cast hi.2.2.1
      have hi_hi : (i.horz : ℝ) ≤ (m_in_hi : ℝ) := by exact_mod_cast le_of_lt hi.2.2.2
      exact ⟨by nlinarith only [h1.1, hlo', hi_lo, L_pos], by nlinarith only [h1.2, hhi', hi_hi, L_pos]⟩
    · have hy := sitePos_y_in_block ω_run i
      have h1 : blockBaseY ω_run (-(N_in : ℤ)) ≤ blockBaseY ω_run i.blk :=
        blockBaseY_mono ω_run hi.1
      have h2 : blockBaseY ω_run (i.blk + 1) ≤ blockBaseY ω_run (N_in : ℤ) :=
        blockBaseY_mono ω_run (by omega)
      exact ⟨by linarith only [hY_in_lo, h1, hy.1], by linarith only [hy.2, h2, hY_in_hi]⟩
  have hsub_out : Target ⊆ sitePos ω_run '' (S_out : Set (Site ω_run)) := by
    rintro p ⟨⟨i, rfl⟩, hx, hy⟩
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_coe, S_out, hmem_box]
    have hyi := sitePos_y_in_block ω_run i
    have hxi := abs_le.mp (hx_near i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have h1 : blockBaseY ω_run (i.blk + 1) ≤ blockBaseY ω_run (-(N_out : ℤ) + 1) :=
        blockBaseY_mono ω_run (by omega)
      linarith only [hy.1, hyi.2, h1, hY_out_lo]
    · by_contra hge; push Not at hge
      have h1 : blockBaseY ω_run (N_out : ℤ) ≤ blockBaseY ω_run i.blk :=
        blockBaseY_mono ω_run hge
      linarith only [hy.2, hyi.1, h1, hY_out_hi]
    · have h1 : (m_out_lo : ℝ) ≤ (-M - 15) / L := Int.floor_le _
      have h2 : (m_out_lo : ℝ) * L ≤ -M - 15 := (le_div_iff₀ L_pos).mp h1
      by_contra hlt; push Not at hlt
      have hle : (i.horz : ℝ) ≤ (m_out_lo : ℝ) := by exact_mod_cast le_of_lt hlt
      nlinarith only [hx.1, hxi.2, h2, hle, L_pos]
    · have h1 : (M + 15) / L ≤ (⌈(M + 15) / L⌉ : ℝ) := Int.le_ceil _
      have h2 : M + 15 ≤ (⌈(M + 15) / L⌉ : ℝ) * L := (div_le_iff₀ L_pos).mp h1
      by_contra hge; push Not at hge
      have hle : (⌈(M + 15) / L⌉ : ℝ) + 1 ≤ (i.horz : ℝ) := by exact_mod_cast hge
      nlinarith only [hx.2, hxi.1, h2, hle, L_pos]
  have hT_fin : Target.Finite :=
    (Set.Finite.image (sitePos ω_run) (Finset.finite_toSet S_out)).subset hsub_out
  have hnc_lo : (S_in.card : ℝ) ≤ (Target.ncard : ℝ) := by
    have h := Set.ncard_le_ncard hsub_in hT_fin
    rw [Set.ncard_image_of_injective _ (sitePos_injective ω_run), Set.ncard_coe_finset] at h
    exact_mod_cast h
  have hnc_hi : (Target.ncard : ℝ) ≤ (S_out.card : ℝ) := by
    have h := Set.ncard_le_ncard hsub_out (Set.Finite.image _ (Finset.finite_toSet S_out))
    rw [Set.ncard_image_of_injective _ (sitePos_injective ω_run), Set.ncard_coe_finset] at h
    exact_mod_cast h
  -- Evaluate `S_in.card` and `S_out.card` asymptotically!
  have hSin_eq : (S_in.card : ℝ) =
      (((m_in_hi - m_in_lo).toNat : ℕ) : ℝ) *
      ((30 * ((K - 1) * (K - 1)) + 6 * (K - 1) - 18 + 2 * blockH (ω_run ((N_in : ℕ) : ℤ)) : ℕ) : ℝ) := by
    have h := hcard_box (-(N_in : ℤ)) (N_in : ℤ) m_in_lo m_in_hi
    rw [Int.card_Ico] at h
    have hs := hsites_symm (K - 1) (by omega)
    have hcastN : (N_in : ℤ) = (((K - 1 : ℕ) : ℤ) * ((K - 1 : ℕ) : ℤ)) := by
      unfold N_in; push_cast; ring
    have hcard : S_in.card = (m_in_hi - m_in_lo).toNat *
        (30 * ((K - 1) * (K - 1)) + 6 * (K - 1) - 18 + 2 * blockH (ω_run ((N_in : ℕ) : ℤ))) := by
      change (makeBox (-(N_in : ℤ)) (N_in : ℤ) m_in_lo m_in_hi).card = _
      rw [h, hcastN, hs]
      rfl
    rw [hcard]; push_cast; rfl
  have hSout_eq : (S_out.card : ℝ) =
      (((m_out_hi - m_out_lo).toNat : ℕ) : ℝ) *
      ((30 * ((K + 2) * (K + 2)) + 6 * (K + 2) - 18 + 2 * blockH (ω_run ((N_out : ℕ) : ℤ)) : ℕ) : ℝ) := by
    have h := hcard_box (-(N_out : ℤ)) (N_out : ℤ) m_out_lo m_out_hi
    rw [Int.card_Ico] at h
    have hs := hsites_symm (K + 2) (by omega)
    have hcastN : (N_out : ℤ) = (((K + 2 : ℕ) : ℤ) * ((K + 2 : ℕ) : ℤ)) := by
      unfold N_out; push_cast; ring
    have hcard : S_out.card = (m_out_hi - m_out_lo).toNat *
        (30 * ((K + 2) * (K + 2)) + 6 * (K + 2) - 18 + 2 * blockH (ω_run ((N_out : ℕ) : ℤ))) := by
      change (makeBox (-(N_out : ℤ)) (N_out : ℤ) m_out_lo m_out_hi).card = _
      rw [h, hcastN, hs]
      rfl
    rw [hcard]; push_cast; rfl
  -- Bound horizontal lengths `(m_in_hi - m_in_lo)` and `(m_out_hi - m_out_lo)`
  have hm_in_ge : (2 * M - 36) / L ≤ (((m_in_hi - m_in_lo).toNat : ℕ) : ℝ) := by
    have h1 : (m_in_lo : ℝ) < (-M + 15) / L + 1 := Int.ceil_lt_add_one _
    have h2 : (M - 15) / L - 1 < (m_in_hi : ℝ) := Int.sub_one_lt_floor _
    have h3 : (2 * M - 36) / L ≤ (m_in_hi : ℝ) - (m_in_lo : ℝ) := by
      have : (2 * M - 36) / L = (M - 15) / L - (-M + 15) / L - 6 / L := by ring
      have : 2 < 6 / L := by rw [lt_div_iff₀ L_pos]; linarith
      linarith
    have hpos : 0 ≤ m_in_hi - m_in_lo := by
      have : (0 : ℝ) < (m_in_hi : ℝ) - (m_in_lo : ℝ) := by
        have : 0 < (2 * M - 36) / L := div_pos (by linarith) L_pos
        linarith
      have : (0 : ℝ) < ((m_in_hi - m_in_lo : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast le_of_lt this
    have hcast : (((m_in_hi - m_in_lo).toNat : ℕ) : ℝ) = (m_in_hi : ℝ) - (m_in_lo : ℝ) := by
      have : ((m_in_hi - m_in_lo).toNat : ℤ) = m_in_hi - m_in_lo := Int.toNat_of_nonneg hpos
      have : (((m_in_hi - m_in_lo).toNat : ℕ) : ℝ) = ((m_in_hi - m_in_lo : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    linarith
  have hm_out_le : (((m_out_hi - m_out_lo).toNat : ℕ) : ℝ) ≤ (2 * M + 42) / L := by
    have h1 : (-M - 15) / L - 1 < (m_out_lo : ℝ) := Int.sub_one_lt_floor _
    have h2 : (⌈(M + 15) / L⌉ : ℝ) < (M + 15) / L + 1 := Int.ceil_lt_add_one _
    have h3 : (m_out_hi : ℝ) - (m_out_lo : ℝ) ≤ (2 * M + 42) / L := by
      have hmhi : (m_out_hi : ℝ) = (⌈(M + 15) / L⌉ : ℝ) + 1 := by unfold m_out_hi; push_cast; ring
      have : (2 * M + 42) / L = (M + 15) / L - (-M - 15) / L + 12 / L := by ring
      have : 3 < 12 / L := by rw [lt_div_iff₀ L_pos]; linarith
      linarith
    have hpos : 0 ≤ m_out_hi - m_out_lo := by
      have : (0 : ℝ) < (m_out_hi : ℝ) - (m_out_lo : ℝ) := by
        have hlo : (m_out_lo : ℝ) ≤ (-M - 15) / L := Int.floor_le _
        have hhi : (M + 15) / L ≤ (⌈(M + 15) / L⌉ : ℝ) := Int.le_ceil _
        have hmhi : (m_out_hi : ℝ) = (⌈(M + 15) / L⌉ : ℝ) + 1 := by unfold m_out_hi; push_cast; ring
        have hcomb : (M + 15) / L - (-M - 15) / L = (2 * M + 30) / L := by ring
        have hpos' : 0 < (2 * M + 30) / L := div_pos (by linarith only [hM_pos]) L_pos
        linarith only [hlo, hhi, hmhi, hcomb, hpos']
      have : (0 : ℝ) < ((m_out_hi - m_out_lo : ℤ) : ℝ) := by push_cast; linarith only [this]
      exact_mod_cast le_of_lt this
    have hcast : (((m_out_hi - m_out_lo).toNat : ℕ) : ℝ) = (m_out_hi : ℝ) - (m_out_lo : ℝ) := by
      have : ((m_out_hi - m_out_lo).toNat : ℤ) = m_out_hi - m_out_lo := Int.toNat_of_nonneg hpos
      have : (((m_out_hi - m_out_lo).toNat : ℕ) : ℝ) = ((m_out_hi - m_out_lo : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    linarith
  -- Final algebraic squeeze: both `S_in.card / (2M)²` and `S_out.card / (2M)²` lie within `ε` of `rhoBarRun`!
  have hK_eps : 10000 / ε < (K : ℝ) := by
    have h1 : 10000 / ε < (Kmin : ℝ) := lt_of_le_of_lt (le_max_right _ _) hKmin
    have h2 : (Kmin : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Kmin ≤ K)
    linarith
  have hK_real : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
  have hKe : 10000 < ε * (K : ℝ) := by
    have := (div_lt_iff₀ hε).mp hK_eps; linarith
  have hρ_bounds : 1 < rhoBarRun ∧ rhoBarRun < 2 := by
    unfold rhoBarRun
    have hden_eq : L * (hA + hB) = s3 * (11 + 4 * s2) := by
      rw [hA_eq, hB_eq]; unfold L; field_simp [s7_ne_zero]; ring
    constructor
    · rw [one_lt_div (mul_pos L_pos (by linarith only [hA_pos, hB_pos])), hden_eq]
      nlinarith only [s2_bounds.2, s3_bounds.1, s3_bounds.2]
    · rw [div_lt_iff₀ (mul_pos L_pos (by linarith only [hA_pos, hB_pos]))]
      nlinarith only [L_gt_two, hhA4, hhB6, L_pos]
  have h2M_pos : 0 < 2 * M := by linarith only [hM_pos]
  have h2M_sq : 0 < (2 * M) ^ 2 := sq_pos_of_pos h2M_pos
  have hM_approx : |2 * M - (K : ℝ) ^ 2 * (hA + hB)| ≤ 6 * (K : ℝ) * (hA + hB) := by
    rw [abs_le]
    constructor <;> nlinarith only [hM_lo, hM_hi, hK_real, hA_pos, hB_pos]
  have hM_ge_5K2 : 4 * (K : ℝ) ^ 2 ≤ M := by
    have h1 : (49 / 100 : ℝ) * (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 / 2 - (K : ℝ) := by nlinarith only [hK_real]
    nlinarith only [hM_lo, h1, hhA4, hhB6]
  -- Lower bound: `rhoBarRun - ε < S_in.card / (2 M)²`
  have hlo_bound : rhoBarRun - ε < (S_in.card : ℝ) / (2 * M) ^ 2 := by
    have hK1_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ K)]; norm_num
    have hvert_ge : 30 * ((K : ℝ) - 1) ^ 2 ≤
        ((30 * ((K - 1) * (K - 1)) + 6 * (K - 1) - 18 + 2 * blockH (ω_run ((N_in : ℕ) : ℤ)) : ℕ) : ℝ) := by
      have h1 : 30 * ((K - 1) * (K - 1)) ≤
          30 * ((K - 1) * (K - 1)) + 6 * (K - 1) - 18 + 2 * blockH (ω_run ((N_in : ℕ) : ℤ)) := by omega
      have h2 : ((30 * ((K - 1) * (K - 1)) : ℕ) : ℝ) ≤
          ((30 * ((K - 1) * (K - 1)) + 6 * (K - 1) - 18 + 2 * blockH (ω_run ((N_in : ℕ) : ℤ)) : ℕ) : ℝ) := by
        exact_mod_cast h1
      have h3 : ((30 * ((K - 1) * (K - 1)) : ℕ) : ℝ) = 30 * ((K : ℝ) - 1) ^ 2 := by
        push_cast [hK1_cast]; ring
      linarith only [h2, h3]
    have hSin_ge : ((2 * M - 36) / L) * (30 * ((K : ℝ) - 1) ^ 2) ≤ (S_in.card : ℝ) := by
      rw [hSin_eq]
      exact mul_le_mul hm_in_ge hvert_ge (by positivity) (Nat.cast_nonneg _)
    rw [lt_div_iff₀ h2M_sq]
    have hrho_eq : rhoBarRun * (L * (hA + hB)) = 30 :=
      div_mul_cancel₀ 30 (ne_of_gt (mul_pos L_pos (by linarith only [hA_pos, hB_pos])))
    have h1 : (rhoBarRun - ε) * (2 * M) ^ 2 * L =
        rhoBarRun * L * (2 * M) * (2 * M) - ε * L * (2 * M) ^ 2 := by ring
    have h2 : ((2 * M - 36) / L) * (30 * ((K : ℝ) - 1) ^ 2) * L =
        (2 * M - 36) * (30 * ((K : ℝ) - 1) ^ 2) := by field_simp [L_ne_zero]
    have hmain : (rhoBarRun - ε) * (2 * M) ^ 2 * L < (2 * M - 36) * (30 * ((K : ℝ) - 1) ^ 2) := by
      have h2M_le : 2 * M ≤ ((K : ℝ) ^ 2 + 6 * (K : ℝ)) * (hA + hB) := by
        linarith only [(abs_le.mp hM_approx).2]
      have hrho_2M : rhoBarRun * L * (2 * M) ≤ 30 * ((K : ℝ) ^ 2 + 6 * (K : ℝ)) := by
        have hEq : rhoBarRun * L * (((K : ℝ) ^ 2 + 6 * (K : ℝ)) * (hA + hB)) =
            30 * ((K : ℝ) ^ 2 + 6 * (K : ℝ)) := by
          calc rhoBarRun * L * (((K : ℝ) ^ 2 + 6 * (K : ℝ)) * (hA + hB))
              = (rhoBarRun * (L * (hA + hB))) * ((K : ℝ) ^ 2 + 6 * (K : ℝ)) := by ring
            _ = 30 * ((K : ℝ) ^ 2 + 6 * (K : ℝ)) := by rw [hrho_eq]
        have hpos : 0 ≤ rhoBarRun * L := mul_nonneg (by linarith only [hρ_bounds.1]) (le_of_lt L_pos)
        nlinarith only [h2M_le, hEq, hpos]
      have hε_big : 240 * (K : ℝ) * (2 * M) + 36 * 30 * (K : ℝ) ^ 2 < ε * L * (2 * M) ^ 2 := by
        have hM_le_15K2 : 2 * M ≤ 15 * (K : ℝ) ^ 2 := by nlinarith only [h2M_le, hhA46, hhB65, hK_real]
        have hM_ge_8K2 : 8 * (K : ℝ) ^ 2 ≤ 2 * M := by linarith only [hM_ge_5K2]
        have hK3_pos : (0 : ℝ) < (K : ℝ) ^ 3 := by positivity
        have h10k : 10000 * (K : ℝ) ^ 3 < ε * (K : ℝ) ^ 4 := by
          have := mul_lt_mul_of_pos_right hKe hK3_pos
          linarith only [this]
        have h64 : 64 * (K : ℝ) ^ 4 ≤ (2 * M) ^ 2 := by
          have h1 := mul_le_mul hM_ge_8K2 hM_ge_8K2 (by positivity) (by linarith only [h2M_pos])
          linarith only [h1]
        have h128 : 128 * (K : ℝ) ^ 4 ≤ L * (2 * M) ^ 2 := by
          have h1 := mul_le_mul (le_of_lt L_gt_two) h64 (by positivity) (le_of_lt L_pos)
          linarith only [h1]
        have hε_term : 10000 * (K : ℝ) ^ 3 * 128 < ε * L * (2 * M) ^ 2 := by
          have h1 : 128 * (10000 * (K : ℝ) ^ 3) < 128 * (ε * (K : ℝ) ^ 4) := by linarith only [h10k]
          have h2 : ε * (128 * (K : ℝ) ^ 4) ≤ ε * (L * (2 * M) ^ 2) := mul_le_mul_of_nonneg_left h128 (le_of_lt hε)
          linarith only [h1, h2]
        have hK2_le_K3 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
          have h1 : (1 : ℝ) ≤ (K : ℝ) := by linarith only [hK_real]
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (K : ℝ))
          linarith only [h2]
        have hKM : (K : ℝ) * (2 * M) ≤ 15 * (K : ℝ) ^ 3 := by
          have h1 := mul_le_mul_of_nonneg_left hM_le_15K2 (by linarith only [hK_real] : (0 : ℝ) ≤ (K : ℝ))
          linarith only [h1]
        have hassoc : 240 * (K : ℝ) * (2 * M) = 240 * ((K : ℝ) * (2 * M)) := by ring
        linarith only [hassoc, hε_term, hK2_le_K3, hKM, hK3_pos]
      have hdiff : (2 * M) * (30 * ((K : ℝ) ^ 2 + 6 * (K : ℝ))) - (2 * M - 36) * (30 * ((K : ℝ) - 1) ^ 2) ≤
          240 * (K : ℝ) * (2 * M) + 36 * 30 * (K : ℝ) ^ 2 := by
        have hsub : (2 * M) * (30 * ((K : ℝ) ^ 2 + 6 * (K : ℝ))) - (2 * M - 36) * (30 * ((K : ℝ) - 1) ^ 2) =
            240 * (K : ℝ) * (2 * M) - 30 * (2 * M) + 36 * 30 * ((K : ℝ) - 1) ^ 2 := by ring
        rw [hsub]
        have hsq : ((K : ℝ) - 1) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith only [hK_real]
        linarith only [hsq, h2M_pos]
      have hprod : rhoBarRun * L * (2 * M) * (2 * M) ≤ (2 * M) * (30 * ((K : ℝ) ^ 2 + 6 * (K : ℝ))) := by
        have := mul_le_mul_of_nonneg_right hrho_2M (le_of_lt h2M_pos)
        linarith only [this]
      linarith only [h1, hprod, hdiff, hε_big]
    have hmulL : (rhoBarRun - ε) * (2 * M) ^ 2 * L < (S_in.card : ℝ) * L := by
      have hle : ((2 * M - 36) / L) * (30 * ((K : ℝ) - 1) ^ 2) * L ≤ (S_in.card : ℝ) * L :=
        mul_le_mul_of_nonneg_right hSin_ge (le_of_lt L_pos)
      linarith only [h2, hmain, hle]
    exact lt_of_mul_lt_mul_right hmulL (le_of_lt L_pos)
  -- Upper bound: `S_out.card / (2 M)² < rhoBarRun + ε`
  have hhi_bound : (S_out.card : ℝ) / (2 * M) ^ 2 < rhoBarRun + ε := by
    have hvert_le :
        ((30 * ((K + 2) * (K + 2)) + 6 * (K + 2) - 18 + 2 * blockH (ω_run ((N_out : ℕ) : ℤ)) : ℕ) : ℝ) ≤
        30 * ((K : ℝ) + 3) ^ 2 := by
      have hb9 := blockH_le_nine (ω_run ((N_out : ℕ) : ℤ))
      have h1 : 30 * ((K + 2) * (K + 2)) + 6 * (K + 2) - 18 + 2 * blockH (ω_run ((N_out : ℕ) : ℤ)) ≤
          30 * ((K + 3) * (K + 3)) := by
        have hA : 30 * ((K + 3) * (K + 3)) = 30 * ((K + 2) * (K + 2)) + 60 * K + 150 := by ring
        omega
      have h2 : ((30 * ((K + 2) * (K + 2)) + 6 * (K + 2) - 18 + 2 * blockH (ω_run ((N_out : ℕ) : ℤ)) : ℕ) : ℝ) ≤
          ((30 * ((K + 3) * (K + 3)) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((30 * ((K + 3) * (K + 3)) : ℕ) : ℝ) = 30 * ((K : ℝ) + 3) ^ 2 := by push_cast; ring
      linarith only [h2, h3]
    have hSout_le : (S_out.card : ℝ) ≤ ((2 * M + 42) / L) * (30 * ((K : ℝ) + 3) ^ 2) := by
      rw [hSout_eq]
      exact mul_le_mul hm_out_le hvert_le (Nat.cast_nonneg _) (div_nonneg (by linarith only [hM_pos]) (le_of_lt L_pos))
    rw [div_lt_iff₀ h2M_sq]
    have hrho_eq : rhoBarRun * (L * (hA + hB)) = 30 :=
      div_mul_cancel₀ 30 (ne_of_gt (mul_pos L_pos (by linarith only [hA_pos, hB_pos])))
    have h1 : (rhoBarRun + ε) * (2 * M) ^ 2 * L =
        rhoBarRun * L * (2 * M) * (2 * M) + ε * L * (2 * M) ^ 2 := by ring
    have h2 : ((2 * M + 42) / L) * (30 * ((K : ℝ) + 3) ^ 2) * L =
        (2 * M + 42) * (30 * ((K : ℝ) + 3) ^ 2) := by field_simp [L_ne_zero]
    have hmain : (2 * M + 42) * (30 * ((K : ℝ) + 3) ^ 2) < (rhoBarRun + ε) * (2 * M) ^ 2 * L := by
      have h2M_ge : ((K : ℝ) ^ 2 - 6 * (K : ℝ)) * (hA + hB) ≤ 2 * M := by
        linarith only [(abs_le.mp hM_approx).1]
      have h2M_le : 2 * M ≤ ((K : ℝ) ^ 2 + 6 * (K : ℝ)) * (hA + hB) := by
        linarith only [(abs_le.mp hM_approx).2]
      have hrho_2M : 30 * ((K : ℝ) ^ 2 - 6 * (K : ℝ)) ≤ rhoBarRun * L * (2 * M) := by
        have hEq : rhoBarRun * L * (((K : ℝ) ^ 2 - 6 * (K : ℝ)) * (hA + hB)) =
            30 * ((K : ℝ) ^ 2 - 6 * (K : ℝ)) := by
          calc rhoBarRun * L * (((K : ℝ) ^ 2 - 6 * (K : ℝ)) * (hA + hB))
              = (rhoBarRun * (L * (hA + hB))) * ((K : ℝ) ^ 2 - 6 * (K : ℝ)) := by ring
            _ = 30 * ((K : ℝ) ^ 2 - 6 * (K : ℝ)) := by rw [hrho_eq]
        have hpos : 0 ≤ rhoBarRun * L := mul_nonneg (by linarith only [hρ_bounds.1]) (le_of_lt L_pos)
        nlinarith only [h2M_ge, hEq, hpos]
      have hε_big : 400 * (K : ℝ) * (2 * M) + 42 * 40 * (K : ℝ) ^ 2 < ε * L * (2 * M) ^ 2 := by
        have hM_le_15K2 : 2 * M ≤ 15 * (K : ℝ) ^ 2 := by nlinarith only [h2M_le, hhA46, hhB65, hK_real]
        have hM_ge_8K2 : 8 * (K : ℝ) ^ 2 ≤ 2 * M := by linarith only [hM_ge_5K2]
        have hK3_pos : (0 : ℝ) < (K : ℝ) ^ 3 := by positivity
        have h10k : 10000 * (K : ℝ) ^ 3 < ε * (K : ℝ) ^ 4 := by
          have := mul_lt_mul_of_pos_right hKe hK3_pos
          linarith only [this]
        have h64 : 64 * (K : ℝ) ^ 4 ≤ (2 * M) ^ 2 := by
          have h1 := mul_le_mul hM_ge_8K2 hM_ge_8K2 (by positivity) (by linarith only [h2M_pos])
          linarith only [h1]
        have h128 : 128 * (K : ℝ) ^ 4 ≤ L * (2 * M) ^ 2 := by
          have h1 := mul_le_mul (le_of_lt L_gt_two) h64 (by positivity) (le_of_lt L_pos)
          linarith only [h1]
        have hε_term : 10000 * (K : ℝ) ^ 3 * 128 < ε * L * (2 * M) ^ 2 := by
          have h1 : 128 * (10000 * (K : ℝ) ^ 3) < 128 * (ε * (K : ℝ) ^ 4) := by linarith only [h10k]
          have h2 : ε * (128 * (K : ℝ) ^ 4) ≤ ε * (L * (2 * M) ^ 2) := mul_le_mul_of_nonneg_left h128 (le_of_lt hε)
          linarith only [h1, h2]
        have hK2_le_K3 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := by
          have h1 : (1 : ℝ) ≤ (K : ℝ) := by linarith only [hK_real]
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (K : ℝ))
          linarith only [h2]
        have hKM : (K : ℝ) * (2 * M) ≤ 15 * (K : ℝ) ^ 3 := by
          have h1 := mul_le_mul_of_nonneg_left hM_le_15K2 (by linarith only [hK_real] : (0 : ℝ) ≤ (K : ℝ))
          linarith only [h1]
        have hassoc : 400 * (K : ℝ) * (2 * M) = 400 * ((K : ℝ) * (2 * M)) := by ring
        linarith only [hassoc, hε_term, hK2_le_K3, hKM, hK3_pos]
      have hdiff : (2 * M + 42) * (30 * ((K : ℝ) + 3) ^ 2) - (2 * M) * (30 * ((K : ℝ) ^ 2 - 6 * (K : ℝ))) ≤
          400 * (K : ℝ) * (2 * M) + 42 * 40 * (K : ℝ) ^ 2 := by
        have hsub : (2 * M + 42) * (30 * ((K : ℝ) + 3) ^ 2) - (2 * M) * (30 * ((K : ℝ) ^ 2 - 6 * (K : ℝ))) =
            360 * (K : ℝ) * (2 * M) + 270 * (2 * M) + 42 * (30 * ((K : ℝ) + 3) ^ 2) := by ring
        rw [hsub]
        have h270 : 270 * (2 * M) ≤ 40 * (K : ℝ) * (2 * M) := by
          have h1 : (270 : ℝ) ≤ 40 * (K : ℝ) := by linarith only [hK_real]
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt h2M_pos)
        have hsq : 30 * ((K : ℝ) + 3) ^ 2 ≤ 40 * (K : ℝ) ^ 2 := by nlinarith only [hK_real]
        linarith only [h270, hsq]
      have hprod : (2 * M) * (30 * ((K : ℝ) ^ 2 - 6 * (K : ℝ))) ≤ rhoBarRun * L * (2 * M) * (2 * M) := by
        have := mul_le_mul_of_nonneg_right hrho_2M (le_of_lt h2M_pos)
        linarith only [this]
      linarith only [h1, hprod, hdiff, hε_big]
    have hmulL : (S_out.card : ℝ) * L < (rhoBarRun + ε) * (2 * M) ^ 2 * L := by
      have hle : (S_out.card : ℝ) * L ≤ ((2 * M + 42) / L) * (30 * ((K : ℝ) + 3) ^ 2) * L :=
        mul_le_mul_of_nonneg_right hSout_le (le_of_lt L_pos)
      linarith only [h2, hmain, hle]
    exact lt_of_mul_lt_mul_right hmulL (le_of_lt L_pos)
  rw [Real.dist_eq, abs_lt]
  have h1 : (S_in.card : ℝ) / (2 * M) ^ 2 ≤ (Target.ncard : ℝ) / (2 * M) ^ 2 :=
    div_le_div_of_nonneg_right hnc_lo (le_of_lt h2M_sq)
  have h2 : (Target.ncard : ℝ) / (2 * M) ^ 2 ≤ (S_out.card : ℝ) / (2 * M) ^ 2 :=
    div_le_div_of_nonneg_right hnc_hi (le_of_lt h2M_sq)
  exact ⟨by linarith only [hlo_bound, h1], by linarith only [hhi_bound, h2]⟩

/-! ### Section 3: i.i.d. Bernoulli Random Slab Ensemble Counterexample (`Var = Ω(R³)`) -/

/-- Elementary finite martingale-difference variance lower bound on the Boolean hypercube
`Fin K → Bool`: if flipping each of the first `m ≤ K` coordinates from `false` to `true`
increases `g` by at least `δ ≥ 0` uniformly across all assignments to the other coordinates,
then the uniform variance of `g` is at least `m * δ² / 4`. -/
theorem boolCube_var_ge (K : ℕ) :
    ∀ (m : ℕ) (_hm : m ≤ K) (g : (Fin K → Bool) → ℝ) (δ : ℝ), 0 ≤ δ →
      (∀ (j : Fin K), j.val < m → ∀ (ξ : Fin K → Bool),
        δ ≤ g (Function.update ξ j true) - g (Function.update ξ j false)) →
      let μ := (∑ ξ : Fin K → Bool, g ξ) / (2 ^ K : ℝ)
      (m : ℝ) * δ ^ 2 / 4 ≤ (∑ ξ : Fin K → Bool, (g ξ - μ) ^ 2) / (2 ^ K : ℝ) := by
  induction K with
  | zero =>
    intro m hm g δ _ _
    have hm0 : m = 0 := by omega
    subst hm0
    dsimp only; norm_num
  | succ K ih =>
    intro m hm g δ hδ hmono
    dsimp only
    let gF : (Fin K → Bool) → ℝ := fun η => g (Fin.cons (α := fun _ => Bool) false η)
    let gT : (Fin K → Bool) → ℝ := fun η => g (Fin.cons (α := fun _ => Bool) true η)
    let gAvg : (Fin K → Bool) → ℝ := fun η => (gF η + gT η) / 2
    -- Bijection `(Fin (K+1) → Bool) ≃ Bool × (Fin K → Bool)` splits sum into `gF + gT`!
    have hsplit_sum : ∀ F : (Fin (K + 1) → Bool) → ℝ,
        ∑ ξ : Fin (K + 1) → Bool, F ξ =
        (∑ η : Fin K → Bool, F (Fin.cons (α := fun _ => Bool) false η)) +
        (∑ η : Fin K → Bool, F (Fin.cons (α := fun _ => Bool) true η)) := by
      intro F
      let e : Bool × (Fin K → Bool) ≃ (Fin (K + 1) → Bool) :=
        { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
          invFun := fun ξ => (ξ 0, Fin.tail ξ)
          left_inv := by rintro ⟨b, η⟩; ext <;> simp [Fin.tail]
          right_inv := by intro ξ; exact Fin.cons_self_tail ξ }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      rfl
    have hμ_eq : (∑ ξ : Fin (K + 1) → Bool, g ξ) / (2 ^ (K + 1) : ℝ) =
        (∑ η : Fin K → Bool, gAvg η) / (2 ^ K : ℝ) := by
      rw [hsplit_sum g]
      have havg : ∑ η : Fin K → Bool, gAvg η =
          ((∑ η : Fin K → Bool, gF η) + (∑ η : Fin K → Bool, gT η)) / 2 := by
        unfold gAvg
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [havg, pow_succ]
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [h2K]
      rfl
    set μ := (∑ η : Fin K → Bool, gAvg η) / (2 ^ K : ℝ)
    rw [hμ_eq]
    have hvar_split : (∑ ξ : Fin (K + 1) → Bool, (g ξ - μ) ^ 2) / (2 ^ (K + 1) : ℝ) =
        (∑ η : Fin K → Bool, (gAvg η - μ) ^ 2) / (2 ^ K : ℝ) +
        (∑ η : Fin K → Bool, (gT η - gF η) ^ 2 / 4) / (2 ^ K : ℝ) := by
      rw [hsplit_sum (fun ξ => (g ξ - μ) ^ 2)]
      have hpair : ∀ η : Fin K → Bool,
          ((gF η - μ) ^ 2 + (gT η - μ) ^ 2) / 2 =
          (gAvg η - μ) ^ 2 + (gT η - gF η) ^ 2 / 4 := by
        intro η; unfold gAvg; ring
      have hsum_pair :
          ((∑ η : Fin K → Bool, (gF η - μ) ^ 2) + (∑ η : Fin K → Bool, (gT η - μ) ^ 2)) / 2 =
          (∑ η : Fin K → Bool, (gAvg η - μ) ^ 2) + (∑ η : Fin K → Bool, (gT η - gF η) ^ 2 / 4) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun η _ => hpair η)
      rw [pow_succ, ← div_div, div_right_comm, hsum_pair, add_div]
    rw [hvar_split]
    -- Check `m = 0` vs `m = m' + 1`
    cases m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, zero_div]
      exact add_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
        (div_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity))
    | succ m' =>
      -- Coordinate `0` gives `gT η - gF η ≥ δ` for every `η`!
      have h0_diff : ∀ η : Fin K → Bool, δ ≤ gT η - gF η := by
        intro η
        have h := hmono 0 (by simp) (Fin.cons (α := fun _ => Bool) false η)
        have huT : Function.update (Fin.cons (α := fun _ => Bool) false η) 0 true =
            Fin.cons (α := fun _ => Bool) true η := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        have huF : Function.update (Fin.cons (α := fun _ => Bool) false η) 0 false =
            Fin.cons (α := fun _ => Bool) false η := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [huT, huF] at h; exact h
      have hterm0 : δ ^ 2 / 4 ≤ (∑ η : Fin K → Bool, (gT η - gF η) ^ 2 / 4) / (2 ^ K : ℝ) := by
        have hle : ∑ _η : Fin K → Bool, (δ ^ 2 / 4) ≤ ∑ η : Fin K → Bool, (gT η - gF η) ^ 2 / 4 := by
          apply Finset.sum_le_sum; intro η _
          have h := h0_diff η; nlinarith
        have hconst : ∑ _η : Fin K → Bool, (δ ^ 2 / 4) = (2 ^ K : ℝ) * (δ ^ 2 / 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [hconst] at hle
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ K : ℝ))]
        linarith
      -- Remaining `m'` coordinates satisfy monotonicity for `gAvg`!
      have hmono_avg : ∀ (j : Fin K), j.val < m' → ∀ (η : Fin K → Bool),
          δ ≤ gAvg (Function.update η j true) - gAvg (Function.update η j false) := by
        intro j hj η
        have hF := hmono j.succ (by simp; omega) (Fin.cons (α := fun _ => Bool) false η)
        have hT := hmono j.succ (by simp; omega) (Fin.cons (α := fun _ => Bool) true η)
        have hupd : ∀ (b b' : Bool),
            Function.update (Fin.cons (α := fun _ => Bool) b η) j.succ b' =
            Fin.cons (α := fun _ => Bool) b (Function.update η j b') := by
          intro b b'; ext i
          refine Fin.cases ?_ (fun k => ?_) i
          · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.cons_zero, Fin.cons_zero]
          · simp only [Fin.cons_succ, Function.update_apply, Fin.succ_inj]
        rw [hupd, hupd] at hF hT
        dsimp only [gAvg, gF, gT]; linarith
      have hrec := ih m' (by omega) gAvg δ hδ hmono_avg
      push_cast
      linarith

/-- Infinite slab sequence determined by a finite i.i.d. block assignment `ξ : Fin (2 * M) → Bool`
for the `2 M` blocks `[-M, M)` intersecting `B(0, R)` (and `false` outside). -/
def extendSeq (M : ℕ) (ξ : Fin (2 * M) → Bool) (n : ℤ) : Bool :=
  if h1 : 0 ≤ n ∧ n < (M : ℤ) then
    ξ ⟨n.toNat, by omega⟩
  else if h2 : -(M : ℤ) ≤ n ∧ n < 0 then
    ξ ⟨M + (-1 - n).toNat, by omega⟩
  else false

/-- Number of blocks above/below `y = 0` guaranteed to cover `B(0, R)`. -/
noncomputable def numBlocksForR (R : ℝ) : ℕ :=
  Nat.ceil (R / hA) + 4

/-- Horizontal average of `ballCount` at height `0` over uniform horizontal phase `x₀ ∈ [0, L)`. -/
noncomputable def horizAvgBallCount (ω : ℤ → Bool) (R : ℝ) : ℝ :=
  (1 / L) * ∫ x0 in Set.Ico 0 L, (ballCount (Sigma7Packing ω) (x0, 0) R : ℝ)

/-- Mean of `N(B_R)` in the i.i.d. Bernoulli slab + uniform horizontal phase ensemble. -/
noncomputable def bernoulliEnsembleMean (R : ℝ) : ℝ :=
  let M := numBlocksForR R
  (∑ ξ : Fin (2 * M) → Bool, horizAvgBallCount (extendSeq M ξ) R) / (2 ^ (2 * M) : ℝ)

/-- Exact ensemble variance of `N(B_R)` over i.i.d. uniform `ξ : Fin (2 * M) → Bool` and
independent uniform horizontal phase `x₀ ∈ [0, L)`. -/
noncomputable def bernoulliEnsembleVar (R : ℝ) : ℝ :=
  let M := numBlocksForR R
  let μ := bernoulliEnsembleMean R
  (∑ ξ : Fin (2 * M) → Bool,
    (1 / L) * ∫ x0 in Set.Ico 0 L, ((ballCount (Sigma7Packing (extendSeq M ξ)) (x0, 0) R : ℝ) - μ) ^ 2) /
  (2 ^ (2 * M) : ℝ)

/-- Chord-length function `f_R(y) = (2 / L) √(max (R² - y²) 0)`. -/
noncomputable def chordLen (R y : ℝ) : ℝ :=
  (2 / L) * Real.sqrt (max (R ^ 2 - y ^ 2) 0)

lemma chordLen_nonneg (R y : ℝ) : 0 ≤ chordLen R y :=
  mul_nonneg (div_nonneg (by norm_num) (le_of_lt L_pos)) (Real.sqrt_nonneg _)

lemma chordLen_eq_zero_of_abs_ge {R y : ℝ} (hR : 0 ≤ R) (hy : R ≤ |y|) :
    chordLen R y = 0 := by
  unfold chordLen
  have hsq : R ^ 2 ≤ y ^ 2 := by
    have := sq_abs y; nlinarith [abs_nonneg y]
  rw [max_eq_right (by linarith), Real.sqrt_zero, mul_zero]

lemma chordLen_antitoneOn (R : ℝ) : AntitoneOn (chordLen R) (Set.Ici 0) := by
  intro y1 hy1 y2 hy2 hle
  unfold chordLen
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (le_of_lt L_pos))
  apply Real.sqrt_le_sqrt
  exact max_le_max_right 0 (by nlinarith [Set.mem_Ici.mp hy1, Set.mem_Ici.mp hy2])

/-- Concavity monotonicity of finite differences: for `0 ≤ y1 ≤ y2` with `y2 + Δ ≤ R` (`Δ ≥ 0`),
`chordLen R y1 - chordLen R (y1 + Δ) ≤ chordLen R y2 - chordLen R (y2 + Δ)`. -/
lemma chordLen_diff_mono {R Δ y1 y2 : ℝ} (hΔ : 0 ≤ Δ) (hy1 : 0 ≤ y1) (h12 : y1 ≤ y2)
    (hy2 : y2 + Δ ≤ R) :
    chordLen R y1 - chordLen R (y1 + Δ) ≤ chordLen R y2 - chordLen R (y2 + Δ) := by
  unfold chordLen
  rw [← mul_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (le_of_lt L_pos))
  have ha1 : 0 ≤ R ^ 2 - y1 ^ 2 := by nlinarith
  have ha2 : 0 ≤ R ^ 2 - (y1 + Δ) ^ 2 := by nlinarith
  have hb1 : 0 ≤ R ^ 2 - y2 ^ 2 := by nlinarith
  have hb2 : 0 ≤ R ^ 2 - (y2 + Δ) ^ 2 := by nlinarith
  rw [max_eq_left ha1, max_eq_left ha2, max_eq_left hb1, max_eq_left hb2]
  -- Rationalize both differences: `√a - √b = (a - b) / (√a + √b)`!
  by_cases hΔ0 : Δ = 0
  · subst hΔ0; simp
  have hΔp : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm hΔ0)
  have hden1_pos : 0 < Real.sqrt (R ^ 2 - y1 ^ 2) + Real.sqrt (R ^ 2 - (y1 + Δ) ^ 2) := by
    have : 0 < R ^ 2 - y1 ^ 2 := by nlinarith
    linarith [Real.sqrt_pos.mpr this, Real.sqrt_nonneg (R ^ 2 - (y1 + Δ) ^ 2)]
  have hden2_pos : 0 < Real.sqrt (R ^ 2 - y2 ^ 2) + Real.sqrt (R ^ 2 - (y2 + Δ) ^ 2) := by
    have : 0 < R ^ 2 - y2 ^ 2 := by nlinarith
    linarith [Real.sqrt_pos.mpr this, Real.sqrt_nonneg (R ^ 2 - (y2 + Δ) ^ 2)]
  have hrat1 : Real.sqrt (R ^ 2 - y1 ^ 2) - Real.sqrt (R ^ 2 - (y1 + Δ) ^ 2) =
      (2 * y1 * Δ + Δ ^ 2) / (Real.sqrt (R ^ 2 - y1 ^ 2) + Real.sqrt (R ^ 2 - (y1 + Δ) ^ 2)) := by
    rw [eq_div_iff (ne_of_gt hden1_pos)]
    have hsq1 := Real.sq_sqrt ha1; have hsq2 := Real.sq_sqrt ha2
    nlinarith
  have hrat2 : Real.sqrt (R ^ 2 - y2 ^ 2) - Real.sqrt (R ^ 2 - (y2 + Δ) ^ 2) =
      (2 * y2 * Δ + Δ ^ 2) / (Real.sqrt (R ^ 2 - y2 ^ 2) + Real.sqrt (R ^ 2 - (y2 + Δ) ^ 2)) := by
    rw [eq_div_iff (ne_of_gt hden2_pos)]
    have hsq1 := Real.sq_sqrt hb1; have hsq2 := Real.sq_sqrt hb2
    nlinarith
  rw [hrat1, hrat2, div_le_div_iff₀ hden1_pos hden2_pos]
  have hnum : 2 * y1 * Δ + Δ ^ 2 ≤ 2 * y2 * Δ + Δ ^ 2 := by nlinarith
  have hden : Real.sqrt (R ^ 2 - y2 ^ 2) + Real.sqrt (R ^ 2 - (y2 + Δ) ^ 2) ≤
      Real.sqrt (R ^ 2 - y1 ^ 2) + Real.sqrt (R ^ 2 - (y1 + Δ) ^ 2) := by
    have s1 : Real.sqrt (R ^ 2 - y2 ^ 2) ≤ Real.sqrt (R ^ 2 - y1 ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have s2 : Real.sqrt (R ^ 2 - (y2 + Δ) ^ 2) ≤ Real.sqrt (R ^ 2 - (y1 + Δ) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hnum0 : 0 ≤ 2 * y1 * Δ + Δ ^ 2 := by nlinarith only [hy1, hΔ]
  exact mul_le_mul hnum hden (le_of_lt hden2_pos) (by linarith only [hnum0, hnum])

/-- Sum of `chordLen R y` over all `2 * blockH (ω n)` horizontal layers of block `n`. -/
noncomputable def blockChordSum (ω : ℤ → Bool) (R : ℝ) (n : ℤ) : ℝ :=
  ((blockCellSites ω n 0).map (fun i => chordLen R (sitePos ω i).2)).sum

/-- Exact identity for horizontal-phase average: for any `ω`, `R ≥ 0`, and `M ≥ numBlocksForR R`,
`horizAvgBallCount ω R = ∑ n ∈ Finset.Ico (-M) M, blockChordSum ω R n`. -/
lemma horizAvgBallCount_eq_sum_chords (ω : ℤ → Bool) (R : ℝ) (hR : 0 ≤ R) (M : ℕ)
    (hM : numBlocksForR R ≤ M) :
    horizAvgBallCount ω R = ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), blockChordSum ω R n := by
  classical
  have hhA4 : 4 < hA := by
    rw [hA_eq, lt_div_iff₀ s7_pos]; nlinarith [s2_bounds.1, s3_bounds.1, s7_bounds.2]
  have hL3 : L < 3 := by unfold L; linarith [s7_bounds.2]
  obtain ⟨B0, hB_site, _⟩ := uniform_box_bound ω L R (le_of_lt L_pos) hR
  set Mh : ℕ := max B0 (Nat.ceil ((R + 20) / L) + 4)
  have hMh_ge_B0 : B0 ≤ Mh := le_max_left _ _
  have hMh_big : R + 20 ≤ ((Mh : ℝ) - 3) * L := by
    have h1 : (Nat.ceil ((R + 20) / L) : ℝ) + 4 ≤ (Mh : ℝ) := by
      exact_mod_cast le_max_right B0 (Nat.ceil ((R + 20) / L) + 4)
    have h2 : (R + 20) / L ≤ (Nat.ceil ((R + 20) / L) : ℝ) := Nat.le_ceil _
    have h3 : (R + 20) / L ≤ (Mh : ℝ) - 3 := by linarith
    exact (div_le_iff₀ L_pos).mp h3
  -- Block range `[-M, M)` covers EVERY site in `ballSet (Sigma7Packing ω) (x0, 0) R`!
  have hM_y_hi : R < blockBaseY ω (M : ℤ) := by
    have h1 := blockBaseY_add_nat_ge ω 0 M
    simp only [zero_add, blockBaseY_zero, sub_zero] at h1
    have h2 : (Nat.ceil (R / hA) : ℝ) + 4 ≤ (M : ℝ) := by exact_mod_cast hM
    have h3 : R / hA ≤ (Nat.ceil (R / hA) : ℝ) := Nat.le_ceil _
    have h4 : R < (M : ℝ) * hA := (div_lt_iff₀ hA_pos).mp (by linarith)
    linarith
  have hM_y_lo : blockBaseY ω (-(M : ℤ)) < -R := by
    have h1 := blockBaseY_add_nat_ge ω (-(M : ℤ)) M
    simp only [neg_add_cancel, blockBaseY_zero, zero_sub] at h1
    have h2 : (Nat.ceil (R / hA) : ℝ) + 4 ≤ (M : ℝ) := by exact_mod_cast hM
    have h3 : R / hA ≤ (Nat.ceil (R / hA) : ℝ) := Nat.le_ceil _
    have h4 : R < (M : ℝ) * hA := (div_lt_iff₀ hA_pos).mp (by linarith)
    linarith
  -- Express `ballCount` on `x0 ∈ Ico 0 L` as a triple finite sum over `(n, i, m)`!
  have hball_sum : ∀ x0 ∈ Set.Ico (0 : ℝ) L,
      (ballCount (Sigma7Packing ω) (x0, 0) R : ℝ) =
      ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
        ∑ i ∈ (blockCellSites ω n 0).toFinset,
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0 := by
    intro x0 hx0
    have hx0_abs : |x0| ≤ L := by
      simp only [Set.mem_Ico] at hx0; rw [abs_le]; constructor <;> linarith [L_pos]
    set Box : Finset (Site ω) :=
      (Finset.Ico (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ)).biUnion
        (fun p => (blockCellSites ω p.1 p.2).toFinset)
    have hmem_Box : ∀ s : Site ω,
        s ∈ Box ↔ -(M : ℤ) ≤ s.blk ∧ s.blk < (M : ℤ) ∧ -(Mh : ℤ) ≤ s.horz ∧ s.horz < (Mh : ℤ) := by
      intro s; unfold Box blockCellSites
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico, List.mem_toFinset,
        List.mem_append, List.mem_map, List.mem_finRange, true_and]
      constructor
      · rintro ⟨⟨n, m⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ⟨h1, h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; rcases s with ⟨n, isD, k, hk, m⟩
        refine ⟨(n, m), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ?_⟩
        cases isD
        · left; exact ⟨⟨k, hk⟩, rfl⟩
        · right; exact ⟨⟨k, hk⟩, rfl⟩
    have hset : ballSet (Sigma7Packing ω) (x0, 0) R =
        sitePos ω '' (Box.filter (fun s => distSq (sitePos ω s) (x0, 0) ≤ R ^ 2) : Set (Site ω)) := by
      ext p
      simp only [ballSet, Sigma7Packing, closedDisk, Set.mem_inter_iff, Set.mem_range,
        Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, hmem_Box]
      constructor
      · rintro ⟨⟨s, rfl⟩, hd⟩
        have hb0 := hB_site (x0, 0) hx0_abs (by simp [le_of_lt L_pos]) s hd
        have hy := sitePos_y_in_block ω s
        have hdy : |(sitePos ω s).2| ≤ R := by
          unfold distSq normSq dot vsub at hd; dsimp only at hd
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((sitePos ω s).1 - x0)]
        have hs_lo : -(M : ℤ) ≤ s.blk := by
          by_contra hlt; push Not at hlt
          have : blockBaseY ω (s.blk + 1) ≤ blockBaseY ω (-(M : ℤ)) := blockBaseY_mono ω (by omega)
          linarith [(abs_le.mp hdy).1]
        have hs_hi : s.blk < (M : ℤ) := by
          by_contra hge; push Not at hge
          have : blockBaseY ω (M : ℤ) ≤ blockBaseY ω s.blk := blockBaseY_mono ω hge
          linarith [(abs_le.mp hdy).2]
        exact ⟨s, ⟨⟨hs_lo, hs_hi, by omega, by omega⟩, hd⟩, rfl⟩
      · rintro ⟨s, ⟨_, hd⟩, rfl⟩; exact ⟨⟨s, rfl⟩, hd⟩
    have hcard : (ballCount (Sigma7Packing ω) (x0, 0) R : ℝ) =
        ∑ s ∈ Box, if distSq (sitePos ω s) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0 := by
      unfold ballCount
      rw [hset, Set.ncard_image_of_injective _ (sitePos_injective ω), Set.ncard_coe_finset,
          Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro s _; split_ifs <;> simp
    rw [hcard]
    unfold Box
    rw [Finset.sum_biUnion]
    · rw [Finset.sum_product]
      apply Finset.sum_congr rfl; intro n _
      rw [Finset.sum_comm]
      -- Wait: `Finset.sum_comm` swaps `m` and `i` ONLY if inner set doesn't depend on `m`!
      -- Biject `(blockCellSites ω n m).toFinset` with `(blockCellSites ω n 0).toFinset` via `horz ↦ m`!
      have hre : ∀ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          ∑ s ∈ (blockCellSites ω n m).toFinset,
            (if distSq (sitePos ω s) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) =
          ∑ i ∈ (blockCellSites ω n 0).toFinset,
            (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) := by
        intro m _
        refine Finset.sum_bij (fun s _ => ⟨s.blk, s.isD, s.layer, s.hlayer, 0⟩) ?_ ?_ ?_ ?_
        · intro s hs; simp only [List.mem_toFinset] at hs ⊢
          unfold blockCellSites at hs ⊢
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs ⊢
          rcases hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left; exact ⟨k, rfl⟩
          · right; exact ⟨k, rfl⟩
        · intro a ha b hb h
          simp only [List.mem_toFinset] at ha hb
          unfold blockCellSites at ha hb
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at ha hb
          have ha_m : a.horz = m := by rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          have hb_m : b.horz = m := by rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          rcases a with ⟨na, da, ka, hka, ma⟩; rcases b with ⟨nb, db, kb, hkb, mb⟩
          dsimp only at ha_m hb_m; subst ha_m; subst hb_m
          simp only [Site.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, _⟩; rfl
        · intro y hy; simp only [List.mem_toFinset] at hy
          unfold blockCellSites at hy
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hy
          rcases hy with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · refine ⟨⟨n, false, k.val, k.isLt, m⟩, ?_, rfl⟩
            simp only [List.mem_toFinset]; unfold blockCellSites
            simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]; left; exact ⟨k, rfl⟩
          · refine ⟨⟨n, true, k.val, k.isLt, m⟩, ?_, rfl⟩
            simp only [List.mem_toFinset]; unfold blockCellSites
            simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]; right; exact ⟨k, rfl⟩
        · intro s hs
          simp only [List.mem_toFinset] at hs; unfold blockCellSites at hs
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs
          have hsm : s.horz = m := by rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
          rcases s with ⟨ns, ds, ks, hks, ms⟩; dsimp only at hsm; subst hsm; rfl
      rw [Finset.sum_congr rfl hre, Finset.sum_comm]
    · intro p _ q _ hpq
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hsp hsq
      simp only [List.mem_toFinset] at hsp hsq
      unfold blockCellSites at hsp hsq
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hsp hsq
      have h1 : s.blk = p.1 ∧ s.horz = p.2 := by rcases hsp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      have h2 : s.blk = q.1 ∧ s.horz = q.2 := by rcases hsq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      exact hpq (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  -- Step 2: Single-layer horizontal average equals `chordLen R (sitePos ω i).2`!
  have hlayer_avg : ∀ (n : ℤ) (i : Site ω), i ∈ (blockCellSites ω n 0).toFinset →
      (1 / L) * ∫ x0 in Set.Ico (0 : ℝ) L,
        (∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) =
      chordLen R (sitePos ω i).2 := by
    intro n i hi
    have him : i.blk = n ∧ i.horz = 0 := by
      simp only [List.mem_toFinset] at hi; unfold blockCellSites at hi
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
      rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
    set c : ℝ := (sitePos ω i).1
    set y : ℝ := (sitePos ω i).2
    have hpos_m : ∀ m : ℤ,
        sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩ = (c + (m : ℝ) * L, y) := by
      intro m
      have h := sitePos_horz_add ω i m
      have h1 : i.horz + m = m := by rw [him.2, zero_add]
      have hsite : (⟨i.blk, i.isD, i.layer, i.hlayer, i.horz + m⟩ : Site ω) =
          ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩ := by rw [h1]
      rw [hsite] at h; rw [h]; unfold vadd c y; ext <;> dsimp <;> ring
    by_cases hy : R ^ 2 < y ^ 2
    · -- Layer does not intersect disk: both sides are `0`!
      have hzero : ∀ x0 : ℝ,
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) = 0 := by
        intro x0
        apply Finset.sum_eq_zero; intro m _
        rw [hpos_m m, if_neg]
        unfold distSq normSq dot vsub; dsimp only
        nlinarith [sq_nonneg (c + (m : ℝ) * L - x0)]
      simp only [hzero, integral_zero, mul_zero]
      unfold chordLen
      rw [max_eq_right (by linarith), Real.sqrt_zero, mul_zero]
    · push Not at hy
      set r : ℝ := Real.sqrt (R ^ 2 - y ^ 2)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr_sq : r ^ 2 = R ^ 2 - y ^ 2 := Real.sq_sqrt (by linarith)
      have hr_le_R : r ≤ R := by
        calc r = Real.sqrt (R ^ 2 - y ^ 2) := rfl
          _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
          _ = R := Real.sqrt_sq hR
      have hc_abs : |c| ≤ 14 := by
        have h := sitePos_x_sub_horz_L_le ω i
        rw [him.2] at h
        simpa [c] using h
      have hterm_ind : ∀ m : ℤ, ∀ x0 : ℝ,
          (if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) =
          (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)).indicator (fun _ => (1 : ℝ)) x0 := by
        intro m x0
        rw [hpos_m m]
        have hiff : distSq (c + (m : ℝ) * L, y) (x0, 0) ≤ R ^ 2 ↔
            x0 ∈ Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r) := by
          unfold distSq normSq dot vsub; simp only [Set.mem_Icc, sub_zero]
          constructor
          · intro h
            have hsq : (x0 - (c + (m : ℝ) * L)) ^ 2 ≤ r ^ 2 := by nlinarith only [h, hr_sq]
            constructor <;> nlinarith only [hsq, hr0]
          · rintro ⟨h1, h2⟩
            have hsq : (x0 - (c + (m : ℝ) * L)) ^ 2 ≤ r ^ 2 := by nlinarith only [h1, h2]
            nlinarith only [hsq, hr_sq]
        by_cases h : x0 ∈ Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)
        · rw [Set.indicator_of_mem h, if_pos (hiff.mpr h)]
        · rw [Set.indicator_of_notMem h, if_neg (fun h' => h (hiff.mp h'))]
      have hint_term : ∀ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          IntegrableOn (fun x0 : ℝ =>
            (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)).indicator (fun _ => (1 : ℝ)) x0)
            (Set.Ico 0 L) volume := by
        intro m _
        exact (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)).indicator
          measurableSet_Icc
      have hsum_int :
          ∫ x0 in Set.Ico (0 : ℝ) L,
            (∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
              if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) =
          ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (volume (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L))).toReal := by
        have hcongr : (fun x0 : ℝ => ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) =
            fun x0 : ℝ => ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
              (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r)).indicator (fun _ => (1 : ℝ)) x0 := by
          ext x0; exact Finset.sum_congr rfl (fun m _ => hterm_ind m x0)
        rw [hcongr, integral_finsetSum _ hint_term]
        apply Finset.sum_congr rfl; intro m _
        rw [setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def, Set.inter_comm]
        -- Shift by `+ (m : ℝ) * L`: `volume (A ∩ B) = volume ((· + mL) ⁻¹' (A ∩ B))`!
        have hpre : (fun u : ℝ => u + (m : ℝ) * L) ⁻¹'
            (Set.Icc (c + (m : ℝ) * L - r) (c + (m : ℝ) * L + r) ∩ Set.Ico 0 L) =
            Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L) := by
          ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        rw [← hpre, measure_preimage_add_right]
      -- Combine disjoint intervals across `m ∈ Finset.Ico (-Mh) Mh`!
      have hdisj : Set.PairwiseDisjoint (Finset.Ico (-(Mh : ℤ)) (Mh : ℤ) : Set ℤ)
          (fun m => Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L)) := by
        intro m1 _ m2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro u ⟨_, h1⟩ ⟨_, h2⟩
        simp only [Set.mem_Ico] at h1 h2
        rcases Int.lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (m1 : ℝ) + 1 ≤ (m2 : ℝ) := by exact_mod_cast (by omega : m1 + 1 ≤ m2)
          nlinarith only [hle, h1.1, h2.2, L_pos]
        · have hle : (m2 : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast (by omega : m2 + 1 ≤ m1)
          nlinarith only [hle, h2.1, h1.2, L_pos]
      have hunion : (⋃ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L))) =
          Set.Icc (c - r) (c + r) := by
        ext u
        simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_inter_iff, Set.mem_Icc]
        constructor
        · rintro ⟨_, _, hu, _⟩; exact hu
        · intro hu
          set m : ℤ := -⌊u / L⌋
          have hf1 : (⌊u / L⌋ : ℝ) ≤ u / L := Int.floor_le _
          have hf2 : u / L < (⌊u / L⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          have hu_lo : -(m : ℝ) * L ≤ u := by
            have : -(m : ℝ) = (⌊u / L⌋ : ℝ) := by simp [m]
            rw [this]; exact (le_div_iff₀ L_pos).mp hf1
          have hu_hi : u < (-(m : ℝ) + 1) * L := by
            have : -(m : ℝ) = (⌊u / L⌋ : ℝ) := by simp [m]
            rw [this]; exact (div_lt_iff₀ L_pos).mp hf2
          have hu_abs : |u| ≤ R + 14 := by
            have := abs_le.mp hc_abs; rw [abs_le]; constructor <;> linarith only [hu.1, hu.2, this.1, this.2, hr_le_R]
          have hm_lo : -(Mh : ℤ) ≤ m := by
            by_contra hlt; push Not at hlt
            have hle : (m : ℝ) ≤ -(Mh : ℝ) - 1 := by exact_mod_cast (by omega : m ≤ -(Mh : ℤ) - 1)
            have h1 : ((Mh : ℝ) + 1) * L ≤ -(m : ℝ) * L := by nlinarith only [hle, L_pos]
            linarith only [h1, hu_lo, (abs_le.mp hu_abs).2, hMh_big, L_pos]
          have hm_hi : m < (Mh : ℤ) := by
            by_contra hge; push Not at hge
            have hle : (Mh : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
            have h1 : (-(m : ℝ) + 1) * L ≤ (-(Mh : ℝ) + 1) * L := by nlinarith only [hle, L_pos]
            linarith only [h1, hu_hi, (abs_le.mp hu_abs).1, hMh_big, L_pos]
          exact ⟨m, ⟨hm_lo, hm_hi⟩, hu, ⟨hu_lo, hu_hi⟩⟩
      have hfin : ∀ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          volume (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L)) ≠ ⊤ := by
        intro m _
        exact ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
      have hsum_vol : ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            (volume (Set.Icc (c - r) (c + r) ∩ Set.Ico (-(m : ℝ) * L) ((-(m : ℝ) + 1) * L))).toReal =
          2 * r := by
        rw [← ENNReal.toReal_sum hfin,
            ← measure_biUnion_finset hdisj (fun _ _ => measurableSet_Icc.inter measurableSet_Ico),
            hunion, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hr0])]
        ring
      rw [hsum_int, hsum_vol]
      unfold chordLen
      rw [max_eq_left (by linarith only [hy])]
      ring
  -- Step 3: Put Steps 1 and 2 together!
  unfold horizAvgBallCount
  have hint_layer : ∀ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ),
      ∀ i ∈ (blockCellSites ω n 0).toFinset,
      IntegrableOn (fun x0 : ℝ =>
        ∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
          if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0)
        (Set.Ico 0 L) volume := by
    intro n _ i _
    apply integrable_finsetSum; intro m _
    have hmeas : MeasurableSet {x0 : ℝ | distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2} := by
      have hcont : Continuous (fun x0 : ℝ => distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0)) := by
        unfold distSq normSq dot vsub; fun_prop
      exact (isClosed_le hcont continuous_const).measurableSet
    have hind : (fun x0 : ℝ => if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) =
        {x0 : ℝ | distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2}.indicator (fun _ => (1 : ℝ)) := by
      ext x0; by_cases h : distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 <;> simp [h]
    rw [hind]
    exact (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)).indicator hmeas
  rw [setIntegral_congr_fun measurableSet_Ico hball_sum,
      integral_finsetSum _ (fun n hn => integrable_finsetSum _ (hint_layer n hn)),
      Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  rw [integral_finsetSum _ (hint_layer n hn), Finset.mul_sum]
  have h1 : ∑ i ∈ (blockCellSites ω n 0).toFinset,
        (1 / L) * ∫ x0 in Set.Ico (0 : ℝ) L,
          (∑ m ∈ Finset.Ico (-(Mh : ℤ)) (Mh : ℤ),
            if distSq (sitePos ω ⟨i.blk, i.isD, i.layer, i.hlayer, m⟩) (x0, 0) ≤ R ^ 2 then (1 : ℝ) else 0) =
      ∑ i ∈ (blockCellSites ω n 0).toFinset, chordLen R (sitePos ω i).2 :=
    Finset.sum_congr rfl (fun i hi => hlayer_avg n i hi)
  rw [h1]
  unfold blockChordSum
  have hnd : (blockCellSites ω n 0).Nodup := by
    unfold blockCellSites
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)),
            (List.nodup_finRange _).map (fun a b h => Fin.ext (by simp at h; exact h)), ?_⟩
    intro u hu v hv huv
    simp only [List.mem_map] at hu hv
    rcases hu with ⟨_, _, rfl⟩; rcases hv with ⟨_, _, rfl⟩
    have := congrArg Site.isD huv; simp at this
  exact List.sum_toFinset _ hnd

/-- **Law of Total Variance**: averaging out the horizontal phase `x₀ ∈ [0, L)` only lowers
the ensemble variance: `bernoulliEnsembleVar R ≥ Var_ξ(horizAvgBallCount)`. -/
lemma bernoulliEnsembleVar_ge_marginal (R : ℝ) (hR : 0 ≤ R) :
    let M := numBlocksForR R
    let μ := bernoulliEnsembleMean R
    (∑ ξ : Fin (2 * M) → Bool, (horizAvgBallCount (extendSeq M ξ) R - μ) ^ 2) / (2 ^ (2 * M) : ℝ) ≤
    bernoulliEnsembleVar R := by
  dsimp only
  set M := numBlocksForR R
  set μ := bernoulliEnsembleMean R
  unfold bernoulliEnsembleVar
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro ξ _
  set ω := extendSeq M ξ
  set g := horizAvgBallCount ω R
  set f : ℝ → ℝ := fun x0 => (ballCount (Sigma7Packing ω) (x0, 0) R : ℝ)
  -- Show `f` is bounded & measurable on `Ico 0 L`, hence `f`, `(f - g)^2`, `(f - μ)^2` are `IntegrableOn`!
  obtain ⟨B, hB⟩ := ballCount_eq_sum_indicators ω L R (le_of_lt L_pos) hR
  have hfin_Ico : volume (Set.Ico (0 : ℝ) L) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  have hf_eq : Set.EqOn f (fun x0 : ℝ =>
      ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0)) (Set.Ico 0 L) := by
    intro x0 hx0
    simp only [Set.mem_Ico] at hx0
    exact hB (x0, 0) (abs_le.mpr ⟨by linarith [L_pos], le_of_lt hx0.2⟩) (by simp [le_of_lt L_pos])
  have hF_meas : Measurable (fun x0 : ℝ =>
      ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0)) := by
    apply Finset.measurable_sum; intro i _
    have hm : Measurable (fun x0 : ℝ => (x0, (0 : ℝ))) := measurable_id.prodMk measurable_const
    exact (measurable_const.indicator (measurableSet_closedDisk (sitePos ω i) R)).comp hm
  have hF_bnd : ∀ x0 : ℝ, ‖∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0)‖ ≤
      ((siteBox ω B).card : ℝ) := by
    intro x0
    have h0 : 0 ≤ ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0) :=
      Finset.sum_nonneg (fun i _ => by by_cases h : (x0, (0 : ℝ)) ∈ closedDisk (sitePos ω i) R <;> simp [h])
    have h1 : ∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0) ≤
        ((siteBox ω B).card : ℝ) := by
      calc _ ≤ ∑ _i ∈ siteBox ω B, (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => by by_cases h : (x0, (0 : ℝ)) ∈ closedDisk (sitePos ω i) R <;> simp [h])
        _ = ((siteBox ω B).card : ℝ) := by simp
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hf_int : IntegrableOn f (Set.Ico 0 L) volume :=
    (IntegrableOn.of_bound hfin_Ico hF_meas.aestronglyMeasurable ((siteBox ω B).card : ℝ)
      (ae_of_all _ hF_bnd)).congr_fun (fun x hx => (hf_eq hx).symm) measurableSet_Ico
  have hsq_int : IntegrableOn (fun x0 => (f x0 - μ) ^ 2) (Set.Ico 0 L) volume := by
    have hG_meas : Measurable (fun x0 : ℝ =>
        ((∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0)) - μ) ^ 2) :=
      (hF_meas.sub measurable_const).pow_const 2
    have hG_int : IntegrableOn (fun x0 : ℝ =>
        ((∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0)) - μ) ^ 2)
        (Set.Ico 0 L) volume :=
      IntegrableOn.of_bound hfin_Ico hG_meas.aestronglyMeasurable ((((siteBox ω B).card : ℝ) + |μ|) ^ 2)
        (ae_of_all _ (fun x0 => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb := hF_bnd x0; rw [Real.norm_eq_abs] at hb
          have t := abs_sub (∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0)) μ
          have habs : |∑ i ∈ siteBox ω B, (closedDisk (sitePos ω i) R).indicator (fun _ => (1 : ℝ)) (x0, 0) - μ| ≤
              ((siteBox ω B).card : ℝ) + |μ| := by linarith only [t, hb]
          have h1 := (abs_le.mp habs).1
          have h2 := (abs_le.mp habs).2
          nlinarith only [h1, h2]))
    exact hG_int.congr_fun (fun x hx => by simp only [hf_eq hx]) measurableSet_Ico
  have hlin1_int : IntegrableOn (fun x0 => 2 * (g - μ) * (f x0 - g)) (Set.Ico 0 L) volume :=
    (hf_int.sub (integrableOn_const hfin_Ico.ne)).const_mul (2 * (g - μ))
  have hlin_int : IntegrableOn (fun x0 => 2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2) (Set.Ico 0 L) volume :=
    hlin1_int.add (integrableOn_const hfin_Ico.ne)
  have hpt : ∀ x0 : ℝ, 2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2 ≤ (f x0 - μ) ^ 2 := by
    intro x0; nlinarith [sq_nonneg (f x0 - g)]
  have hint_le : ∫ x0 in Set.Ico 0 L, (2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2) ≤
      ∫ x0 in Set.Ico 0 L, (f x0 - μ) ^ 2 :=
    setIntegral_mono_on hlin_int hsq_int measurableSet_Ico (fun x0 _ => hpt x0)
  have heval : ∫ x0 in Set.Ico 0 L, (2 * (g - μ) * (f x0 - g) + (g - μ) ^ 2) = L * (g - μ) ^ 2 := by
    rw [integral_add hlin1_int (integrableOn_const hfin_Ico.ne),
        integral_const_mul, integral_sub hf_int (integrableOn_const hfin_Ico.ne),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
        measureReal_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (le_of_lt L_pos)]
    have hg_int : ∫ x0 in Set.Ico 0 L, f x0 = L * g := by
      unfold g horizAvgBallCount f
      field_simp [L_ne_zero]
    rw [hg_int]; ring
  rw [heval] at hint_le
  have h1 : (g - μ) ^ 2 = (1 / L) * (L * (g - μ) ^ 2) := by field_simp [L_ne_zero]
  rw [h1]
  exact mul_le_mul_of_nonneg_left hint_le (div_nonneg zero_le_one (le_of_lt L_pos))

private lemma sum_finRange_eq {m n : ℕ} (hmn : m = n) (f : Fin m → ℝ) (g : Fin n → ℝ)
    (hfg : ∀ (k : ℕ) (hm : k < m) (hn : k < n), f ⟨k, hm⟩ = g ⟨k, hn⟩) :
    ((List.finRange m).map f).sum = ((List.finRange n).map g).sum := by
  subst hmn
  congr 1; apply List.map_congr_left; intro k _; exact hfg k.val k.isLt k.isLt

private lemma blockChordSum_eq_shift (ω₁ ω₂ : ℤ → Bool) (R c : ℝ) (n : ℤ)
    (hω : ω₁ n = ω₂ n) (hY : blockBaseY ω₁ n = blockBaseY ω₂ n + c) :
    blockChordSum ω₁ R n =
    ((blockCellSites ω₂ n 0).map (fun i => chordLen R ((sitePos ω₂ i).2 + c))).sum := by
  unfold blockChordSum blockCellSites
  simp only [List.map_append, List.sum_append, List.map_map]
  have hH : blockH (ω₁ n) = blockH (ω₂ n) := congrArg blockH hω
  congr 1
  · refine sum_finRange_eq hH _ _ (fun k _ _ => ?_)
    dsimp only [Function.comp_apply]
    unfold sitePos; simp only [Bool.false_eq_true, ↓reduceIte, hY]; ring_nf
  · refine sum_finRange_eq hH _ _ (fun k _ _ => ?_)
    dsimp only [Function.comp_apply]
    unfold sitePos; simp only [↓reduceIte, hY, hω]; ring_nf

/-- **Uniform positive bit-flip sensitivity**: for `R ≥ 10⁸`, flipping ANY block `j < ⌊R / (2 h_B)⌋`
from Block A (`false`) to Block B (`true`) increases `horizAvgBallCount` by at least `R / 4`,
uniformly over ALL assignments `ξ` to the remaining blocks! -/
lemma horizAvgBallCount_flip_ge (R : ℝ) (hR : 100000000 ≤ R) :
    let M := numBlocksForR R
    ∀ (j : Fin (2 * M)), (j.val : ℝ) * hB ≤ R / 2 →
      ∀ (ξ : Fin (2 * M) → Bool),
        R / 4 ≤ horizAvgBallCount (extendSeq M (Function.update ξ j true)) R -
                horizAvgBallCount (extendSeq M (Function.update ξ j false)) R := by
  dsimp only
  set M := numBlocksForR R
  intro j hj ξ
  set ωT := extendSeq M (Function.update ξ j true)
  set ωF := extendSeq M (Function.update ξ j false)
  have hR0 : 0 ≤ R := by linarith
  have hhA4 : 4 < hA := hA_gt_four
  have hhB6 : 6 < hB := hB_gt_six
  have hhB7 : hB < 7 := hB_lt_seven
  have hL2 : 2 < L := L_gt_two
  have hL3 : L < 3 := L_lt_three
  have hj_lt_M : j.val < M := by
    have h1 : (Nat.ceil (R / hA) : ℝ) + 4 = (M : ℝ) := by unfold M numBlocksForR; push_cast; ring
    have h2 : R / hA ≤ (Nat.ceil (R / hA) : ℝ) := Nat.le_ceil _
    have h3 : (j.val : ℝ) < (M : ℝ) := by
      have : (j.val : ℝ) * hA ≤ (j.val : ℝ) * hB :=
        mul_le_mul_of_nonneg_left (le_of_lt hA_lt_hB) (Nat.cast_nonneg _)
      have : (j.val : ℝ) ≤ R / (2 * hA) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have : R / (2 * hA) ≤ R / hA := div_le_div_of_nonneg_left hR0 hA_pos (by linarith)
      linarith
    exact_mod_cast h3
  set Δh : ℝ := hB - hA
  have hΔh_pos : 0 < Δh := sub_pos.mpr hA_lt_hB
  have hΔh_lt3 : Δh < 3 := by unfold Δh; linarith
  -- Exact comparison of `ωT` and `ωF` at every `n : ℤ`!
  have hω_eq_ne : ∀ n : ℤ, n ≠ (j.val : ℤ) → ωT n = ωF n := by
    intro n hne
    unfold ωT ωF extendSeq
    split_ifs with h1 h2
    · have hne_fin : (⟨n.toNat, by omega⟩ : Fin (2 * M)) ≠ j := by
        intro heq; exact hne (by have := congrArg Fin.val heq; dsimp only at this; omega)
      simp [Function.update_of_ne hne_fin]
    · have hne_fin : (⟨M + (-1 - n).toNat, by omega⟩ : Fin (2 * M)) ≠ j := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      simp [Function.update_of_ne hne_fin]
    · rfl
  have hωT_j : ωT (j.val : ℤ) = true := by
    unfold ωT extendSeq
    have h1 : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (M : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast hj_lt_M⟩
    rw [dite_eq_left h1]
    have heq : (⟨(j.val : ℤ).toNat, by omega⟩ : Fin (2 * M)) = j := Fin.ext (by simp)
    rw [heq, Function.update_self]
  have hωF_j : ωF (j.val : ℤ) = false := by
    unfold ωF extendSeq
    have h1 : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < (M : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast hj_lt_M⟩
    rw [dite_eq_left h1]
    have heq : (⟨(j.val : ℤ).toNat, by omega⟩ : Fin (2 * M)) = j := Fin.ext (by simp)
    rw [heq, Function.update_self]
  -- Exact comparison of `blockBaseY ωT` and `blockBaseY ωF`:
  -- Equal for `n ≤ j`; shifted by `+ Δh` for `n > j`!
  have hY_le : ∀ n : ℤ, n ≤ (j.val : ℤ) → blockBaseY ωT n = blockBaseY ωF n := by
    intro n hn
    cases n with
    | ofNat k =>
      have hk : k ≤ j.val := Int.ofNat_le.mp hn
      clear hn
      induction k with
      | zero =>
        change blockBaseY ωT 0 = blockBaseY ωF 0
        rw [blockBaseY_zero, blockBaseY_zero]
      | succ k ih =>
        have hc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        have hne : Int.ofNat k ≠ (j.val : ℤ) := by change (k : ℤ) ≠ (j.val : ℤ); omega
        rw [hc, blockBaseY_succ, blockBaseY_succ, ih (by omega), hω_eq_ne _ hne]
    | negSucc k =>
      clear hn
      induction k with
      | zero =>
        have h1 : Int.negSucc 0 = (0 : ℤ) - 1 := rfl
        rw [h1, blockBaseY_pred, blockBaseY_pred, blockBaseY_zero, blockBaseY_zero, hω_eq_ne _ (by omega)]
      | succ k ih =>
        have h1 : Int.negSucc (k + 1) = Int.negSucc k - 1 := by omega
        rw [h1, blockBaseY_pred, blockBaseY_pred, ih, hω_eq_ne _ (by omega)]
  have hY_gt : ∀ n : ℤ, (j.val : ℤ) < n → blockBaseY ωT n = blockBaseY ωF n + Δh := by
    intro n hn
    obtain ⟨d, hd⟩ := Int.exists_add_of_le (show (j.val : ℤ) + 1 ≤ n by omega)
    rw [hd]; clear hd hn
    induction d with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      rw [blockBaseY_succ, blockBaseY_succ, hY_le _ le_rfl, hωT_j, hωF_j]
      change blockBaseY ωF (j.val : ℤ) + hB = blockBaseY ωF (j.val : ℤ) + hA + (hB - hA)
      ring
    | succ d ih =>
      have hc : (j.val : ℤ) + 1 + ↑(d + 1) = ((j.val : ℤ) + 1 + ↑d) + 1 := by push_cast; ring
      rw [hc, blockBaseY_succ, blockBaseY_succ, ih, hω_eq_ne _ (by omega)]
      ring
  -- Rewrite difference using `horizAvgBallCount_eq_sum_chords` and split `Ico (-M) M` into `< j`, `= j`, `> j`!
  rw [horizAvgBallCount_eq_sum_chords ωT R hR0 M le_rfl,
      horizAvgBallCount_eq_sum_chords ωF R hR0 M le_rfl,
      ← Finset.sum_sub_distrib]
  have hdiff_lt : ∀ n : ℤ, n < (j.val : ℤ) → blockChordSum ωT R n - blockChordSum ωF R n = 0 := by
    intro n hn
    have hωn := hω_eq_ne n (ne_of_lt hn)
    have hYn : blockBaseY ωT n = blockBaseY ωF n + 0 := by rw [add_zero]; exact hY_le n (le_of_lt hn)
    have h1 : blockChordSum ωT R n = blockChordSum ωF R n := by
      rw [blockChordSum_eq_shift ωT ωF R 0 n hωn hYn]
      simp only [add_zero]; rfl
    linarith only [h1]
  have hsplit_sum :
      ∑ n ∈ Finset.Ico (-(M : ℤ)) (M : ℤ), (blockChordSum ωT R n - blockChordSum ωF R n) =
      (blockChordSum ωT R (j.val : ℤ) - blockChordSum ωF R (j.val : ℤ)) -
      ∑ n ∈ Finset.Ico ((j.val : ℤ) + 1) (M : ℤ), (blockChordSum ωF R n - blockChordSum ωT R n) := by
    have hU1 : Finset.Ico (-(M : ℤ)) (M : ℤ) =
        Finset.Ico (-(M : ℤ)) (j.val : ℤ) ∪
        insert (j.val : ℤ) (Finset.Ico ((j.val : ℤ) + 1) (M : ℤ)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
    have hD1 : Disjoint (Finset.Ico (-(M : ℤ)) (j.val : ℤ))
        (insert (j.val : ℤ) (Finset.Ico ((j.val : ℤ) + 1) (M : ℤ))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_insert] at hx1 hx2; omega
    rw [hU1, Finset.sum_union hD1, Finset.sum_insert (by simp),
        Finset.sum_eq_zero (fun n hn => hdiff_lt n (Finset.mem_Ico.mp hn).2), zero_add]
    have hneg : ∑ n ∈ Finset.Ico ((j.val : ℤ) + 1) (M : ℤ), (blockChordSum ωT R n - blockChordSum ωF R n) =
        -∑ n ∈ Finset.Ico ((j.val : ℤ) + 1) (M : ℤ), (blockChordSum ωF R n - blockChordSum ωT R n) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro n _; ring
    linarith
  rw [hsplit_sum]
  set Yj : ℝ := blockBaseY ωF (j.val : ℤ)
  have hYj_nonneg : 0 ≤ Yj := by
    have := blockBaseY_add_nat_ge ωF 0 j.val
    simp only [zero_add, blockBaseY_zero, sub_zero] at this
    linarith [mul_nonneg (Nat.cast_nonneg j.val) (le_of_lt hA_pos)]
  have hYj_le : Yj ≤ R / 2 := by
    have := blockBaseY_add_nat_le ωF 0 j.val
    simp only [zero_add, blockBaseY_zero, sub_zero] at this
    linarith
  -- Part A: Lower bound on block `j`: `≥ 6 * chordLen R Yj - 18 * (chordLen R Yj - chordLen R (Yj + hB))`!
  have hblk_j :
      6 * chordLen R Yj - 18 * (chordLen R Yj - chordLen R (Yj + hB)) ≤
      blockChordSum ωT R (j.val : ℤ) - blockChordSum ωF R (j.val : ℤ) := by
    have hlist_bounds : ∀ (ω : ℤ → Bool) (n : ℤ) (lo hi : ℝ),
        (∀ i ∈ blockCellSites ω n 0, lo ≤ chordLen R (sitePos ω i).2 ∧ chordLen R (sitePos ω i).2 ≤ hi) →
        ((2 * blockH (ω n) : ℕ) : ℝ) * lo ≤ blockChordSum ω R n ∧
        blockChordSum ω R n ≤ ((2 * blockH (ω n) : ℕ) : ℝ) * hi := by
      intro ω n lo hi h
      have hlen : ((blockCellSites ω n 0).length : ℝ) = ((2 * blockH (ω n) : ℕ) : ℝ) := by
        unfold blockCellSites; simp; ring
      have haux : ∀ (l : List (Site ω)),
          (∀ i ∈ l, lo ≤ chordLen R (sitePos ω i).2 ∧ chordLen R (sitePos ω i).2 ≤ hi) →
          (l.length : ℝ) * lo ≤ (l.map (fun i => chordLen R (sitePos ω i).2)).sum ∧
          (l.map (fun i => chordLen R (sitePos ω i).2)).sum ≤ (l.length : ℝ) * hi := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have ha := hl a (List.mem_cons_self ..)
          have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          constructor <;> linarith
      have := haux (blockCellSites ω n 0) h
      unfold blockChordSum; rwa [hlen] at this
    have hT_ge : 18 * chordLen R (Yj + hB) ≤ blockChordSum ωT R (j.val : ℤ) := by
      have h := (hlist_bounds ωT (j.val : ℤ) (chordLen R (Yj + hB)) (chordLen R Yj) (fun i hi => by
        have hy := sitePos_y_in_block ωT i
        have hib : i.blk = (j.val : ℤ) := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        rw [hib, blockBaseY_succ, hY_le _ le_rfl, hωT_j] at hy
        change Yj ≤ (sitePos ωT i).2 ∧ (sitePos ωT i).2 < Yj + hB at hy
        exact ⟨chordLen_antitoneOn R (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hy.1]))
                 (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hB_pos])) (le_of_lt hy.2),
               chordLen_antitoneOn R (Set.mem_Ici.mpr hYj_nonneg)
                 (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hy.1])) hy.1⟩)).1
      rw [hωT_j] at h; unfold blockH at h; norm_num at h; exact h
    have hF_le : blockChordSum ωF R (j.val : ℤ) ≤ 12 * chordLen R Yj := by
      have h := (hlist_bounds ωF (j.val : ℤ) (chordLen R (Yj + hA)) (chordLen R Yj) (fun i hi => by
        have hy := sitePos_y_in_block ωF i
        have hib : i.blk = (j.val : ℤ) := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        rw [hib, blockBaseY_succ, hωF_j] at hy
        change Yj ≤ (sitePos ωF i).2 ∧ (sitePos ωF i).2 < Yj + hA at hy
        exact ⟨chordLen_antitoneOn R (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hy.1]))
                 (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hA_pos])) (le_of_lt hy.2),
               chordLen_antitoneOn R (Set.mem_Ici.mpr hYj_nonneg)
                 (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, hy.1])) hy.1⟩)).2
      rw [hωF_j] at h; unfold blockH at h; norm_num at h; exact h
    linarith only [hT_ge, hF_le]
  -- Part B: Upper bound on shifted blocks `n ∈ Ico (j+1) M`:
  -- `∑_{n > j} (blockChordSum ωF R n - blockChordSum ωT R n) ≤ (18 / hB) * Δh * chordLen R Yj + 500 * √R`!
  have hshift_upper :
      ∑ n ∈ Finset.Ico ((j.val : ℤ) + 1) (M : ℤ), (blockChordSum ωF R n - blockChordSum ωT R n) ≤
      (18 / hB) * Δh * chordLen R Yj + 500 * Real.sqrt R := by
    -- Express `blockChordSum ωF R n - blockChordSum ωT R n` explicitly as layer sum of `f(y) - f(y + Δh)`!
    have hblk_diff : ∀ n : ℤ, (j.val : ℤ) < n →
        blockChordSum ωF R n - blockChordSum ωT R n =
        ((blockCellSites ωF n 0).map (fun i =>
          chordLen R (sitePos ωF i).2 - chordLen R ((sitePos ωF i).2 + Δh))).sum := by
      intro n hn
      have hωn := hω_eq_ne n (ne_of_gt hn)
      have hYn := hY_gt n hn
      have hT_eq : blockChordSum ωT R n =
          ((blockCellSites ωF n 0).map (fun i => chordLen R ((sitePos ωF i).2 + Δh))).sum :=
        blockChordSum_eq_shift ωT ωF R Δh n hωn hYn
      rw [hT_eq]; unfold blockChordSum
      have hsub_list : ∀ (l : List (Site ωF)) (f1 f2 : Site ωF → ℝ),
          (l.map f1).sum - (l.map f2).sum = (l.map (fun i => f1 i - f2 i)).sum := by
        intro l f1 f2; induction l with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons]; linarith
      exact hsub_list _ _ _
    -- Find cut index `ncut`: all `n ∈ [j+1, ncut)` satisfy `Y_{n+1} + hB + Δh ≤ R`!
    have hcut_ex : ∃ ncut : ℤ, (j.val : ℤ) + 1 ≤ ncut ∧ ncut ≤ (M : ℤ) ∧
        (∀ n : ℤ, (j.val : ℤ) + 1 ≤ n → n < ncut → blockBaseY ωF (n + 1) + hB + Δh ≤ R) ∧
        (ncut < (M : ℤ) → R < blockBaseY ωF (ncut + 1) + hB + Δh) := by
      -- Walk upward from `j + 1` to `M`
      have hwalk : ∀ d : ℕ, ∀ a : ℤ, (j.val : ℤ) + 1 ≤ a →
          (∀ n : ℤ, (j.val : ℤ) + 1 ≤ n → n < a → blockBaseY ωF (n + 1) + hB + Δh ≤ R) →
          ∃ ncut : ℤ, a ≤ ncut ∧ ncut ≤ a + d ∧
            (∀ n : ℤ, (j.val : ℤ) + 1 ≤ n → n < ncut → blockBaseY ωF (n + 1) + hB + Δh ≤ R) ∧
            (ncut < a + d → R < blockBaseY ωF (ncut + 1) + hB + Δh) := by
        intro d
        induction d with
        | zero => intro a _ h; exact ⟨a, le_rfl, by omega, h, fun hlt => by omega⟩
        | succ d ih =>
          intro a ha h
          by_cases hstep : blockBaseY ωF (a + 1) + hB + Δh ≤ R
          · have hnext : ∀ n : ℤ, (j.val : ℤ) + 1 ≤ n → n < a + 1 → blockBaseY ωF (n + 1) + hB + Δh ≤ R := by
              intro n hn1 hn2
              rcases lt_or_eq_of_le (show n ≤ a by omega) with hlt | rfl
              · exact h n hn1 hlt
              · exact hstep
            obtain ⟨ncut, h1, h2, h3, h4⟩ := ih (a + 1) (by omega) hnext
            exact ⟨ncut, by omega, by omega, h3, fun hlt => h4 (by omega)⟩
          · exact ⟨a, le_rfl, by omega, h, fun _ => not_le.mp hstep⟩
      have hcast : ((j.val : ℤ) + 1) + ↑(M - (j.val + 1)) = (M : ℤ) := by omega
      obtain ⟨ncut, h1, h2, h3, h4⟩ := hwalk (M - (j.val + 1)) ((j.val : ℤ) + 1) le_rfl (fun _ h1 h2 => by omega)
      rw [hcast] at h2 h4
      exact ⟨ncut, h1, h2, h3, h4⟩
    rcases hcut_ex with ⟨ncut, hncut_lo, hncut_hi, hbulk_cond, htail_cond⟩
    -- Split `Ico (j+1) M` at `ncut`!
    have hU : Finset.Ico ((j.val : ℤ) + 1) (M : ℤ) =
        Finset.Ico ((j.val : ℤ) + 1) ncut ∪ Finset.Ico ncut (M : ℤ) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hD : Disjoint (Finset.Ico ((j.val : ℤ) + 1) ncut) (Finset.Ico ncut (M : ℤ)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hU, Finset.sum_union hD]
    -- Bulk sum bound via continuous interval integral telescoping!
    have hcont_chord : Continuous (chordLen R) := by
      unfold chordLen
      exact continuous_const.mul (Real.continuous_sqrt.comp ((continuous_const.sub (continuous_pow 2)).max continuous_const))
    have hratio : ∀ b : Bool, ((2 * blockH b : ℕ) : ℝ) / blockHeight b ≤ 18 / hB := by
      intro b; cases b
      · change (12 : ℝ) / hA ≤ 18 / hB
        rw [div_le_div_iff₀ hA_pos hB_pos, hA_eq, hB_eq]
        rw [show (12 : ℝ) * (s3 * (7 + 2 * s2) / s7) = (12 * s3 * (7 + 2 * s2)) / s7 by ring,
            show (18 : ℝ) * (s3 * (4 + 2 * s2) / s7) = (18 * s3 * (4 + 2 * s2)) / s7 by ring,
            div_le_div_iff_of_pos_right s7_pos]
        nlinarith only [s2_bounds.1, s3_pos]
      · change (18 : ℝ) / hB ≤ 18 / hB; exact le_rfl
    have hbulk_block : ∀ n ∈ Finset.Ico ((j.val : ℤ) + 1) ncut,
        blockChordSum ωF R n - blockChordSum ωT R n ≤
        (18 / hB) * ∫ t in (blockBaseY ωF n)..(blockBaseY ωF (n + 1)),
          (chordLen R (t + hB) - chordLen R (t + hB + Δh)) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      rw [hblk_diff n (by omega)]
      have hYn_ge : 0 ≤ blockBaseY ωF n := le_trans hYj_nonneg (blockBaseY_mono ωF (by omega))
      have hcond := hbulk_cond n hn.1 hn.2
      have hpt_le : ∀ i ∈ blockCellSites ωF n 0,
          chordLen R (sitePos ωF i).2 - chordLen R ((sitePos ωF i).2 + Δh) ≤
          chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh) := by
        intro i hi
        have hib : i.blk = n := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        have hy := sitePos_y_in_block ωF i; rw [hib] at hy
        exact chordLen_diff_mono (le_of_lt hΔh_pos) (le_trans hYn_ge hy.1) (le_of_lt hy.2) (by linarith [hB_pos])
      have hlist_le : ((blockCellSites ωF n 0).map (fun i =>
            chordLen R (sitePos ωF i).2 - chordLen R ((sitePos ωF i).2 + Δh))).sum ≤
          ((2 * blockH (ωF n) : ℕ) : ℝ) *
            (chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh)) := by
        have hlen : ((blockCellSites ωF n 0).length : ℝ) = ((2 * blockH (ωF n) : ℕ) : ℝ) := by
          unfold blockCellSites; simp; ring
        have := list_sum_le_const_mul_length (blockCellSites ωF n 0) _ _ hpt_le
        rwa [hlen] at this
      have hint_ge :
          blockHeight (ωF n) * (chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh)) ≤
          ∫ t in (blockBaseY ωF n)..(blockBaseY ωF (n + 1)),
            (chordLen R (t + hB) - chordLen R (t + hB + Δh)) := by
        have hlo_le_hi : blockBaseY ωF n ≤ blockBaseY ωF (n + 1) := by
          rw [blockBaseY_succ]; linarith [blockHeight_pos (ωF n)]
        have hci : IntervalIntegrable (fun t => chordLen R (t + hB) - chordLen R (t + hB + Δh))
            volume (blockBaseY ωF n) (blockBaseY ωF (n + 1)) :=
          ((hcont_chord.comp (continuous_id.add continuous_const)).sub
           (hcont_chord.comp ((continuous_id.add continuous_const).add continuous_const))).intervalIntegrable _ _
        have hconst_int : ∫ _t in (blockBaseY ωF n)..(blockBaseY ωF (n + 1)),
            (chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh)) =
            blockHeight (ωF n) * (chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, blockBaseY_succ]; ring
        rw [← hconst_int]
        apply intervalIntegral.integral_mono_on hlo_le_hi intervalIntegrable_const hci
        intro t ht
        have htb : blockBaseY ωF (n + 1) ≤ t + hB := by
          rw [blockBaseY_succ]; linarith [ht.1, blockHeight_le_hB (ωF n)]
        exact chordLen_diff_mono (le_of_lt hΔh_pos)
          (le_trans hYn_ge hlo_le_hi) htb (by linarith [ht.2])
      have hdiff_nonneg : 0 ≤ chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh) := by
        have hYn1_ge : 0 ≤ blockBaseY ωF (n + 1) := by
          rw [blockBaseY_succ]; linarith only [hYn_ge, blockHeight_pos (ωF n)]
        have hYn1_le : blockBaseY ωF (n + 1) ≤ blockBaseY ωF (n + 1) + Δh := by linarith only [hΔh_pos]
        have hanti := chordLen_antitoneOn R (Set.mem_Ici.mpr hYn1_ge)
          (Set.mem_Ici.mpr (by linarith only [hYn1_ge, hΔh_pos])) hYn1_le
        linarith only [hanti]
      have hInt_nonneg : 0 ≤ ∫ t in (blockBaseY ωF n)..(blockBaseY ωF (n + 1)),
          (chordLen R (t + hB) - chordLen R (t + hB + Δh)) :=
        le_trans (mul_nonneg (le_of_lt (blockHeight_pos (ωF n))) hdiff_nonneg) hint_ge
      calc ((blockCellSites ωF n 0).map (fun i =>
              chordLen R (sitePos ωF i).2 - chordLen R ((sitePos ωF i).2 + Δh))).sum
          ≤ ((2 * blockH (ωF n) : ℕ) : ℝ) *
              (chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh)) := hlist_le
        _ = (((2 * blockH (ωF n) : ℕ) : ℝ) / blockHeight (ωF n)) *
              (blockHeight (ωF n) * (chordLen R (blockBaseY ωF (n + 1)) - chordLen R (blockBaseY ωF (n + 1) + Δh))) := by
            field_simp [ne_of_gt (blockHeight_pos (ωF n))]
        _ ≤ (18 / hB) * ∫ t in (blockBaseY ωF n)..(blockBaseY ωF (n + 1)),
              (chordLen R (t + hB) - chordLen R (t + hB + Δh)) :=
            mul_le_mul (hratio (ωF n)) hint_ge
              (mul_nonneg (le_of_lt (blockHeight_pos (ωF n))) hdiff_nonneg) (by positivity)
    have hbulk_sum :
        ∑ n ∈ Finset.Ico ((j.val : ℤ) + 1) ncut, (blockChordSum ωF R n - blockChordSum ωT R n) ≤
        (18 / hB) * Δh * chordLen R Yj := by
      refine le_trans (Finset.sum_le_sum hbulk_block) ?_
      rw [← Finset.mul_sum]
      -- Telescope the interval integrals from `blockBaseY ωF (j+1)` to `blockBaseY ωF ncut`!
      set g_int : ℝ → ℝ := fun t => chordLen R (t + hB) - chordLen R (t + hB + Δh)
      have hg_cont : Continuous g_int :=
        (hcont_chord.comp (continuous_id.add continuous_const)).sub
        (hcont_chord.comp ((continuous_id.add continuous_const).add continuous_const))
      have htele_int :
          ∑ n ∈ Finset.Ico ((j.val : ℤ) + 1) ncut,
            ∫ t in (blockBaseY ωF n)..(blockBaseY ωF (n + 1)), g_int t =
          ∫ t in (blockBaseY ωF ((j.val : ℤ) + 1))..(blockBaseY ωF ncut), g_int t := by
        obtain ⟨d, hd⟩ := Int.exists_add_of_le hncut_lo
        rw [hd]; clear hd hncut_lo hncut_hi hbulk_cond htail_cond hU hD hbulk_block
        induction d with
        | zero => simp
        | succ d ih =>
          have hc : (j.val : ℤ) + 1 + ↑(d + 1) = ((j.val : ℤ) + 1 + ↑d) + 1 := by push_cast; ring
          have hIco : Finset.Ico ((j.val : ℤ) + 1) (((j.val : ℤ) + 1 + ↑d) + 1) =
              insert ((j.val : ℤ) + 1 + ↑d) (Finset.Ico ((j.val : ℤ) + 1) ((j.val : ℤ) + 1 + ↑d)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hc, hIco, Finset.sum_insert (by simp), ih, add_comm]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
      rw [htele_int]
      set a := blockBaseY ωF ((j.val : ℤ) + 1)
      set b := blockBaseY ωF ncut
      have hab : a ≤ b := blockBaseY_mono ωF hncut_lo
      have hshift_eq : ∫ t in a..b, g_int t =
          (∫ u in (a + hB)..(a + hB + Δh), chordLen R u) -
          (∫ u in (b + hB)..(b + hB + Δh), chordLen R u) := by
        have h1 : ∫ t in a..b, g_int t =
            (∫ t in a..b, chordLen R (t + hB)) - (∫ t in a..b, chordLen R (t + (hB + Δh))) := by
          unfold g_int
          simp_rw [add_assoc]
          exact intervalIntegral.integral_sub
            ((hcont_chord.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
            ((hcont_chord.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)
        rw [h1, intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
        have hadd1 : (∫ u in (a + hB)..(a + hB + Δh), chordLen R u) +
            (∫ u in (a + hB + Δh)..(b + hB + Δh), chordLen R u) =
            ∫ u in (a + hB)..(b + hB + Δh), chordLen R u :=
          intervalIntegral.integral_add_adjacent_intervals
            (hcont_chord.intervalIntegrable _ _) (hcont_chord.intervalIntegrable _ _)
        have hadd2 : (∫ u in (a + hB)..(b + hB), chordLen R u) +
            (∫ u in (b + hB)..(b + hB + Δh), chordLen R u) =
            ∫ u in (a + hB)..(b + hB + Δh), chordLen R u :=
          intervalIntegral.integral_add_adjacent_intervals
            (hcont_chord.intervalIntegrable _ _) (hcont_chord.intervalIntegrable _ _)
        have heq1 : a + (hB + Δh) = a + hB + Δh := by ring
        have heq2 : b + (hB + Δh) = b + hB + Δh := by ring
        rw [heq1, heq2]; linarith only [hadd1, hadd2]
      have hdrop : 0 ≤ ∫ u in (b + hB)..(b + hB + Δh), chordLen R u :=
        intervalIntegral.integral_nonneg (by linarith only [hΔh_pos]) (fun u _ => chordLen_nonneg R u)
      have htop : ∫ u in (a + hB)..(a + hB + Δh), chordLen R u ≤ Δh * chordLen R Yj := by
        have hconst : ∫ _u in (a + hB)..(a + hB + Δh), chordLen R Yj = Δh * chordLen R Yj := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [← hconst]
        apply intervalIntegral.integral_mono_on (by linarith only [hΔh_pos]) (hcont_chord.intervalIntegrable _ _)
          intervalIntegrable_const
        intro u hu
        have ha_ge : Yj ≤ a := blockBaseY_mono ωF (by omega)
        exact chordLen_antitoneOn R (Set.mem_Ici.mpr hYj_nonneg)
          (Set.mem_Ici.mpr (by linarith only [hYj_nonneg, ha_ge, hu.1, hB_pos]))
          (by linarith only [ha_ge, hu.1, hB_pos])
      have hle : ∫ t in a..b, g_int t ≤ Δh * chordLen R Yj := by linarith only [hshift_eq, hdrop, htop]
      have hpos18 : 0 ≤ 18 / hB := div_nonneg (by norm_num) (le_of_lt hB_pos)
      calc (18 / hB) * ∫ t in a..b, g_int t ≤ (18 / hB) * (Δh * chordLen R Yj) :=
            mul_le_mul_of_nonneg_left hle hpos18
        _ = (18 / hB) * Δh * chordLen R Yj := by ring
    -- Tail sum bound: at most 4 blocks in `[ncut, M)` have `Y_n < R`, each contributing `≤ 18 * 6 √R`!
    have htail_sum :
        ∑ n ∈ Finset.Ico ncut (M : ℤ), (blockChordSum ωF R n - blockChordSum ωT R n) ≤
        500 * Real.sqrt R := by
      by_cases hfull : ncut = (M : ℤ)
      · subst hfull; simp
      have hncut_lt : ncut < (M : ℤ) := lt_of_le_of_ne hncut_hi hfull
      have hY_ncut_big : R - 2 * hB - Δh < blockBaseY ωF ncut := by
        have h1 := htail_cond hncut_lt
        rw [blockBaseY_succ] at h1
        linarith [blockHeight_le_hB (ωF ncut)]
      have hterm_zero : ∀ n ∈ Finset.Ico ncut (M : ℤ), ncut + 5 ≤ n →
          blockChordSum ωF R n - blockChordSum ωT R n = 0 := by
        intro n hn hbig
        rw [hblk_diff n (by simp only [Finset.mem_Ico] at hn; omega)]
        have hYn_ge_R : R ≤ blockBaseY ωF n := by
          have h1 := blockBaseY_add_nat_ge ωF ncut (n - ncut).toNat
          have hc : ncut + ↑((n - ncut).toNat) = n := by omega
          rw [hc] at h1
          have h5 : (5 : ℝ) ≤ ((n - ncut).toNat : ℝ) := by exact_mod_cast (by omega : 5 ≤ (n - ncut).toNat)
          nlinarith
        have hzero_list : ∀ (l : List (Site ωF)),
            (∀ i ∈ l, R ≤ (sitePos ωF i).2) →
            (l.map (fun i => chordLen R (sitePos ωF i).2 - chordLen R ((sitePos ωF i).2 + Δh))).sum = 0 := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons, ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]
            have ha := hl a (List.mem_cons_self ..)
            rw [chordLen_eq_zero_of_abs_ge hR0 (by rw [abs_of_nonneg (by linarith)]; exact ha),
                chordLen_eq_zero_of_abs_ge hR0 (by rw [abs_of_nonneg (by linarith)]; linarith)]
            ring
        apply hzero_list; intro i hi
        have hib : i.blk = n := by
          unfold blockCellSites at hi
          simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
          rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        have hy := sitePos_y_in_block ωF i; rw [hib] at hy; linarith
      have hterm_le : ∀ n ∈ Finset.Ico ncut (M : ℤ),
          blockChordSum ωF R n - blockChordSum ωT R n ≤
          if n < ncut + 5 then 100 * Real.sqrt R else 0 := by
        intro n hn
        split_ifs with hlt
        · rw [hblk_diff n (by simp only [Finset.mem_Ico] at hn; omega)]
          have hYn_ge : R - 2 * hB - Δh ≤ blockBaseY ωF n :=
            le_trans (le_of_lt hY_ncut_big) (blockBaseY_mono ωF (Finset.mem_Ico.mp hn).1)
          have hpt : ∀ i ∈ blockCellSites ωF n 0,
              chordLen R (sitePos ωF i).2 - chordLen R ((sitePos ωF i).2 + Δh) ≤ 5 * Real.sqrt R := by
            intro i hi
            have hib : i.blk = n := by
              unfold blockCellSites at hi
              simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hi
              rcases hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
            have hy := sitePos_y_in_block ωF i; rw [hib] at hy
            have hy_ge : R - 17 ≤ (sitePos ωF i).2 := by linarith
            have hchord_le : chordLen R (sitePos ωF i).2 ≤ 5 * Real.sqrt R := by
              unfold chordLen
              have hsq : max (R ^ 2 - (sitePos ωF i).2 ^ 2) 0 ≤ 36 * R := by
                apply max_le _ (by linarith)
                nlinarith
              have hrt : Real.sqrt (max (R ^ 2 - (sitePos ωF i).2 ^ 2) 0) ≤ 6 * Real.sqrt R := by
                calc Real.sqrt (max (R ^ 2 - (sitePos ωF i).2 ^ 2) 0)
                    ≤ Real.sqrt (36 * R) := Real.sqrt_le_sqrt hsq
                  _ = Real.sqrt 36 * Real.sqrt R := Real.sqrt_mul (by norm_num) R
                  _ = 6 * Real.sqrt R := by
                      have : Real.sqrt 36 = 6 := by
                        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                      rw [this]
              have h2L : 2 / L ≤ 5 / 6 := by
                rw [div_le_div_iff₀ L_pos (by norm_num)]
                unfold L; linarith [s7_bounds.1]
              have hrt0 := Real.sqrt_nonneg (max (R ^ 2 - (sitePos ωF i).2 ^ 2) 0)
              nlinarith [Real.sqrt_nonneg R]
            linarith [chordLen_nonneg R ((sitePos ωF i).2 + Δh)]
          have hlen : ((blockCellSites ωF n 0).length : ℝ) ≤ 18 := by
            exact_mod_cast (by unfold blockCellSites; simp; have := blockH_le_nine (ωF n); omega :
              (blockCellSites ωF n 0).length ≤ 18)
          have h1 := list_sum_le_const_mul_length (blockCellSites ωF n 0) _ _ hpt
          nlinarith [Real.sqrt_nonneg R]
        · rw [hterm_zero n hn (by omega)]
      refine le_trans (Finset.sum_le_sum hterm_le) ?_
      have hfilt : ∑ n ∈ Finset.Ico ncut (M : ℤ), (if n < ncut + 5 then 100 * Real.sqrt R else 0) =
          (((Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5)).card : ℝ) * (100 * Real.sqrt R) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hfilt]
      have hcard5 : ((Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5)).card ≤ 5 := by
        have hsub : (Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5) ⊆
            Finset.Ico ncut (ncut + 5) := by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢; omega
        calc _ ≤ (Finset.Ico ncut (ncut + 5)).card := Finset.card_le_card hsub
          _ = 5 := by rw [Int.card_Ico]; norm_num
      have hcard5r : (((Finset.Ico ncut (M : ℤ)).filter (fun n => n < ncut + 5)).card : ℝ) ≤ 5 := by
        exact_mod_cast hcard5
      nlinarith [Real.sqrt_nonneg R]
    linarith
  -- Part C: Combine Parts A and B with crisp numerical bounds!
  -- `6 - 18 * Δh / hB > 1 / 2`, `chordLen R Yj > (6 / 10) * R`, block-j slope error `< 300`, `500 √R ≤ 0.05 R`!
  have hcoeff : (1 : ℝ) / 2 ≤ 6 - (18 / hB) * Δh := by
    have hre : (18 / hB) * Δh = 54 / (7 + 2 * s2) := by
      unfold Δh; rw [hA_eq, hB_eq]
      have hden : 7 + 2 * s2 ≠ 0 := by linarith only [s2_pos]
      have hs3 := s3_ne_zero; have hs7 := s7_ne_zero
      field_simp [hden, hs3, hs7]; ring
    rw [hre]
    have hle : 54 / (7 + 2 * s2) ≤ 11 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [s2_pos]) (by norm_num)]
      linarith only [s2_bounds.1]
    linarith only [hle]
  have hchord_Yj : (64 / 100 : ℝ) * R ≤ chordLen R Yj := by
    unfold chordLen
    have h1 : (3 / 4 : ℝ) * R ^ 2 ≤ R ^ 2 - Yj ^ 2 := by nlinarith only [hYj_nonneg, hYj_le]
    have h2 : (3 / 4 : ℝ) * R ^ 2 ≤ max (R ^ 2 - Yj ^ 2) 0 := le_trans h1 (le_max_left _ _)
    have hrt : (86 / 100 : ℝ) * R ≤ Real.sqrt (max (R ^ 2 - Yj ^ 2) 0) := by
      calc (86 / 100 : ℝ) * R = Real.sqrt (((86 / 100 : ℝ) * R) ^ 2) := (Real.sqrt_sq (by linarith only [hR0])).symm
        _ ≤ Real.sqrt (max (R ^ 2 - Yj ^ 2) 0) := Real.sqrt_le_sqrt (by nlinarith only [h2, sq_nonneg R])
    have h2L : (3 / 4 : ℝ) ≤ 2 / L := by
      rw [div_le_div_iff₀ (by norm_num) L_pos]; unfold L; linarith only [s7_bounds.2]
    nlinarith only [hrt, h2L, hR0, Real.sqrt_nonneg (max (R ^ 2 - Yj ^ 2) 0)]
  have hslope_j : chordLen R Yj - chordLen R (Yj + hB) ≤ 20 := by
    unfold chordLen
    have ha1 : 0 ≤ R ^ 2 - Yj ^ 2 := by nlinarith only [hYj_nonneg, hYj_le]
    have ha2 : 0 ≤ R ^ 2 - (Yj + hB) ^ 2 := by nlinarith only [hYj_nonneg, hYj_le, hhB7, hB_pos, hR]
    rw [max_eq_left ha1, max_eq_left ha2, ← mul_sub]
    have hden_ge : R ≤ Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) := by
      have h1 : (R / 2) ^ 2 ≤ R ^ 2 - Yj ^ 2 := by nlinarith only [hYj_nonneg, hYj_le]
      have h2 : (R / 2) ^ 2 ≤ R ^ 2 - (Yj + hB) ^ 2 := by nlinarith only [hYj_nonneg, hYj_le, hhB7, hB_pos, hR]
      have s1 : R / 2 ≤ Real.sqrt (R ^ 2 - Yj ^ 2) := by
        rw [← Real.sqrt_sq (by linarith only [hR0] : 0 ≤ R / 2)]; exact Real.sqrt_le_sqrt h1
      have s2 : R / 2 ≤ Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) := by
        rw [← Real.sqrt_sq (by linarith only [hR0] : 0 ≤ R / 2)]; exact Real.sqrt_le_sqrt h2
      linarith only [s1, s2]
    have hden_pos : 0 < Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) := by
      linarith only [hden_ge, hR]
    have hrat : Real.sqrt (R ^ 2 - Yj ^ 2) - Real.sqrt (R ^ 2 - (Yj + hB) ^ 2) =
        (2 * Yj * hB + hB ^ 2) / (Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2)) := by
      rw [eq_div_iff (ne_of_gt hden_pos)]
      have s1 := Real.sq_sqrt ha1; have s2 := Real.sq_sqrt ha2; nlinarith only [s1, s2]
    rw [hrat]
    have hnum_le : 2 * Yj * hB + hB ^ 2 ≤ 10 * R := by nlinarith only [hYj_nonneg, hYj_le, hhB7, hB_pos, hR]
    have hdiv_le : (2 * Yj * hB + hB ^ 2) / (Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2)) ≤ 10 := by
      rw [div_le_iff₀ hden_pos]; nlinarith only [hnum_le, hden_ge]
    have h2L_le1 : 2 / L ≤ 1 := by rw [div_le_one L_pos]; linarith only [hL2]
    have hrat_nn : 0 ≤ (2 * Yj * hB + hB ^ 2) / (Real.sqrt (R ^ 2 - Yj ^ 2) + Real.sqrt (R ^ 2 - (Yj + hB) ^ 2)) :=
      div_nonneg (by nlinarith only [hYj_nonneg, hB_pos]) (le_of_lt hden_pos)
    nlinarith only [hdiv_le, h2L_le1, hrat_nn]
  have hsqrt_le : Real.sqrt R ≤ R / 10000 := by
    have h1 : R ≤ (R / 10000) ^ 2 := by nlinarith only [hR]
    calc Real.sqrt R ≤ Real.sqrt ((R / 10000) ^ 2) := Real.sqrt_le_sqrt h1
      _ = R / 10000 := Real.sqrt_sq (by linarith only [hR0])
  have hmain_comb : (1 : ℝ) / 2 * chordLen R Yj ≤ (6 - (18 / hB) * Δh) * chordLen R Yj :=
    mul_le_mul_of_nonneg_right hcoeff (chordLen_nonneg R Yj)
  have hprod_ge : (32 / 100 : ℝ) * R ≤ (1 : ℝ) / 2 * chordLen R Yj := by linarith only [hchord_Yj]
  have hrew_diff : 6 * chordLen R Yj - (18 / hB) * Δh * chordLen R Yj =
      (6 - (18 / hB) * Δh) * chordLen R Yj := by ring
  linarith only [hblk_j, hshift_upper, hslope_j, hsqrt_le, hmain_comb, hprod_ge, hrew_diff, hR]

/-- **Main i.i.d. Bernoulli Random Slab Ensemble Non-Hyperuniformity Theorem**:
For all `R ≥ 10⁸`, the ensemble number variance of `N(B_R)` satisfies
`bernoulliEnsembleVar R ≥ (1 / 1000) * R³` (hence `Var(N(B_R)) / R² → +∞`). -/
theorem bernoulli_ensemble_var_ge_cubic (R : ℝ) (hR : 100000000 ≤ R) :
    (1 : ℝ) / 1000 * R ^ 3 ≤ bernoulliEnsembleVar R := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  set M := numBlocksForR R
  set m : ℕ := Nat.floor (R / (2 * hB))
  have hhA4 : 4 < hA := hA_gt_four
  have hhB6 : 6 < hB := hB_gt_six
  have hhB7 : hB < 7 := hB_lt_seven
  have hm_le : m ≤ 2 * M := by
    have h1 : (m : ℝ) ≤ R / (2 * hB) := Nat.floor_le (div_nonneg hR0 (by linarith only [hB_pos]))
    have h2 : R / (2 * hB) ≤ R / hA := div_le_div_of_nonneg_left hR0 hA_pos (by linarith only [hA_lt_hB, hB_pos])
    have h3 : R / hA ≤ (M : ℝ) := by
      have ha : R / hA ≤ (Nat.ceil (R / hA) : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil (R / hA) : ℝ) + 4 = (M : ℝ) := by unfold M numBlocksForR; push_cast; ring
      linarith only [ha, hb]
    have h4 : (m : ℝ) ≤ (2 * M : ℝ) := by linarith only [h1, h2, h3, div_nonneg hR0 (le_of_lt hA_pos)]
    exact_mod_cast h4
  have hmarg := bernoulliEnsembleVar_ge_marginal R hR0
  dsimp only at hmarg
  have hcube := boolCube_var_ge (2 * M) m hm_le (fun ξ => horizAvgBallCount (extendSeq M ξ) R)
    (R / 4) (by linarith only [hR0]) (fun j hj ξ => by
      have hj_le : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hj
      have hm_r : (m : ℝ) ≤ R / (2 * hB) := Nat.floor_le (div_nonneg hR0 (by linarith only [hB_pos]))
      have hj_hB : (j.val : ℝ) * hB ≤ R / 2 := by
        have h1 : (j.val : ℝ) ≤ R / (2 * hB) := le_trans hj_le hm_r
        have h2 := (le_div_iff₀ (by linarith only [hB_pos] : 0 < 2 * hB)).mp h1
        linarith only [h2]
      exact horizAvgBallCount_flip_ge R hR j hj_hB ξ)
  dsimp only at hcube
  have hm_ge : R / 15 ≤ (m : ℝ) := by
    have h1 : R / (2 * hB) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have h2 : R / 14 ≤ R / (2 * hB) :=
      div_le_div_of_nonneg_left hR0 (by linarith only [hB_pos]) (by linarith only [hhB7])
    linarith only [h1, h2, hR]
  have hcubic : (1 : ℝ) / 1000 * R ^ 3 ≤ (m : ℝ) * (R / 4) ^ 2 / 4 := by
    have h1 : (R / 15) * (R / 4) ^ 2 / 4 = R ^ 3 / 960 := by ring
    have h2 : (R / 15) * (R / 4) ^ 2 / 4 ≤ (m : ℝ) * (R / 4) ^ 2 / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_ge (sq_nonneg _)) (by norm_num)
    have hR3 : 0 ≤ R ^ 3 := by positivity
    linarith only [h1, h2, hR3]
  exact le_trans hcubic (le_trans hcube hmarg)

/-- Corollary: `bernoulliEnsembleVar R / R² → +∞` as `R → +∞` (strictly non-hyperuniform). -/
theorem bernoulli_ensemble_not_hyperuniform :
    Filter.Tendsto (fun R : ℝ => bernoulliEnsembleVar R / R ^ 2) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨max 100000000 (1000 * b + 1), fun R hR => ?_⟩
  have hR1 : 100000000 ≤ R := le_trans (le_max_left _ _) hR
  have hR2 : 1000 * b + 1 ≤ R := le_trans (le_max_right _ _) hR
  have hge := bernoulli_ensemble_var_ge_cubic R hR1
  have hR_pos : 0 < R := by linarith only [hR1]
  rw [le_div_iff₀ (sq_pos_of_pos hR_pos)]
  have h1 : b * R ^ 2 ≤ (1 : ℝ) / 1000 * R * R ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hR2]) (sq_nonneg R)
  have h2 : (1 : ℝ) / 1000 * R * R ^ 2 = (1 : ℝ) / 1000 * R ^ 3 := by ring
  linarith only [h1, h2, hge]

end TorquatoStillinger
