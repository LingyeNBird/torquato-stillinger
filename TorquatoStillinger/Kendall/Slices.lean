module

public import TorquatoStillinger.Kendall.DiskFT
public import TorquatoStillinger.Pisot.Sawtooth
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


/-!
# The disk transform as an iterated integral over a square, in both orders

`gC(v₁, v₂) = 1_{v₁² + v₂² ≤ ρ²} cos(2π(ξ₁ v₁ + ξ₂ v₂))` (and `gS` with `sin`). Over a square
`[-N, N]²` containing the disk,

* `∫∫ gC = chiC ρ ξ₂ ξ₁` (slicing in `v₂` first) and also `= chiC ρ ξ₁ ξ₂` (swapping the order),
  so both decay bounds are available;
* `∫∫ gS = 0` (odd symmetry).
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set Real Function

def gC (ρ ξ₁ ξ₂ v₁ v₂ : ℝ) : ℝ := if v₁ ^ 2 + v₂ ^ 2 ≤ ρ ^ 2 then Real.cos (2 * π * (ξ₁ * v₁ + ξ₂ * v₂)) else 0
def gS (ρ ξ₁ ξ₂ v₁ v₂ : ℝ) : ℝ := if v₁ ^ 2 + v₂ ^ 2 ≤ ρ ^ 2 then Real.sin (2 * π * (ξ₁ * v₁ + ξ₂ * v₂)) else 0

lemma gC_meas (ρ ξ₁ ξ₂ : ℝ) : Measurable (uncurry (gC ρ ξ₁ ξ₂)) := by
  unfold gC
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma gS_meas (ρ ξ₁ ξ₂ : ℝ) : Measurable (uncurry (gS ρ ξ₁ ξ₂)) := by
  unfold gS
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma abs_gC_le (ρ ξ₁ ξ₂ v₁ v₂ : ℝ) : |gC ρ ξ₁ ξ₂ v₁ v₂| ≤ 1 := by
  unfold gC; split_ifs
  · exact Real.abs_cos_le_one _
  · simp

lemma abs_gS_le (ρ ξ₁ ξ₂ v₁ v₂ : ℝ) : |gS ρ ξ₁ ξ₂ v₁ v₂| ≤ 1 := by
  unfold gS; split_ifs
  · exact Real.abs_sin_le_one _
  · simp

/-- Swapping iterated interval integrals of a bounded measurable function over a square. -/
lemma swap_square (g : ℝ → ℝ → ℝ) (hg : Measurable (uncurry g)) (Bd : ℝ) (hb : ∀ x y, |g x y| ≤ Bd)
    (N : ℝ) (hN : 0 ≤ N) :
    ∫ x in (-N)..N, (∫ y in (-N)..N, g x y) = ∫ y in (-N)..N, (∫ x in (-N)..N, g x y) := by
  have hle : -N ≤ N := by linarith
  simp_rw [intervalIntegral.integral_of_le hle]
  haveI : IsFiniteMeasure (volume.restrict (Ioc (-N) N)) := by
    constructor; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top
  apply MeasureTheory.integral_integral_swap
  refine (integrable_const Bd).mono' hg.aestronglyMeasurable (ae_of_all _ (fun p => ?_))
  rw [Real.norm_eq_abs]; exact hb p.1 p.2

/-! ### Inner slices -/

lemma slice_C {ρ : ℝ} (hρ : 0 < ρ) {N : ℝ} (hN : ρ ≤ N) (ξ₁ ξ₂ v₁ : ℝ) :
    ∫ v₂ in (-N)..N, gC ρ ξ₁ ξ₂ v₁ v₂ =
      if v₁ ^ 2 ≤ ρ ^ 2 then ∫ v₂ in (-wρ ρ v₁)..(wρ ρ v₁), Real.cos (2 * π * (ξ₂ * v₂ + ξ₁ * v₁)) else 0 := by
  split_ifs with h
  · have hw0 : 0 ≤ wρ ρ v₁ := Real.sqrt_nonneg _
    have hw2 : wρ ρ v₁ ^ 2 = ρ ^ 2 - v₁ ^ 2 := Real.sq_sqrt (by linarith)
    have hwN : wρ ρ v₁ ≤ N := le_trans (wρ_le hρ) hN
    have hi : ∀ a b, IntervalIntegrable (gC ρ ξ₁ ξ₂ v₁) volume a b := fun a b =>
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        ((gC_meas ρ ξ₁ ξ₂).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ (fun y => by simp only; rw [Real.norm_eq_abs]; exact abs_gC_le _ _ _ _ _))
    rw [← integral_add_adjacent_intervals (hi (-N) (-wρ ρ v₁)) (hi (-wρ ρ v₁) N),
      ← integral_add_adjacent_intervals (hi (-wρ ρ v₁) (wρ ρ v₁)) (hi (wρ ρ v₁) N)]
    have h1 : ∫ v₂ in (-N)..(-wρ ρ v₁), gC ρ ξ₁ ξ₂ v₁ v₂ = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [ae_ne_real (-wρ ρ v₁)] with y hy hyI
        rw [uIoc_of_le (by linarith)] at hyI
        have : y < -wρ ρ v₁ := lt_of_le_of_ne hyI.2 hy
        unfold gC; rw [if_neg]; push_neg; nlinarith
    have h3 : ∫ v₂ in (wρ ρ v₁)..N, gC ρ ξ₁ ξ₂ v₁ v₂ = 0 := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards with y hyI
        rw [uIoc_of_le hwN] at hyI
        unfold gC; rw [if_neg]; push_neg; nlinarith [hyI.1]
    have h2 : ∫ v₂ in (-wρ ρ v₁)..(wρ ρ v₁), gC ρ ξ₁ ξ₂ v₁ v₂ =
        ∫ v₂ in (-wρ ρ v₁)..(wρ ρ v₁), Real.cos (2 * π * (ξ₂ * v₂ + ξ₁ * v₁)) := by
      apply integral_congr; intro y hy
      rw [uIcc_of_le (by linarith)] at hy
      unfold gC; rw [if_pos (by nlinarith [hy.1, hy.2])]
      congr 2; ring
    rw [h1, h2, h3]; ring
  · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y _
      unfold gC; rw [if_neg]; push_neg at h ⊢; nlinarith [sq_nonneg y]

lemma wρ_edge {ρ v : ℝ} (hρ : 0 < ρ) (h : v ^ 2 ≤ ρ ^ 2) (h2 : ρ ≤ |v|) : wρ ρ v = 0 := by
  unfold wρ
  have : ρ ^ 2 ≤ v ^ 2 := by rw [← sq_abs v]; nlinarith
  rw [show ρ ^ 2 - v ^ 2 = 0 by linarith, Real.sqrt_zero]

/-- **Iterated integral over the square = sliced disk transform.** -/
theorem double_C {ρ : ℝ} (hρ : 0 < ρ) {N : ℝ} (hN : ρ ≤ N) (ξ₁ ξ₂ : ℝ) :
    ∫ v₁ in (-N)..N, (∫ v₂ in (-N)..N, gC ρ ξ₁ ξ₂ v₁ v₂) = chiC ρ ξ₂ ξ₁ := by
  simp_rw [slice_C hρ hN ξ₁ ξ₂]
  set F : ℝ → ℝ := fun v₁ => if v₁ ^ 2 ≤ ρ ^ 2 then
    ∫ v₂ in (-wρ ρ v₁)..(wρ ρ v₁), Real.cos (2 * π * (ξ₂ * v₂ + ξ₁ * v₁)) else 0
  have hF0 : ∀ v₁, ρ ≤ |v₁| → F v₁ = 0 := by
    intro v₁ hv
    simp only [F]; split_ifs with h
    · rw [wρ_edge hρ h hv]; simp
    · rfl
  have hFb : ∀ v₁, |F v₁| ≤ 2 * ρ := by
    intro v₁; simp only [F]; split_ifs with h
    · have hw := wρ_le (s := v₁) hρ
      have hw0 : 0 ≤ wρ ρ v₁ := Real.sqrt_nonneg _
      have := norm_integral_le_of_norm_le_const (a := -wρ ρ v₁) (b := wρ ρ v₁) (C := 1)
        (f := fun v₂ => Real.cos (2 * π * (ξ₂ * v₂ + ξ₁ * v₁)))
        (fun x _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ wρ ρ v₁ - -wρ ρ v₁)] at this
      linarith
    · simp; linarith
  have hFm : Measurable F := by
    have : F = fun v₁ => ∫ v₂ in (-N)..N, gC ρ ξ₁ ξ₂ v₁ v₂ := by
      funext v₁; rw [slice_C hρ hN]
    rw [this]
    simp_rw [intervalIntegral.integral_of_le (show -N ≤ N by linarith)]
    exact ((gC_meas ρ ξ₁ ξ₂).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (-N) N))).measurable
  have hi : ∀ a b, IntervalIntegrable F volume a b := fun a b =>
    (intervalIntegrable_const (c := 2 * ρ)).mono_fun' hFm.aestronglyMeasurable
      (ae_of_all _ (fun y => by simp only; rw [Real.norm_eq_abs]; exact hFb y))
  rw [← integral_add_adjacent_intervals (hi (-N) (-ρ)) (hi (-ρ) N),
    ← integral_add_adjacent_intervals (hi (-ρ) ρ) (hi ρ N)]
  have z1 : ∫ v₁ in (-N)..(-ρ), F v₁ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy; rw [uIcc_of_le (by linarith)] at hy
      exact hF0 y (by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2])
  have z3 : ∫ v₁ in ρ..N, F v₁ = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro y hy; rw [uIcc_of_le hN] at hy
      exact hF0 y (by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1])
  have z2 : ∫ v₁ in (-ρ)..ρ, F v₁ = chiC ρ ξ₂ ξ₁ := by
    unfold chiC
    apply integral_congr; intro y hy
    rw [uIcc_of_le (by linarith)] at hy
    simp only [F]; rw [if_pos (by nlinarith [hy.1, hy.2])]
  rw [z1, z2, z3]; ring

lemma gC_symm (ρ ξ₁ ξ₂ v₁ v₂ : ℝ) : gC ρ ξ₁ ξ₂ v₁ v₂ = gC ρ ξ₂ ξ₁ v₂ v₁ := by
  unfold gC; rw [show v₁ ^ 2 + v₂ ^ 2 = v₂ ^ 2 + v₁ ^ 2 by ring,
    show ξ₁ * v₁ + ξ₂ * v₂ = ξ₂ * v₂ + ξ₁ * v₁ by ring]

theorem double_C_swap {ρ : ℝ} (hρ : 0 < ρ) {N : ℝ} (hN : ρ ≤ N) (ξ₁ ξ₂ : ℝ) :
    ∫ v₁ in (-N)..N, (∫ v₂ in (-N)..N, gC ρ ξ₁ ξ₂ v₁ v₂) = chiC ρ ξ₁ ξ₂ := by
  rw [swap_square _ (gC_meas ρ ξ₁ ξ₂) 1 (abs_gC_le ρ ξ₁ ξ₂) N (by linarith)]
  simp_rw [gC_symm ρ ξ₁ ξ₂]
  exact double_C hρ hN ξ₂ ξ₁

/-- **The sine part vanishes** by odd symmetry. -/
theorem double_S {ρ : ℝ} {N : ℝ} (hN : 0 ≤ N) (ξ₁ ξ₂ : ℝ) :
    ∫ v₁ in (-N)..N, (∫ v₂ in (-N)..N, gS ρ ξ₁ ξ₂ v₁ v₂) = 0 := by
  set F : ℝ → ℝ := fun v₁ => ∫ v₂ in (-N)..N, gS ρ ξ₁ ξ₂ v₁ v₂
  have hodd : ∀ v₁, F (-v₁) = -F v₁ := by
    intro v₁
    simp only [F]
    rw [← intervalIntegral.integral_neg]
    have := intervalIntegral.integral_comp_neg (a := -N) (b := N) (fun v₂ => gS ρ ξ₁ ξ₂ (-v₁) v₂)
    simp only [neg_neg] at this
    rw [← this]
    apply integral_congr; intro y _
    simp only; unfold gS
    rw [show (-v₁) ^ 2 + (-y) ^ 2 = v₁ ^ 2 + y ^ 2 by ring]
    split_ifs
    · rw [← Real.sin_neg]; congr 1; ring
    · simp
  have := intervalIntegral.integral_comp_neg (a := -N) (b := N) F
  simp only [neg_neg] at this
  simp_rw [hodd] at this
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- Combined decay bound for the square integral: `≤ (4/π) √(ρ/m)/m`, `m = max |ξᵢ|`. -/
theorem double_C_bound {ρ : ℝ} (hρ : 0 < ρ) {N : ℝ} (hN : ρ ≤ N) (ξ₁ ξ₂ : ℝ) (hξ : ξ₁ ≠ 0 ∨ ξ₂ ≠ 0) :
    |∫ v₁ in (-N)..N, (∫ v₂ in (-N)..N, gC ρ ξ₁ ξ₂ v₁ v₂)| ≤
      4 / π * Real.sqrt (ρ / max |ξ₁| |ξ₂|) / max |ξ₁| |ξ₂| := by
  rcases le_total |ξ₂| |ξ₁| with h | h
  · rw [max_eq_left h]
    have h1 : ξ₁ ≠ 0 := by
      rcases hξ with h' | h'
      · exact h'
      · intro h0; apply h'; rw [h0, abs_zero] at h; exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [double_C_swap hρ hN]; exact chiC_bound hρ h1 ξ₂
  · rw [max_eq_right h]
    have h2 : ξ₂ ≠ 0 := by
      rcases hξ with h' | h'
      · intro h0; apply h'; rw [h0, abs_zero] at h; exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      · exact h'
    rw [double_C hρ hN]; exact chiC_bound hρ h2 ξ₁

end

end TorquatoStillinger
