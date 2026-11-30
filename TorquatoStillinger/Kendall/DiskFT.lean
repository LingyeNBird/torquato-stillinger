module

public import TorquatoStillinger.Kendall.VdCGen
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section


/-!
# Decay of the Fourier transform of a disk

`∫_{-ρ}^{ρ} sin(2π(a √(ρ² - s²) + b s)) ds = O(√(ρ/|a|))` (second-derivative test: the phase has
`|φ''| ≥ |a|/ρ`, stationary point `c = ρ b/√(a² + b²)`). Slicing the disk then gives
`|χ̂_ρ(ξ)| ≤ (4/π) √ρ |ξ₁|^{-3/2}`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set Real

/-- Half-chord of the disk of radius `ρ`. -/
def wρ (ρ s : ℝ) : ℝ := Real.sqrt (ρ ^ 2 - s ^ 2)

section profile
variable {ρ s : ℝ} (hs : s ∈ Ioo (-ρ) ρ)
include hs

lemma wρ_pos : 0 < wρ ρ s := by
  unfold wρ; apply Real.sqrt_pos.mpr; nlinarith [hs.1, hs.2]

lemma hasDerivAt_wρ : HasDerivAt (wρ ρ) (-s / wρ ρ s) s := by
  have hpos : 0 < ρ ^ 2 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h1 : HasDerivAt (fun x => ρ ^ 2 - x ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub (ρ ^ 2)
  have := h1.sqrt hpos.ne'
  have e : (fun x => Real.sqrt (ρ ^ 2 - x ^ 2)) = wρ ρ := rfl
  rw [e] at this
  convert this using 1
  have hw : 0 < wρ ρ s := wρ_pos hs
  unfold wρ at hw ⊢; field_simp

end profile

/-- `h(s) = a s / w(s) - b` and `h'(s) = a ρ² / w³`. -/
lemma hasDerivAt_ratio {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Ioo (-ρ) ρ) (a b : ℝ) :
    HasDerivAt (fun x => a * x / wρ ρ x - b) (a * ρ ^ 2 / wρ ρ s ^ 3) s := by
  have hw := wρ_pos hs
  have hd := hasDerivAt_wρ hs
  have := ((hasDerivAt_id s).const_mul a).div hd hw.ne'
  have := this.sub_const b
  convert this using 1
  · funext x; simp [Pi.div_apply]
  have hw2 : wρ ρ s ^ 2 = ρ ^ 2 - s ^ 2 := by unfold wρ; rw [Real.sq_sqrt (by nlinarith [hs.1, hs.2])]
  simp only [id]
  rw [show a * ρ ^ 2 = a * (wρ ρ s ^ 2 + s ^ 2) by rw [hw2]; ring]
  field_simp
  ring

/-- `h(s) = -(a w(s) + b s)` has derivative `a s / w - b`. -/
lemma hasDerivAt_negphase {ρ s : ℝ} (hs : s ∈ Ioo (-ρ) ρ) (a b : ℝ) :
    HasDerivAt (fun x => -(a * wρ ρ x + b * x)) (a * s / wρ ρ s - b) s := by
  have hd := hasDerivAt_wρ hs
  have := ((hd.const_mul a).add ((hasDerivAt_id s).const_mul b)).neg
  convert this using 1
  · first | rfl | (funext x; simp) | (funext x; simp; ring)
  · ring

lemma sin_two_pi_deriv (t : ℝ) :
    HasDerivAt (fun x => -Real.cos (2 * π * x) / (2 * π)) (Real.sin (2 * π * t)) t := by
  have := ((Real.hasDerivAt_cos (2 * π * t)).comp t ((hasDerivAt_id t).const_mul (2 * π))).neg.div_const (2 * π)
  convert this using 1
  · ext x; simp
  · first | (simp; done) | (simp; field_simp)

lemma cos_two_pi_deriv (t : ℝ) :
    HasDerivAt (fun x => Real.sin (2 * π * x) / (2 * π)) (Real.cos (2 * π * t)) t := by
  have := ((Real.hasDerivAt_sin (2 * π * t)).comp t ((hasDerivAt_id t).const_mul (2 * π))).div_const (2 * π)
  convert this using 1
  first | (simp; done) | (simp; field_simp)

lemma wρ_le {ρ s : ℝ} (hρ : 0 < ρ) : wρ ρ s ≤ ρ := by
  unfold wρ
  calc Real.sqrt (ρ ^ 2 - s ^ 2) ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
    _ = ρ := Real.sqrt_sq hρ.le

lemma wρ_continuous (ρ : ℝ) : Continuous (wρ ρ) := by unfold wρ; fun_prop

/-- Growth of `h'(s) = a s / w(s) - b` on `(-ρ, ρ)`: slope at least `a/ρ`. -/
lemma ratio_growth {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) {x y : ℝ} (hx : x ∈ Ioo (-ρ) ρ) (hy : y ∈ Ioo (-ρ) ρ)
    (hxy : x ≤ y) : a / ρ * (y - x) ≤ (a * y / wρ ρ y - b) - (a * x / wρ ρ x - b) := by
  have hmono : MonotoneOn (fun s => (a * s / wρ ρ s - b) - a / ρ * s) (Ioo (-ρ) ρ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · intro s hs
      exact ((hasDerivAt_ratio hρ hs a b).sub ((hasDerivAt_id s).const_mul (a / ρ))).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      exact ((hasDerivAt_ratio hρ hs a b).sub ((hasDerivAt_id s).const_mul (a / ρ))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      have hd : HasDerivAt (fun s => a * s / wρ ρ s - b - a / ρ * s) (a * ρ ^ 2 / wρ ρ s ^ 3 - a / ρ * 1) s := by
        have := (hasDerivAt_ratio hρ hs a b).sub ((hasDerivAt_id s).const_mul (a / ρ))
        convert this using 1
        funext x; simp
      rw [hd.deriv]
      have hw := wρ_pos hs
      have hwl := wρ_le (s := s) hρ
      simp only [id, mul_one]
      rw [sub_nonneg, div_le_div_iff₀ hρ (by positivity)]
      have : wρ ρ s ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ hw.le hwl 3
      nlinarith
  have := hmono hx hy hxy
  simp only at this
  linarith

set_option maxHeartbeats 2000000 in
/-- **Oscillatory integral along the chord profile.** -/
theorem osc_sin {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (b : ℝ) :
    |∫ s in (-ρ)..ρ, Real.sin (2 * π * (a * wρ ρ s + b * s))| ≤ 4 * Real.sqrt (ρ / a) := by
  have hpi := Real.pi_pos
  set h : ℝ → ℝ := fun x => -(a * wρ ρ x + b * x)
  have e : ∀ s, Real.sin (2 * π * (a * wρ ρ s + b * s)) = -Real.sin (2 * π * h s) := by
    intro s; simp only [h]; rw [show 2 * π * -(a * wρ ρ s + b * s) = -(2 * π * (a * wρ ρ s + b * s)) by ring,
      Real.sin_neg, neg_neg]
  simp_rw [e]
  rw [intervalIntegral.integral_neg, abs_neg]
  have hgc : Continuous (fun t => Real.sin (2 * π * t)) := by fun_prop
  have hhc : Continuous h := by simp only [h]; have := wρ_continuous ρ; fun_prop
  set δ := Real.sqrt (ρ / a)
  set lam := Real.sqrt (a / ρ)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hδlam : δ * lam = 1 := by
    rw [← Real.sqrt_mul (by positivity)]; field_simp; simp
  have hmδ : a / ρ * δ = lam := by
    have : a / ρ = lam ^ 2 := by rw [Real.sq_sqrt (by positivity)]
    rw [this]; nlinarith [hδlam]
  -- the stationary point
  set c := ρ * b / Real.sqrt (a ^ 2 + b ^ 2)
  have hab : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hbl : |b| < Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hc : c ∈ Ioo (-ρ) ρ := by
    have h1 : |c| < ρ := by
      simp only [c]; rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos hab, div_lt_iff₀ hab]
      nlinarith
    exact ⟨by linarith [neg_abs_le c], lt_of_le_of_lt (le_abs_self c) h1⟩
  have hwc : wρ ρ c = ρ * a / Real.sqrt (a ^ 2 + b ^ 2) := by
    unfold wρ
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith [hc.1, hc.2]) (by positivity)]
    simp only [c]; field_simp; nlinarith [hsq]
  have hdc : a * c / wρ ρ c - b = 0 := by
    rw [hwc]; simp only [c]; field_simp; ring
  -- sub-interval bound
  apply bound_of_interior' (by linarith) (by positivity) zero_le_one
    ((hgc.comp hhc).intervalIntegrable _ _) (fun x => Real.abs_sin_le_one _)
  intro u v hu huv hv
  have hsub : ∀ x ∈ Icc u v, x ∈ Ioo (-ρ) ρ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbound := vdcG2 (g := fun t => Real.sin (2 * π * t)) (G := fun x => -Real.cos (2 * π * x) / (2 * π))
    (B := 1 / (2 * π)) (Bg := 1) hgc sin_two_pi_deriv
    (fun t => by
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity))
    (fun t => Real.abs_sin_le_one _)
    (f := h) (f' := fun x => a * x / wρ ρ x - b) (f'' := fun x => a * ρ ^ 2 / wρ ρ x ^ 3)
    (lam := lam) (c := c) (δ := δ) huv hlam hδ.le
    (fun x hx => hasDerivAt_negphase (hsub x hx) a b)
    (fun x hx => hasDerivAt_ratio hρ (hsub x hx) a b)
    (by
      apply ContinuousOn.div continuousOn_const ((wρ_continuous ρ).continuousOn.pow 3)
      intro x hx; exact pow_ne_zero 3 (wρ_pos (hsub x hx)).ne')
    (Or.inl (fun x hx => by have := wρ_pos (hsub x hx); positivity))
    (fun x hx hxc => by
      have hg := ratio_growth (b := b) hρ ha (hsub x hx) hc (by linarith)
      rw [hdc] at hg
      have : a / ρ * δ ≤ a / ρ * (c - x) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
    (fun x hx hxc => by
      have hg := ratio_growth (b := b) hρ ha hc (hsub x hx) (by linarith)
      rw [hdc] at hg
      have : a / ρ * δ ≤ a / ρ * (x - c) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)
  refine le_trans hbound ?_
  have hlamδ : 1 / lam = δ := by rw [div_eq_iff hlam.ne']; linarith [hδlam]
  have : 8 * (1 / (2 * π)) / lam = 4 / π * δ := by
    rw [← hlamδ]; field_simp; norm_num
  rw [this]
  have h4 : 4 / π ≤ 2 := by rw [div_le_iff₀ hpi]; linarith [Real.pi_gt_three]
  nlinarith

/-- `|∫ sin(2π(a w + b s))| ≤ 4 √(ρ/|a|)` for any `a ≠ 0`. -/
theorem osc_sin_abs {ρ a : ℝ} (hρ : 0 < ρ) (ha : a ≠ 0) (b : ℝ) :
    |∫ s in (-ρ)..ρ, Real.sin (2 * π * (a * wρ ρ s + b * s))| ≤ 4 * Real.sqrt (ρ / |a|) := by
  rcases lt_or_gt_of_ne ha with h | h
  · have e : ∀ s, Real.sin (2 * π * (a * wρ ρ s + b * s)) =
        -Real.sin (2 * π * ((-a) * wρ ρ s + (-b) * s)) := by
      intro s; rw [← Real.sin_neg]; congr 1; ring
    simp_rw [e]
    rw [intervalIntegral.integral_neg, abs_neg, abs_of_neg h]
    exact osc_sin hρ (by linarith) (-b)
  · rw [abs_of_pos h]; exact osc_sin hρ h b

/-- Cosine transform of the disk, sliced along the second coordinate. -/
def chiC (ρ ξ₁ ξ₂ : ℝ) : ℝ :=
  ∫ s in (-ρ)..ρ, ∫ t in (-wρ ρ s)..(wρ ρ s), Real.cos (2 * π * (ξ₁ * t + ξ₂ * s))

lemma inner_cos (ξ₁ ξ₂ w s : ℝ) (h1 : ξ₁ ≠ 0) :
    ∫ t in (-w)..w, Real.cos (2 * π * (ξ₁ * t + ξ₂ * s)) =
      (Real.sin (2 * π * (ξ₁ * w + ξ₂ * s)) - Real.sin (2 * π * ((-ξ₁) * w + ξ₂ * s))) / (2 * π * ξ₁) := by
  have hpi := Real.pi_pos
  have hne : 2 * π * ξ₁ ≠ 0 := by positivity
  set F : ℝ → ℝ := fun t => Real.sin (2 * π * (ξ₁ * t + ξ₂ * s)) / (2 * π * ξ₁) with hF
  have hd : ∀ t, HasDerivAt F (Real.cos (2 * π * (ξ₁ * t + ξ₂ * s))) t := by
    intro t
    have h0 : HasDerivAt (fun t => 2 * π * (ξ₁ * t + ξ₂ * s)) (2 * π * ξ₁) t := by
      have := (((hasDerivAt_id t).const_mul ξ₁).add_const (ξ₂ * s)).const_mul (2 * π)
      simpa using this
    have h2 := ((Real.hasDerivAt_sin _).comp t h0).div_const (2 * π * ξ₁)
    have e : Real.cos (2 * π * (ξ₁ * t + ξ₂ * s)) * (2 * π * ξ₁) / (2 * π * ξ₁) =
        Real.cos (2 * π * (ξ₁ * t + ξ₂ * s)) := by field_simp
    rw [e] at h2
    exact h2
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t => Real.cos (2 * π * (ξ₁ * t + ξ₂ * s)))).intervalIntegrable _ _)]
  simp only [hF]
  rw [sub_div]
  congr 3
  ring

/-- **Disk transform decay**: `|χ̂_ρ(ξ)| ≤ (4/π) √(ρ/|ξ₁|) / |ξ₁|`. -/
theorem chiC_bound {ρ ξ₁ : ℝ} (hρ : 0 < ρ) (h1 : ξ₁ ≠ 0) (ξ₂ : ℝ) :
    |chiC ρ ξ₁ ξ₂| ≤ 4 / π * Real.sqrt (ρ / |ξ₁|) / |ξ₁| := by
  have hpi := Real.pi_pos
  unfold chiC
  simp_rw [inner_cos ξ₁ ξ₂ _ _ h1]
  have hc : Continuous (fun s => Real.sin (2 * π * (ξ₁ * wρ ρ s + ξ₂ * s))) := by
    have := wρ_continuous ρ; fun_prop
  have hc' : Continuous (fun s => Real.sin (2 * π * ((-ξ₁) * wρ ρ s + ξ₂ * s))) := by
    have := wρ_continuous ρ; fun_prop
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _), abs_div]
  have e1 := osc_sin_abs hρ h1 ξ₂
  have e2 := osc_sin_abs hρ (neg_ne_zero.mpr h1) ξ₂
  rw [abs_neg] at e2
  have habs : |2 * π * ξ₁| = 2 * π * |ξ₁| := by rw [abs_mul, abs_of_pos (by positivity)]
  rw [habs, div_le_iff₀ (by have := abs_pos.mpr h1; positivity)]
  have := abs_sub (∫ s in (-ρ)..ρ, Real.sin (2 * π * (ξ₁ * wρ ρ s + ξ₂ * s)))
    (∫ s in (-ρ)..ρ, Real.sin (2 * π * ((-ξ₁) * wρ ρ s + ξ₂ * s)))
  have hξ := abs_pos.mpr h1
  have e : 4 / π * Real.sqrt (ρ / |ξ₁|) / |ξ₁| * (2 * π * |ξ₁|) = 8 * Real.sqrt (ρ / |ξ₁|) := by
    field_simp; ring
  rw [e]; linarith

end

end TorquatoStillinger
