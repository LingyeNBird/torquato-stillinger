module

public import TorquatoStillinger.Kendall.Unfold

@[expose] public section


/-!
# Fourier coefficients of the disk count of a rectangular crystal

Crystal: basis `bs`, periods `T₁, T₂`. The (truncated) count
`cc(u) = Σ_{b ∈ bs} Σ_{|mᵢ| ≤ K} 1{|b + (m₁T₁, m₂T₂) - u| ≤ ρ}` satisfies, for `n ∈ ℤ²` and
`ξ = (n₁/T₁, n₂/T₂)`,

  `∫₀¹∫₀¹ cos(2π n·x) cc(T₁x, T₂y) = (1/(T₁T₂)) Σ_b cos(2π ξ·b) I_C(ξ)`,
  `∫₀¹∫₀¹ sin(2π n·x) cc(T₁x, T₂y) = (1/(T₁T₂)) Σ_b sin(2π ξ·b) I_C(ξ)`,

where `I_C(ξ) = ∫∫ 1_disk cos(2π ξ·v)` (the sine part of the disk transform vanishes).
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set Real Finset Function

def psiD (ρ v₁ v₂ : ℝ) : ℝ := if v₁ ^ 2 + v₂ ^ 2 ≤ ρ ^ 2 then 1 else 0

lemma psiD_meas (ρ : ℝ) : Measurable (uncurry (psiD ρ)) := by
  unfold psiD
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

lemma psiD_bound (ρ v₁ v₂ : ℝ) : 0 ≤ psiD ρ v₁ v₂ ∧ psiD ρ v₁ v₂ ≤ 1 := by
  unfold psiD; split_ifs <;> norm_num

lemma psiD_zero_left {ρ v₁ v₂ : ℝ} (hρ : 0 ≤ ρ) (h : ρ < |v₁|) : psiD ρ v₁ v₂ = 0 := by
  unfold psiD; rw [if_neg]; push_neg
  have : ρ ^ 2 < v₁ ^ 2 := by rw [← sq_abs v₁]; nlinarith
  nlinarith [sq_nonneg v₂]

lemma psiD_zero_right {ρ v₁ v₂ : ℝ} (hρ : 0 ≤ ρ) (h : ρ < |v₂|) : psiD ρ v₁ v₂ = 0 := by
  unfold psiD; rw [if_neg]; push_neg
  have : ρ ^ 2 < v₂ ^ 2 := by rw [← sq_abs v₂]; nlinarith
  nlinarith [sq_nonneg v₁]

/-- A trigonometric weight `θ(2π t)` with `θ ∈ {cos, sin}`. -/
structure Trig where
  θ : ℝ → ℝ
  cont : Continuous θ
  per : ∀ t, θ (t + 2 * π) = θ t
  bnd : ∀ t, |θ t| ≤ 1

def trigCos : Trig := ⟨Real.cos, Real.continuous_cos, Real.cos_add_two_pi, Real.abs_cos_le_one⟩
def trigSin : Trig := ⟨Real.sin, Real.continuous_sin, Real.sin_add_two_pi, Real.abs_sin_le_one⟩

lemma Trig.per_int (τ : Trig) (k : ℤ) (t : ℝ) : τ.θ (t + 2 * π * k) = τ.θ t := by
  have hnat : ∀ n : ℕ, ∀ t, τ.θ (t + 2 * π * n) = τ.θ t := by
    intro n; induction n with
    | zero => simp
    | succ n ih => intro t; rw [show t + 2 * π * ((n + 1 : ℕ) : ℝ) = (t + 2 * π * n) + 2 * π by push_cast; ring,
        τ.per, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat n t
  · have := hnat n (t - 2 * π * n)
    rw [show t - 2 * π * n + 2 * π * n = t by ring] at this
    push_cast; rw [show t + 2 * π * -(n : ℝ) = t - 2 * π * n by ring, this]

/-- Parametric interval integrals of jointly measurable functions are measurable. -/
lemma meas_param (H : ℝ → ℝ → ℝ) (hH : Measurable (uncurry H)) {a b : ℝ} (hab : a ≤ b) :
    Measurable (fun w => ∫ v in a..b, H w v) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable

lemma bounded_interval_integrable {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) (u v : ℝ) :
    IntervalIntegrable g volume u v :=
  (intervalIntegrable_const (c := C)).mono_fun' hg.aestronglyMeasurable
    (ae_of_all _ (fun y => by simp only; rw [Real.norm_eq_abs]; exact hC y))

set_option maxHeartbeats 4000000 in
/-- **Two-dimensional unfolding** for one basis point. -/
theorem unfold2 (τ : Trig) {T₁ T₂ ρ : ℝ} (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 ≤ ρ) (b₁ b₂ : ℝ) (n₁ n₂ : ℤ)
    (K : ℕ) (hc1 : -b₁ - K * T₁ ≤ -ρ) (hc1' : ρ ≤ -b₁ + (K + 1) * T₁)
    (hc2 : -b₂ - K * T₂ ≤ -ρ) (hc2' : ρ ≤ -b₂ + (K + 1) * T₂) :
    ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, ∫ x in (0 : ℝ)..1, ∑ m₂ ∈ Finset.Icc (-(K : ℤ)) K,
      ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n₁ * x + n₂ * y)) *
        psiD ρ (T₁ * x - b₁ - m₁ * T₁) (T₂ * y - b₂ - m₂ * T₂) =
      T₁⁻¹ * ∫ v₁ in (-ρ)..ρ, T₂⁻¹ * ∫ v₂ in (-ρ)..ρ,
        τ.θ (2 * π * (n₁ / T₁ * (v₁ + b₁) + n₂ / T₂ * (v₂ + b₂))) * psiD ρ v₁ v₂ := by
  have hθm : Measurable τ.θ := τ.cont.measurable
  -- inner step
  have hinner : ∀ (x a : ℝ), ∑ m₂ ∈ Finset.Icc (-(K : ℤ)) K, ∫ y in (0 : ℝ)..1,
      τ.θ (2 * π * (n₁ * x + n₂ * y)) * psiD ρ a (T₂ * y - b₂ - m₂ * T₂) =
      T₂⁻¹ * ∫ v₂ in (-ρ)..ρ, τ.θ (2 * π * (n₁ * x + n₂ / T₂ * (v₂ + b₂))) * psiD ρ a v₂ := by
    intro x a
    set Φ : ℝ → ℝ → ℝ := fun u w => τ.θ (2 * π * (n₁ * x + n₂ / T₂ * u)) * psiD ρ a w with hΦ
    have e : ∀ (m₂ : ℤ), ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n₁ * x + n₂ * y)) * psiD ρ a (T₂ * y - b₂ - m₂ * T₂) =
        ∫ y in (0 : ℝ)..1, Φ (T₂ * y) (T₂ * y - b₂ - m₂ * T₂) := by
      intro m₂; apply integral_congr; intro y _
      simp only [hΦ]; congr 3; field_simp
    simp_rw [e]
    have hu := unfold1 Φ T₂ b₂ ρ h2 K
      (fun u w => by
        simp only [hΦ]
        rw [show 2 * π * (n₁ * x + n₂ / T₂ * (u + T₂)) = 2 * π * (n₁ * x + n₂ / T₂ * u) + 2 * π * n₂ by
          field_simp; ring, τ.per_int])
      (fun u w hw => by simp only [hΦ]; rw [psiD_zero_right hρ hw, mul_zero])
      (fun d u v => by
        apply bounded_interval_integrable _ 1 (fun w => by
          simp only [hΦ]; rw [abs_mul]
          have := τ.bnd (2 * π * (n₁ * x + n₂ / T₂ * (w + d)))
          have := psiD_bound ρ a w
          rw [abs_of_nonneg this.1]; nlinarith [abs_nonneg (τ.θ (2 * π * (n₁ * x + n₂ / T₂ * (w + d))))])
        simp only [hΦ]
        exact (hθm.comp (by fun_prop)).mul ((psiD_meas ρ).comp (measurable_const.prodMk measurable_id)))
      hc2 hc2' hρ
    rw [hu]
  simp_rw [hinner]
  -- outer step
  set Φ' : ℝ → ℝ → ℝ := fun u w => T₂⁻¹ * ∫ v₂ in (-ρ)..ρ,
    τ.θ (2 * π * (n₁ / T₁ * u + n₂ / T₂ * (v₂ + b₂))) * psiD ρ w v₂ with hΦ'
  have e : ∀ (m₁ : ℤ), ∫ x in (0 : ℝ)..1, T₂⁻¹ * ∫ v₂ in (-ρ)..ρ,
      τ.θ (2 * π * (n₁ * x + n₂ / T₂ * (v₂ + b₂))) * psiD ρ (T₁ * x - b₁ - m₁ * T₁) v₂ =
      ∫ x in (0 : ℝ)..1, Φ' (T₁ * x) (T₁ * x - b₁ - m₁ * T₁) := by
    intro m₁; apply integral_congr; intro x _
    simp only [hΦ']; congr 2; funext v; congr 3; field_simp
  simp_rw [e]
  have hmeasH : ∀ d : ℝ, Measurable (uncurry (fun (w v₂ : ℝ) =>
      τ.θ (2 * π * (n₁ / T₁ * (w + d) + n₂ / T₂ * (v₂ + b₂))) * psiD ρ w v₂)) := by
    intro d
    exact (hθm.comp (by fun_prop)).mul (psiD_meas ρ)
  have hu := unfold1 Φ' T₁ b₁ ρ h1 K
    (fun u w => by
      simp only [hΦ']; congr 2; funext v
      rw [show 2 * π * (n₁ / T₁ * (u + T₁) + n₂ / T₂ * (v + b₂)) =
        2 * π * (n₁ / T₁ * u + n₂ / T₂ * (v + b₂)) + 2 * π * n₁ by field_simp; ring, τ.per_int])
    (fun u w hw => by
      simp only [hΦ']
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun v _ => by
        simp only; rw [psiD_zero_left hρ hw, mul_zero])]
      simp)
    (fun d u v => by
      apply bounded_interval_integrable _ (T₂⁻¹ * (2 * ρ)) (fun w => by
        simp only [hΦ']
        rw [abs_mul, abs_of_pos (inv_pos.mpr h2)]
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr h2).le
        have := norm_integral_le_of_norm_le_const (a := -ρ) (b := ρ) (C := 1)
          (f := fun v₂ => τ.θ (2 * π * (n₁ / T₁ * (w + d) + n₂ / T₂ * (v₂ + b₂))) * psiD ρ w v₂)
          (fun v₂ _ => by
            rw [Real.norm_eq_abs, abs_mul]
            have := τ.bnd (2 * π * (n₁ / T₁ * (w + d) + n₂ / T₂ * (v₂ + b₂)))
            have := psiD_bound ρ w v₂
            rw [abs_of_nonneg this.1]; nlinarith [abs_nonneg (τ.θ (2 * π * (n₁ / T₁ * (w + d) + n₂ / T₂ * (v₂ + b₂))))])
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ ρ - -ρ)] at this
        linarith)
      simp only [hΦ']
      exact (meas_param _ (hmeasH d) (by linarith)).const_mul _)
    hc1 hc1' hρ
  rw [hu]

end

end TorquatoStillinger
