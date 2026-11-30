module

public import TorquatoStillinger.Kendall.Crystal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-!
# Fourier coefficients of the centred crystal count

`fK(x, y) = Σ_{b ∈ bs} Σ_{|mᵢ| ≤ K} 1_disk(T₁x - b₁ - m₁T₁, T₂y - b₂ - m₂T₂) - |bs| π ρ² / (T₁T₂)`.
Its cosine/sine coefficients `A(n), B(n)` vanish at `n = 0` and are bounded by
`(|bs|/(T₁T₂)) (4/π) √(ρ/m)/m` with `m = max(|n₁|/T₁, |n₂|/T₂)` otherwise.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set Real Finset Function

variable (bs : Finset (ℝ × ℝ)) (T₁ T₂ ρ : ℝ) (K : ℕ)

def cKc (x y : ℝ) : ℝ :=
  ∑ b ∈ bs, ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, ∑ m₂ ∈ Finset.Icc (-(K : ℤ)) K,
    psiD ρ (T₁ * x - b.1 - m₁ * T₁) (T₂ * y - b.2 - m₂ * T₂)

def fK (x y : ℝ) : ℝ := cKc bs T₁ T₂ ρ K x y - bs.card * (π * ρ ^ 2) / (T₁ * T₂)

variable {bs T₁ T₂ ρ K}

lemma psiD_comp_meas {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => psiD ρ (f p) (g p)) := by
  unfold psiD
  exact Measurable.ite (measurableSet_le ((hf.pow_const 2).add (hg.pow_const 2)) measurable_const)
    measurable_const measurable_const

lemma cK_meas : Measurable (uncurry (cKc bs T₁ T₂ ρ K)) := by
  have e : uncurry (cKc bs T₁ T₂ ρ K) = fun p : ℝ × ℝ => ∑ b ∈ bs, ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K,
      ∑ m₂ ∈ Finset.Icc (-(K : ℤ)) K, psiD ρ (T₁ * p.1 - b.1 - m₁ * T₁) (T₂ * p.2 - b.2 - m₂ * T₂) := by
    funext p; rfl
  rw [e]
  refine Finset.measurable_sum _ (fun b _ => Finset.measurable_sum _ (fun m₁ _ =>
    Finset.measurable_sum _ (fun m₂ _ => psiD_comp_meas ?_ ?_)))
  · exact ((measurable_fst.const_mul T₁).sub_const _).sub_const _
  · exact ((measurable_snd.const_mul T₂).sub_const _).sub_const _

lemma cK_bounds (x y : ℝ) : 0 ≤ cKc bs T₁ T₂ ρ K x y ∧
    cKc bs T₁ T₂ ρ K x y ≤ bs.card * ((2 * K + 1) * (2 * K + 1)) := by
  unfold cKc
  constructor
  · exact Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun m₁ _ => Finset.sum_nonneg
      (fun m₂ _ => (psiD_bound _ _ _).1)))
  · calc _ ≤ ∑ _b ∈ bs, ∑ _m₁ ∈ Finset.Icc (-(K : ℤ)) K, ∑ _m₂ ∈ Finset.Icc (-(K : ℤ)) K, (1 : ℝ) :=
          Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun m₁ _ => Finset.sum_le_sum
            (fun m₂ _ => (psiD_bound _ _ _).2)))
      _ = _ := by
          simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          push_cast
          rw [show ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 by omega]; push_cast; ring

/-! ### Area of the disk -/

lemma integral_two_w (hρ : 0 < ρ) : ∫ s in (-ρ)..ρ, 2 * wρ ρ s = π * ρ ^ 2 := by
  have hsub : ∫ t in (-ρ)..ρ, wρ ρ t = ρ ^ 2 * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_mul_left (fun t => wρ ρ t)
      (show ρ ≠ 0 from hρ.ne') (a := -1) (b := 1)
    simp only [mul_neg, mul_one, smul_eq_mul] at this
    have h1 : ∫ t in (-ρ)..ρ, wρ ρ t = ρ * ∫ x in (-1 : ℝ)..1, wρ ρ (ρ * x) := by rw [this]; field_simp
    have h2 : ∫ x in (-1 : ℝ)..1, wρ ρ (ρ * x) = ρ * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply integral_congr; intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      simp only; unfold wρ
      rw [show ρ ^ 2 - (ρ * x) ^ 2 = ρ ^ 2 * (1 - x ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    rw [h1, h2]; ring
  rw [intervalIntegral.integral_const_mul, hsub, integral_sqrt_one_sub_sq]; ring

/-! ### The coefficient formula -/

lemma ii_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1; funext x; simp [Finset.sum_apply]

lemma tau_psi_meas (τ : Trig) (n₁ n₂ : ℤ) (b : ℝ × ℝ) (m₁ m₂ : ℤ) :
    Measurable (uncurry (fun x y => τ.θ (2 * π * (n₁ * x + n₂ * y)) *
      psiD ρ (T₁ * x - b.1 - m₁ * T₁) (T₂ * y - b.2 - m₂ * T₂))) := by
  have e : uncurry (fun x y => τ.θ (2 * π * (n₁ * x + n₂ * y)) *
      psiD ρ (T₁ * x - b.1 - m₁ * T₁) (T₂ * y - b.2 - m₂ * T₂)) =
      fun p : ℝ × ℝ => τ.θ (2 * π * (n₁ * p.1 + n₂ * p.2)) *
        psiD ρ (T₁ * p.1 - b.1 - m₁ * T₁) (T₂ * p.2 - b.2 - m₂ * T₂) := by funext p; rfl
  rw [e]
  exact (τ.cont.measurable.comp (by fun_prop)).mul (psiD_comp_meas
    (((measurable_fst.const_mul T₁).sub_const _).sub_const _)
    (((measurable_snd.const_mul T₂).sub_const _).sub_const _))

lemma tau_psi_bound (τ : Trig) (t a c : ℝ) : |τ.θ t * psiD ρ a c| ≤ 1 := by
  rw [abs_mul]
  have := τ.bnd t; have := psiD_bound ρ a c
  rw [abs_of_nonneg this.1]; nlinarith [abs_nonneg (τ.θ t)]

set_option maxHeartbeats 4000000 in
/-- **Coefficient formula** for the crystal count. -/
theorem coeff_cK (τ : Trig) (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 ≤ ρ) (n₁ n₂ : ℤ)
    (hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n₁ * x + n₂ * y)) * cKc bs T₁ T₂ ρ K x y =
      ∑ b ∈ bs, T₁⁻¹ * ∫ v₁ in (-ρ)..ρ, T₂⁻¹ * ∫ v₂ in (-ρ)..ρ,
        τ.θ (2 * π * (n₁ / T₁ * (v₁ + b.1) + n₂ / T₂ * (v₂ + b.2))) * psiD ρ v₁ v₂ := by
  have hi1 : ∀ (b : ℝ × ℝ) (m₁ m₂ : ℤ) (x : ℝ), IntervalIntegrable (fun y => τ.θ (2 * π * (n₁ * x + n₂ * y)) *
      psiD ρ (T₁ * x - b.1 - m₁ * T₁) (T₂ * y - b.2 - m₂ * T₂)) volume 0 1 := by
    intro b m₁ m₂ x
    exact bounded_interval_integrable ((tau_psi_meas τ n₁ n₂ b m₁ m₂).comp (measurable_const.prodMk measurable_id))
      1 (fun y => tau_psi_bound τ _ _ _) 0 1
  -- inner sums out
  have hin : ∀ x, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n₁ * x + n₂ * y)) * cKc bs T₁ T₂ ρ K x y =
      ∑ b ∈ bs, ∑ m₁ ∈ Finset.Icc (-(K : ℤ)) K, ∑ m₂ ∈ Finset.Icc (-(K : ℤ)) K,
        ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n₁ * x + n₂ * y)) *
          psiD ρ (T₁ * x - b.1 - m₁ * T₁) (T₂ * y - b.2 - m₂ * T₂) := by
    intro x
    unfold cKc
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum (fun b _ => by
      exact ii_sum _ _ (fun m₁ _ => ii_sum _ _ (fun m₂ _ => hi1 b m₁ m₂ x)))]
    apply Finset.sum_congr rfl; intro b _
    rw [intervalIntegral.integral_finsetSum (fun m₁ _ => ii_sum _ _ (fun m₂ _ => hi1 b m₁ m₂ x))]
    apply Finset.sum_congr rfl; intro m₁ _
    rw [intervalIntegral.integral_finsetSum (fun m₂ _ => hi1 b m₁ m₂ x)]
  simp_rw [hin]
  -- outer sums out
  have hi2 : ∀ (b : ℝ × ℝ) (m₁ : ℤ), IntervalIntegrable (fun x => ∑ m₂ ∈ Finset.Icc (-(K : ℤ)) K,
      ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n₁ * x + n₂ * y)) *
        psiD ρ (T₁ * x - b.1 - m₁ * T₁) (T₂ * y - b.2 - m₂ * T₂)) volume 0 1 := by
    intro b m₁
    apply ii_sum; intro m₂ _
    apply bounded_interval_integrable (meas_param _ (tau_psi_meas τ n₁ n₂ b m₁ m₂) zero_le_one) 1
    intro x
    have := norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := 1)
      (f := fun y => τ.θ (2 * π * (n₁ * x + n₂ * y)) * psiD ρ (T₁ * x - b.1 - m₁ * T₁) (T₂ * y - b.2 - m₂ * T₂))
      (fun y _ => by rw [Real.norm_eq_abs]; exact tau_psi_bound τ _ _ _)
    rw [Real.norm_eq_abs] at this; simpa using this
  rw [intervalIntegral.integral_finsetSum (fun b _ => ii_sum _ _ (fun m₁ _ => hi2 b m₁))]
  apply Finset.sum_congr rfl; intro b hb
  rw [intervalIntegral.integral_finsetSum (fun m₁ _ => hi2 b m₁)]
  obtain ⟨⟨c1, c1'⟩, ⟨c2, c2'⟩⟩ := hK b hb
  exact unfold2 τ h1 h2 hρ b.1 b.2 n₁ n₂ K c1 c1' c2 c2'

/-! ### Trigonometric expansion -/

/-- Iterated integral of `c₁ gC - c₂ gS` (or any bounded jointly measurable combination). -/
lemma iter_lin (g h : ℝ → ℝ → ℝ) (hg : Measurable (uncurry g)) (hh : Measurable (uncurry h))
    (hgb : ∀ x y, |g x y| ≤ 1) (hhb : ∀ x y, |h x y| ≤ 1) (c₁ c₂ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, ∫ y in a..b, (c₁ * g x y + c₂ * h x y) =
      c₁ * (∫ x in a..b, ∫ y in a..b, g x y) + c₂ * (∫ x in a..b, ∫ y in a..b, h x y) := by
  have hi : ∀ (k : ℝ → ℝ → ℝ), Measurable (uncurry k) → (∀ x y, |k x y| ≤ 1) → ∀ x,
      IntervalIntegrable (k x) volume a b := fun k hk hkb x =>
    bounded_interval_integrable (hk.comp (measurable_const.prodMk measurable_id)) 1 (fun y => hkb x y) a b
  have ho : ∀ (k : ℝ → ℝ → ℝ), Measurable (uncurry k) → (∀ x y, |k x y| ≤ 1) →
      IntervalIntegrable (fun x => ∫ y in a..b, k x y) volume a b := by
    intro k hk hkb
    apply bounded_interval_integrable (meas_param k hk hab) (b - a)
    intro x
    have := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := k x)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hkb x y)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this; linarith
  have inner : ∀ x, ∫ y in a..b, (c₁ * g x y + c₂ * h x y) =
      c₁ * (∫ y in a..b, g x y) + c₂ * ∫ y in a..b, h x y := by
    intro x
    rw [intervalIntegral.integral_add ((hi g hg hgb x).const_mul c₁) ((hi h hh hhb x).const_mul c₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [inner]
  rw [intervalIntegral.integral_add ((ho g hg hgb).const_mul c₁) ((ho h hh hhb).const_mul c₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- `I_C(ξ) = ∫∫_{[-ρ,ρ]²} gC`. -/
def ICdisk (ρ ξ₁ ξ₂ : ℝ) : ℝ := ∫ v₁ in (-ρ)..ρ, ∫ v₂ in (-ρ)..ρ, gC ρ ξ₁ ξ₂ v₁ v₂

lemma expand_basis (τ : Trig) (hcos : τ = trigCos ∨ τ = trigSin) (ρ ξ₁ ξ₂ b₁ b₂ : ℝ) (hρ : 0 ≤ ρ) :
    ∫ v₁ in (-ρ)..ρ, ∫ v₂ in (-ρ)..ρ,
        τ.θ (2 * π * (ξ₁ * (v₁ + b₁) + ξ₂ * (v₂ + b₂))) * psiD ρ v₁ v₂ =
      τ.θ (2 * π * (ξ₁ * b₁ + ξ₂ * b₂)) * ICdisk ρ ξ₁ ξ₂ := by
  set B := 2 * π * (ξ₁ * b₁ + ξ₂ * b₂)
  have hS : ∫ v₁ in (-ρ)..ρ, ∫ v₂ in (-ρ)..ρ, gS ρ ξ₁ ξ₂ v₁ v₂ = 0 := double_S hρ ξ₁ ξ₂
  rcases hcos with h | h <;> subst h
  · have e : ∀ v₁ v₂, trigCos.θ (2 * π * (ξ₁ * (v₁ + b₁) + ξ₂ * (v₂ + b₂))) * psiD ρ v₁ v₂ =
        Real.cos B * gC ρ ξ₁ ξ₂ v₁ v₂ + (-Real.sin B) * gS ρ ξ₁ ξ₂ v₁ v₂ := by
      intro v₁ v₂
      simp only [trigCos, gC, gS, psiD]
      split_ifs
      · rw [show 2 * π * (ξ₁ * (v₁ + b₁) + ξ₂ * (v₂ + b₂)) = 2 * π * (ξ₁ * v₁ + ξ₂ * v₂) + B by ring,
          Real.cos_add]; ring
      · ring
    simp_rw [e]
    rw [iter_lin _ _ (gC_meas ρ ξ₁ ξ₂) (gS_meas ρ ξ₁ ξ₂) (abs_gC_le ρ ξ₁ ξ₂) (abs_gS_le ρ ξ₁ ξ₂) _ _
      (by linarith), hS]
    simp [ICdisk, trigCos]
  · have e : ∀ v₁ v₂, trigSin.θ (2 * π * (ξ₁ * (v₁ + b₁) + ξ₂ * (v₂ + b₂))) * psiD ρ v₁ v₂ =
        Real.sin B * gC ρ ξ₁ ξ₂ v₁ v₂ + Real.cos B * gS ρ ξ₁ ξ₂ v₁ v₂ := by
      intro v₁ v₂
      simp only [trigSin, gC, gS, psiD]
      split_ifs
      · rw [show 2 * π * (ξ₁ * (v₁ + b₁) + ξ₂ * (v₂ + b₂)) = 2 * π * (ξ₁ * v₁ + ξ₂ * v₂) + B by ring,
          Real.sin_add]; ring
      · ring
    simp_rw [e]
    rw [iter_lin _ _ (gC_meas ρ ξ₁ ξ₂) (gS_meas ρ ξ₁ ξ₂) (abs_gC_le ρ ξ₁ ξ₂) (abs_gS_le ρ ξ₁ ξ₂) _ _
      (by linarith), hS]
    simp [ICdisk, trigSin]

end

end TorquatoStillinger
