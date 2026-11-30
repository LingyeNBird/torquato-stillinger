import TorquatoStillinger.Kendall.HorizLS
import TorquatoStillinger.Kendall.Ball3

/-!
# Horizontal part in three dimensions

Stacked copies of one planar crystal at separated heights. For a fixed height `y` the in-plane
error is a sum of planar crystal errors with radii `ρᵢ(y) = √(R² - (Yᵢ - y)²)₊`; its Fourier
coefficients are `A⁻¹ S_b(k) Σᵢ IC(ρᵢ, k)` (step B1). Integrating in `y` and using the large sieve
in `y` with the 3D ball decay gives `O(R²)` (steps B2, B3).
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Real Finset Function UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {bs : Finset (ℝ × ℝ)} {T₁ T₂ : ℝ} {K : ℕ}

/-- `coefK_eq` for `0 ≤ ρ`. -/
lemma coefK_eq0 {ρ : ℝ} (τ : Trig) (hτ : τ = trigCos ∨ τ = trigSin) (h1 : 0 < T₁) (h2 : 0 < T₂)
    (hρ : 0 ≤ ρ)
    (hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) (n : Fin 2 → ℤ) :
    coefK τ bs T₁ T₂ ρ K n = ∑ b ∈ bs, (T₁ * T₂)⁻¹ *
      (τ.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2)) * ICdisk ρ (n 0 / T₁) (n 1 / T₂)) := by
  unfold coefK
  rw [coeff_cK τ h1 h2 hρ (n 0) (n 1) hK]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [intervalIntegral.integral_const_mul, expand_basis τ hτ ρ _ _ b.1 b.2 hρ, mul_inv]
  ring

lemma ICdisk_zero0 {ρ : ℝ} (hρ : 0 ≤ ρ) : ICdisk ρ 0 0 = π * ρ ^ 2 := by
  rcases hρ.lt_or_eq with h | h
  · exact ICdisk_zero h
  · subst h
    unfold ICdisk
    rw [neg_zero, intervalIntegral.integral_same]; ring

/-- Integral of a trigonometric monomial over the unit square. -/
lemma trig_square_zero (τ : Trig) (hτ : τ = trigCos ∨ τ = trigSin) (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) = 0 := by
  by_cases h1 : n 1 = 0
  · have h0 : n 0 ≠ 0 := by
      intro h0; apply hn; funext i; fin_cases i
      · exact h0
      · exact h1
    simp only [h1, Int.cast_zero, zero_mul, add_zero, intervalIntegral.integral_const, sub_zero,
      one_smul]
    rcases hτ with h | h <;> subst h
    · simpa [trigCos, mul_assoc] using int_cos_int (n 0) h0
    · simpa [trigSin, mul_assoc] using int_sin_int (n 0) h0
  · have hC := int_cos_int (n 1) h1
    have hS := int_sin_int (n 1) h1
    have inner : ∀ x, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) = 0 := by
      intro x
      have hi1 : IntervalIntegrable (fun y => Real.cos (2 * π * n 1 * y)) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable (fun y => Real.sin (2 * π * n 1 * y)) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rcases hτ with h | h <;> subst h
      · have e : ∀ y, trigCos.θ (2 * π * (n 0 * x + n 1 * y)) =
            Real.cos (2 * π * n 0 * x) * Real.cos (2 * π * n 1 * y) -
              Real.sin (2 * π * n 0 * x) * Real.sin (2 * π * n 1 * y) := by
          intro y; simp only [trigCos]
          rw [show 2 * π * (n 0 * x + n 1 * y) = 2 * π * n 0 * x + 2 * π * n 1 * y by ring, Real.cos_add]
        simp_rw [e]
        rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hC, hS]; ring
      · have e : ∀ y, trigSin.θ (2 * π * (n 0 * x + n 1 * y)) =
            Real.sin (2 * π * n 0 * x) * Real.cos (2 * π * n 1 * y) +
              Real.cos (2 * π * n 0 * x) * Real.sin (2 * π * n 1 * y) := by
          intro y; simp only [trigSin]
          rw [show 2 * π * (n 0 * x + n 1 * y) = 2 * π * n 0 * x + 2 * π * n 1 * y by ring, Real.sin_add]
        simp_rw [e]
        rw [intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hC, hS]; ring
    simp_rw [inner]; simp

/-! ### B1: a fixed height -/

lemma coefG_sum (τ : Trig) (I : Finset ℕ) (f : ℕ → ℝ → ℝ → ℝ) (hf : ∀ i, Measurable (uncurry (f i)))
    (C : ℕ → ℝ) (hC : ∀ i x y, |f i x y| ≤ C i) (n : Fin 2 → ℤ) :
    coefG τ (fun x y => ∑ i ∈ I, f i x y) n = ∑ i ∈ I, coefG τ (f i) n := by
  unfold coefG
  have hm := fun i => tau_f_meas (hf i) (hC i) τ n
  have hb := fun i => tau_f_bound (hf i) (hC i) τ n
  have inner : ∀ x, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * ∑ i ∈ I, f i x y =
      ∑ i ∈ I, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * f i x y := by
    intro x
    rw [← intervalIntegral.integral_finsetSum (fun i _ => ii_of _ (hm i) _ (hb i) x)]
    congr 1; funext y; rw [Finset.mul_sum]
  simp_rw [inner]
  rw [intervalIntegral.integral_finsetSum (fun i _ => io_of _ (hm i) _ (hb i))]

lemma coefG_sub_const (τ : Trig) (f : ℝ → ℝ → ℝ) (hf : Measurable (uncurry f)) (C : ℝ)
    (hC : ∀ x y, |f x y| ≤ C) (c : ℝ) (n : Fin 2 → ℤ) :
    coefG τ (fun x y => f x y - c) n =
      coefG τ f n - c * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) := by
  unfold coefG
  have hm := tau_f_meas hf hC τ n
  have hb := tau_f_bound hf hC τ n
  have hmT : Measurable (uncurry fun x y => τ.θ (2 * π * (n 0 * x + n 1 * y))) :=
    τ.cont.measurable.comp (by fun_prop)
  have hbT : ∀ x y, |τ.θ (2 * π * (n 0 * x + n 1 * y))| ≤ 1 := fun x y => τ.bnd _
  have inner : ∀ x, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * (f x y - c) =
      (∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * f x y) -
        c * ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) := by
    intro x
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (ii_of _ hm _ hb x)
      ((ii_of _ hmT _ hbT x).const_mul c)]
    congr 1; funext y; ring
  simp_rw [inner]
  rw [intervalIntegral.integral_sub (io_of _ hm _ hb) ((io_of _ hmT _ hbT).const_mul c),
    intervalIntegral.integral_const_mul]

variable (bs T₁ T₂ K) in
/-- Sum of planar crystal errors with radii `ρs i`, `i ∈ I`. -/
def Fsum (I : Finset ℕ) (ρs : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ I, (cKc bs T₁ T₂ (ρs i) K x y - bs.card * (π * ρs i ^ 2) / (T₁ * T₂))

section B1

variable {I : Finset ℕ} {ρs : ℕ → ℝ} {R : ℝ}

lemma Fsum_meas : Measurable (uncurry (Fsum bs T₁ T₂ K I ρs)) := by
  show Measurable (fun p : ℝ × ℝ => ∑ i ∈ I, (cKc bs T₁ T₂ (ρs i) K p.1 p.2 -
    bs.card * (π * ρs i ^ 2) / (T₁ * T₂)))
  exact Finset.measurable_sum _ (fun i _ =>
    (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρs i) (K := K)).sub_const _)

/-- A crude uniform bound. -/
def CF (bs : Finset (ℝ × ℝ)) (T₁ T₂ : ℝ) (K : ℕ) (I : Finset ℕ) (ρs : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, (Cb bs K + |bs.card * (π * ρs i ^ 2) / (T₁ * T₂)|)

lemma Fsum_abs (x y : ℝ) : |Fsum bs T₁ T₂ K I ρs x y| ≤ CF bs T₁ T₂ K I ρs := by
  unfold Fsum CF
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  exact (abs_sub _ _).trans (by linarith [cK_abs (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρs i) (K := K) x y])

/-- Bound on the Fourier coefficients of `Fsum`. -/
lemma coef_Fsum_le (h1 : 0 < T₁) (h2 : 0 < T₂) (hρs : ∀ i, 0 ≤ ρs i ∧ ρs i ≤ R)
    (hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -R ∧ R ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -R ∧ R ≤ -b.2 + (K + 1) * T₂)) (n : Fin 2 → ℤ) :
    ‖mFourierCoeff (Ftor (Fsum bs T₁ T₂ K I ρs)) n‖ ^ 2 ≤
      if n = 0 then 0 else
        2 * (bs.card * (T₁ * T₂)⁻¹) ^ 2 * (∑ i ∈ I, ICdisk (ρs i) (n 0 / T₁) (n 1 / T₂)) ^ 2 := by
  have hKi : ∀ i, ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -ρs i ∧ ρs i ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρs i ∧ ρs i ≤ -b.2 + (K + 1) * T₂) := by
    intro i b hb
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hK b hb
    have := hρs i
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set f : ℕ → ℝ → ℝ → ℝ := fun i x y => cKc bs T₁ T₂ (ρs i) K x y - bs.card * (π * ρs i ^ 2) / (T₁ * T₂)
  have hfm : ∀ i, Measurable (uncurry (f i)) := fun i =>
    (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρs i) (K := K)).sub_const _
  have hfb : ∀ i x y, |f i x y| ≤ Cb bs K + |bs.card * (π * ρs i ^ 2) / (T₁ * T₂)| := by
    intro i x y
    exact (abs_sub _ _).trans (by linarith [cK_abs (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρs i) (K := K) x y])
  have hcm : ∀ i, Measurable (uncurry (cKc bs T₁ T₂ (ρs i) K)) := fun i => cK_meas
  have hcoef : ∀ τ : Trig, coefG τ (Fsum bs T₁ T₂ K I ρs) n = ∑ i ∈ I, (coefK τ bs T₁ T₂ (ρs i) K n -
      bs.card * (π * ρs i ^ 2) / (T₁ * T₂) *
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y))) := by
    intro τ
    rw [show Fsum bs T₁ T₂ K I ρs = fun x y => ∑ i ∈ I, f i x y from rfl, coefG_sum τ I f hfm _ hfb]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact coefG_sub_const τ _ (hcm i) _ (fun x y => cK_abs x y) _ n
  rw [Ftor_coeff Fsum_meas Fsum_abs, norm_sq_coeff, hcoef, hcoef]
  have hvol : 0 < T₁ * T₂ := mul_pos h1 h2
  split_ifs with hn
  · -- the zero frequency vanishes
    subst hn
    have hz : ∀ i ∈ I, coefK trigCos bs T₁ T₂ (ρs i) K 0 - bs.card * (π * ρs i ^ 2) / (T₁ * T₂) *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, trigCos.θ (2 * π * (((0 : Fin 2 → ℤ) 0 : ℤ) * x +
          ((0 : Fin 2 → ℤ) 1 : ℤ) * y))) = 0 := by
      intro i _
      rw [coefK_eq0 trigCos (Or.inl rfl) h1 h2 (hρs i).1 (hKi i) 0]
      simp only [Pi.zero_apply, Int.cast_zero, zero_div, zero_mul, add_zero, mul_zero, trigCos,
        Real.cos_zero, one_mul, Finset.sum_const, nsmul_eq_mul, ICdisk_zero0 (hρs i).1,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      field_simp; ring
    have hz' : ∀ i ∈ I, coefK trigSin bs T₁ T₂ (ρs i) K 0 - bs.card * (π * ρs i ^ 2) / (T₁ * T₂) *
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, trigSin.θ (2 * π * (((0 : Fin 2 → ℤ) 0 : ℤ) * x +
          ((0 : Fin 2 → ℤ) 1 : ℤ) * y))) = 0 := by
      intro i _
      unfold coefK
      simp [trigSin]
    rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero hz']; norm_num
  · simp only [trig_square_zero trigCos (Or.inl rfl) n hn, trig_square_zero trigSin (Or.inr rfl) n hn,
      mul_zero, sub_zero]
    have hexp : ∀ τ : Trig, τ = trigCos ∨ τ = trigSin → ∑ i ∈ I, coefK τ bs T₁ T₂ (ρs i) K n =
        (T₁ * T₂)⁻¹ * (∑ b ∈ bs, τ.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))) *
          ∑ i ∈ I, ICdisk (ρs i) (n 0 / T₁) (n 1 / T₂) := by
      intro τ hτ
      simp_rw [coefK_eq0 τ hτ h1 h2 (hρs _).1 (hKi _) n]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    rw [hexp trigCos (Or.inl rfl), hexp trigSin (Or.inr rfl)]
    have hsq : ∀ τ : Trig, (∑ b ∈ bs, τ.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))) ^ 2 ≤
        (bs.card : ℝ) ^ 2 := by
      intro τ
      have : |∑ b ∈ bs, τ.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))| ≤ bs.card := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ b ∈ bs, |τ.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))| ≤ ∑ _b ∈ bs, (1 : ℝ) :=
              Finset.sum_le_sum (fun b _ => τ.bnd _)
          _ = bs.card := by simp
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    set S := ∑ i ∈ I, ICdisk (ρs i) (n 0 / T₁) (n 1 / T₂)
    have hC := hsq trigCos; have hS := hsq trigSin
    have hS2 : 0 ≤ ((T₁ * T₂)⁻¹) ^ 2 * S ^ 2 := by positivity
    calc ((T₁ * T₂)⁻¹ * (∑ b ∈ bs, trigCos.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))) * S) ^ 2 +
          ((T₁ * T₂)⁻¹ * (∑ b ∈ bs, trigSin.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))) * S) ^ 2
        = ((T₁ * T₂)⁻¹) ^ 2 * S ^ 2 * ((∑ b ∈ bs, trigCos.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))) ^ 2 +
          (∑ b ∈ bs, trigSin.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2))) ^ 2) := by ring
      _ ≤ ((T₁ * T₂)⁻¹) ^ 2 * S ^ 2 * (2 * (bs.card : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hS2; linarith
      _ = 2 * (bs.card * (T₁ * T₂)⁻¹) ^ 2 * S ^ 2 := by ring

end B1

end

end TorquatoStillinger
