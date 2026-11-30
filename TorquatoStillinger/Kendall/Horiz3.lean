module

public import TorquatoStillinger.Kendall.HorizLS
public import TorquatoStillinger.Kendall.Ball3
public import TorquatoStillinger.Kendall.Box
public import Mathlib.Algebra.Module.ZLattice.Summable

@[expose] public section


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

lemma coefG_sum {ι : Type*} (τ : Trig) (I : Finset ι) (f : ι → ℝ → ℝ → ℝ) (hf : ∀ i, Measurable (uncurry (f i)))
    (C : ι → ℝ) (hC : ∀ i x y, |f i x y| ≤ C i) (n : Fin 2 → ℤ) :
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
def Fsum {ι : Type*} (I : Finset ι) (ρs : ι → ℝ) (x y : ℝ) : ℝ :=
  ∑ i ∈ I, (cKc bs T₁ T₂ (ρs i) K x y - bs.card * (π * ρs i ^ 2) / (T₁ * T₂))

section B1

variable {ι : Type*} {I : Finset ι} {ρs : ι → ℝ} {R : ℝ}

lemma Fsum_meas : Measurable (uncurry (Fsum bs T₁ T₂ K I ρs)) := by
  show Measurable (fun p : ℝ × ℝ => ∑ i ∈ I, (cKc bs T₁ T₂ (ρs i) K p.1 p.2 -
    bs.card * (π * ρs i ^ 2) / (T₁ * T₂)))
  exact Finset.measurable_sum _ (fun i _ =>
    (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρs i) (K := K)).sub_const _)

/-- A crude uniform bound. -/
def CF {ι : Type*} (bs : Finset (ℝ × ℝ)) (T₁ T₂ : ℝ) (K : ℕ) (I : Finset ι) (ρs : ι → ℝ) : ℝ :=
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
  set f : ι → ℝ → ℝ → ℝ := fun i x y => cKc bs T₁ T₂ (ρs i) K x y - bs.card * (π * ρs i ^ 2) / (T₁ * T₂)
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

/-! ### B3a/B3b: from iterated interval integrals to the 3D ball transform -/

lemma interval_eq_full (f : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ x, ρ < |x| → f x = 0) :
    ∫ x in (-ρ)..ρ, f x = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h x ?_)
  simp only [Set.mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; exact hx

/-- Integrability of a bounded function supported in a closed bounded set of `ℝ × ℝ`. -/
lemma integrable_sq_supp (g : ℝ × ℝ → ℝ) (hg : Measurable g) (C ρ : ℝ) (hρ : 0 ≤ ρ) (hC : ∀ p, |g p| ≤ C)
    (hs : ∀ p : ℝ × ℝ, ρ < |p.1| ∨ ρ < |p.2| → g p = 0) : Integrable g := by
  have hset : g = (Set.Icc (-ρ) ρ ×ˢ Set.Icc (-ρ) ρ).indicator g := by
    funext p
    by_cases hp : p ∈ Set.Icc (-ρ) ρ ×ˢ Set.Icc (-ρ) ρ
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      apply hs
      simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hp
      rcases hp with (h | h) | (h | h)
      · left; rw [abs_of_neg (by linarith)]; linarith
      · left; rw [abs_of_pos (by linarith)]; exact h
      · right; rw [abs_of_neg (by linarith)]; linarith
      · right; rw [abs_of_pos (by linarith)]; exact h
  rw [hset, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
  exact box_integrableOn g hg C hC _ _ _ _

lemma gC_supp {ρ ξ₁ ξ₂ : ℝ} (hρ : 0 ≤ ρ) (p : ℝ × ℝ) (h : ρ < |p.1| ∨ ρ < |p.2|) :
    gC ρ ξ₁ ξ₂ p.1 p.2 = 0 := by
  unfold gC; rw [if_neg]; push Not
  rcases h with h | h
  · have : ρ ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; nlinarith
    nlinarith [sq_nonneg p.2]
  · have : ρ ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; nlinarith
    nlinarith [sq_nonneg p.1]

lemma gS_supp {ρ ξ₁ ξ₂ : ℝ} (hρ : 0 ≤ ρ) (p : ℝ × ℝ) (h : ρ < |p.1| ∨ ρ < |p.2|) :
    gS ρ ξ₁ ξ₂ p.1 p.2 = 0 := by
  unfold gS; rw [if_neg]; push Not
  rcases h with h | h
  · have : ρ ^ 2 < p.1 ^ 2 := by rw [← sq_abs p.1]; nlinarith
    nlinarith [sq_nonneg p.2]
  · have : ρ ^ 2 < p.2 ^ 2 := by rw [← sq_abs p.2]; nlinarith
    nlinarith [sq_nonneg p.1]

/-- Iterated interval integral over `[-ρ, ρ]²` = integral over the plane. -/
lemma iter_eq_full (g : ℝ → ℝ → ℝ) (hg : Measurable (uncurry g)) {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hC : ∀ x y, |g x y| ≤ C) (hs : ∀ p : ℝ × ℝ, ρ < |p.1| ∨ ρ < |p.2| → g p.1 p.2 = 0) :
    ∫ x in (-ρ)..ρ, ∫ y in (-ρ)..ρ, g x y = ∫ p : ℝ × ℝ, g p.1 p.2 := by
  have hint : Integrable (fun p : ℝ × ℝ => g p.1 p.2) :=
    integrable_sq_supp _ hg C ρ hρ (fun p => hC p.1 p.2) hs
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  have inner : ∀ x, ∫ y in (-ρ)..ρ, g x y = ∫ y, g x y := fun x =>
    interval_eq_full (g x) hρ (fun y hy => hs (x, y) (Or.inr hy))
  simp_rw [inner]
  refine interval_eq_full _ hρ (fun x hx => ?_)
  have : ∀ y, g x y = 0 := fun y => hs (x, y) (Or.inl hx)
  simp [this]

lemma ICdisk_full {ρ : ℝ} (hρ : 0 ≤ ρ) (b c : ℝ) :
    ICdisk ρ b c = ∫ p : ℝ × ℝ, gC ρ b c p.1 p.2 :=
  iter_eq_full _ (gC_meas ρ b c) hρ (C := 1) (fun x y => by
    unfold gC; split_ifs
    · exact Real.abs_cos_le_one _
    · simp) (fun p h => gC_supp hρ p h)

lemma ISdisk_full_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (b c : ℝ) :
    ∫ p : ℝ × ℝ, gS ρ b c p.1 p.2 = 0 := by
  rw [← iter_eq_full _ (gS_meas ρ b c) hρ (C := 1) (fun x y => by
    unfold gS; split_ifs
    · exact Real.abs_sin_le_one _
    · simp) (fun p h => gS_supp hρ p h)]
  exact double_S hρ b c

lemma ICdisk_nonpos_radius (b c : ℝ) : ICdisk 0 b c = 0 := by
  unfold ICdisk; rw [neg_zero, intervalIntegral.integral_same]

/-- **Slicing the 3D ball transform** into disk transforms. -/
lemma ball3F_slice (R a b c : ℝ) (hR : 0 ≤ R) :
    ball3F R a b c = ∫ t in (-R)..R, Real.cos (2 * π * a * t) * ICdisk (Real.sqrt (R ^ 2 - t ^ 2)) b c := by
  unfold ball3F
  set F : ℝ × (ℝ × ℝ) → ℝ := fun v => if v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤ R ^ 2 then
    Real.cos (2 * π * (a * v.1 + b * v.2.1 + c * v.2.2)) else 0 with hF
  have hS : IsCompact {v : ℝ × (ℝ × ℝ) | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤ R ^ 2} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × (ℝ × ℝ))) (r := R)).subset (fun v hv => ?_)
      simp only [Set.mem_ofPred_eq] at hv
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      refine ⟨?_, ?_, ?_⟩ <;> apply abs_le_of_sq_le_sq' _ hR |> fun h => abs_le.mpr h <;>
        nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have hFind : F = {v : ℝ × (ℝ × ℝ) | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤ R ^ 2}.indicator
      (fun v => Real.cos (2 * π * (a * v.1 + b * v.2.1 + c * v.2.2))) := by
    funext v; simp only [hF, Set.indicator_apply, Set.mem_ofPred_eq]
  have hint : Integrable F := by
    rw [hFind, integrable_indicator_iff (hS.isClosed.measurableSet)]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact hS
  rw [Measure.volume_eq_prod, integral_prod F (by rw [← Measure.volume_eq_prod]; exact hint)]
  have inner : ∀ t, ∫ w : ℝ × ℝ, F (t, w) =
      Real.cos (2 * π * a * t) * ICdisk (Real.sqrt (R ^ 2 - t ^ 2)) b c := by
    intro t
    by_cases ht : t ^ 2 ≤ R ^ 2
    · set ρ := Real.sqrt (R ^ 2 - t ^ 2)
      have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
      have hρ2 : ρ ^ 2 = R ^ 2 - t ^ 2 := Real.sq_sqrt (by linarith)
      have hpt : ∀ w : ℝ × ℝ, F (t, w) = Real.cos (2 * π * a * t) * gC ρ b c w.1 w.2 -
          Real.sin (2 * π * a * t) * gS ρ b c w.1 w.2 := by
        intro w
        simp only [hF, gC, gS]
        by_cases hw : w.1 ^ 2 + w.2 ^ 2 ≤ ρ ^ 2
        · rw [if_pos (by linarith), if_pos hw, if_pos hw,
            show 2 * π * (a * t + b * w.1 + c * w.2) = 2 * π * a * t + 2 * π * (b * w.1 + c * w.2) by ring,
            Real.cos_add]
        · rw [if_neg (by intro h; apply hw; linarith), if_neg hw, if_neg hw]; ring
      simp_rw [hpt]
      have i1 : Integrable (fun w : ℝ × ℝ => gC ρ b c w.1 w.2) :=
        integrable_sq_supp _ (gC_meas ρ b c) 1 ρ hρ (fun p => by
          unfold gC; split_ifs
          · exact Real.abs_cos_le_one _
          · simp) (fun p h => gC_supp hρ p h)
      have i2 : Integrable (fun w : ℝ × ℝ => gS ρ b c w.1 w.2) :=
        integrable_sq_supp _ (gS_meas ρ b c) 1 ρ hρ (fun p => by
          unfold gS; split_ifs
          · exact Real.abs_sin_le_one _
          · simp) (fun p h => gS_supp hρ p h)
      rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
        ISdisk_full_zero hρ, ← ICdisk_full hρ]
      ring
    · have hz : ∀ w : ℝ × ℝ, F (t, w) = 0 := by
        intro w; simp only [hF]; rw [if_neg]; push Not at ht ⊢; nlinarith [sq_nonneg w.1, sq_nonneg w.2]
      simp_rw [hz]
      rw [integral_zero, Real.sqrt_eq_zero'.mpr (by push Not at ht; linarith), ICdisk_nonpos_radius, mul_zero]
  simp_rw [inner]
  refine (interval_eq_full _ hR (fun t ht => ?_)).symm
  have : R ^ 2 - t ^ 2 ≤ 0 := by
    have : R ^ 2 < t ^ 2 := by rw [← sq_abs t]; nlinarith
    linarith
  rw [Real.sqrt_eq_zero'.mpr this, ICdisk_nonpos_radius, mul_zero]

/-! ### B3c: one-dimensional Parseval for a periodised profile -/

/-- Coefficients of a function of `y` alone vanish off the column `n₀ = 0`. -/
lemma coef_yonly_zero (A : ℝ → ℝ) (hA : Measurable A) (C : ℝ) (hAb : ∀ y, |A y| ≤ C)
    (τ : Trig) (hτ : τ = trigCos ∨ τ = trigSin) (n : Fin 2 → ℤ) (hn : n 0 ≠ 0) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * A y = 0 := by
  have hi : ∀ τ' : Trig, IntervalIntegrable (fun y => τ'.θ (2 * π * n 1 * y) * A y) volume 0 1 := by
    intro τ'
    refine bounded_interval_integrable ((τ'.cont.measurable.comp (by fun_prop)).mul hA) C
      (fun y => ?_) 0 1
    show |τ'.θ (2 * π * n 1 * y) * A y| ≤ _
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (τ'.bnd _)).trans (hAb y)
  have hiC : IntervalIntegrable (fun y => Real.cos (2 * π * n 1 * y) * A y) volume 0 1 := hi trigCos
  have hiS : IntervalIntegrable (fun y => Real.sin (2 * π * n 1 * y) * A y) volume 0 1 := hi trigSin
  set Cy := ∫ y in (0 : ℝ)..1, Real.cos (2 * π * n 1 * y) * A y
  set Sy := ∫ y in (0 : ℝ)..1, Real.sin (2 * π * n 1 * y) * A y
  have key : ∃ p q : ℝ, ∀ x, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * A y =
      p * Real.cos (2 * π * n 0 * x) + q * Real.sin (2 * π * n 0 * x) := by
    rcases hτ with h | h <;> subst h
    · refine ⟨Cy, -Sy, fun x => ?_⟩
      have e : ∀ y, trigCos.θ (2 * π * (n 0 * x + n 1 * y)) * A y =
          Real.cos (2 * π * n 0 * x) * (Real.cos (2 * π * n 1 * y) * A y) -
            Real.sin (2 * π * n 0 * x) * (Real.sin (2 * π * n 1 * y) * A y) := by
        intro y; simp only [trigCos]
        rw [show 2 * π * (n 0 * x + n 1 * y) = 2 * π * n 0 * x + 2 * π * n 1 * y by ring, Real.cos_add]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_sub (hiC.const_mul _) (hiS.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    · refine ⟨Sy, Cy, fun x => ?_⟩
      have e : ∀ y, trigSin.θ (2 * π * (n 0 * x + n 1 * y)) * A y =
          Real.sin (2 * π * n 0 * x) * (Real.cos (2 * π * n 1 * y) * A y) +
            Real.cos (2 * π * n 0 * x) * (Real.sin (2 * π * n 1 * y) * A y) := by
        intro y; simp only [trigSin]
        rw [show 2 * π * (n 0 * x + n 1 * y) = 2 * π * n 0 * x + 2 * π * n 1 * y by ring, Real.sin_add]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_add (hiC.const_mul _) (hiS.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
  obtain ⟨p, q, hpq⟩ := key
  simp_rw [hpq]
  have hc : IntervalIntegrable (fun x => p * Real.cos (2 * π * n 0 * x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs : IntervalIntegrable (fun x => q * Real.sin (2 * π * n 0 * x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_cos_int _ hn, int_sin_int _ hn]
  ring

section B3c

variable {N : ℕ} {Y : ℕ → ℝ} {P R : ℝ} {g : ℝ → ℝ} {Kc : ℕ}

variable (N Y P g Kc) in
/-- The periodised profile in the normalised coordinate `y ∈ [0, 1]`. -/
def Phi (y : ℝ) : ℝ := ∑ i ∈ range N, ∑ m ∈ Finset.Icc (-(Kc : ℤ)) Kc, g (P * y - Y i - m * P)

lemma Phi_meas (hg : Measurable g) : Measurable (Phi N Y P g Kc) :=
  Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun m _ => hg.comp (by fun_prop)))

lemma Phi_abs {Cg : ℝ} (hgb : ∀ t, |g t| ≤ Cg) (y : ℝ) :
    |Phi N Y P g Kc y| ≤ N * ((2 * Kc + 1) * Cg) := by
  unfold Phi
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm : ∀ i ∈ range N, |∑ m ∈ Finset.Icc (-(Kc : ℤ)) Kc, g (P * y - Y i - m * P)| ≤ (2 * Kc + 1) * Cg := by
    intro i _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.Icc (-(Kc : ℤ)) Kc, |g (P * y - Y i - m * P)| ≤ ∑ _m ∈ Finset.Icc (-(Kc : ℤ)) Kc, Cg :=
          Finset.sum_le_sum (fun m _ => hgb _)
      _ = (2 * Kc + 1) * Cg := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          rw [show ((Kc : ℤ) + 1 - -(Kc : ℤ)).toNat = 2 * Kc + 1 by omega]; push_cast; ring
  refine (Finset.sum_le_sum hm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Fourier coefficient of the profile along `y`. -/
lemma Phi_coef (τ : Trig) (hτ : τ = trigCos ∨ τ = trigSin) (hP : 0 < P) (hR : 0 ≤ R)
    (hg : Measurable g) {Cg : ℝ} (hgb : ∀ t, |g t| ≤ Cg) (hge : ∀ t, g (-t) = g t)
    (hgs : ∀ t, R < |t| → g t = 0)
    (hcov : ∀ i < N, -Y i - Kc * P ≤ -R ∧ R ≤ -Y i + (Kc + 1) * P) (n1 : ℤ) :
    ∫ y in (0 : ℝ)..1, τ.θ (2 * π * n1 * y) * Phi N Y P g Kc y =
      P⁻¹ * (∫ v in (-R)..R, Real.cos (2 * π * (n1 / P) * v) * g v) *
        ∑ i ∈ range N, τ.θ (2 * π * (n1 * Y i / P)) := by
  have hθm : Measurable τ.θ := τ.cont.measurable
  have hii : ∀ (i : ℕ) (m : ℤ), IntervalIntegrable (fun y => τ.θ (2 * π * n1 * y) * g (P * y - Y i - m * P))
      volume 0 1 := by
    intro i m
    refine bounded_interval_integrable ((hθm.comp (by fun_prop)).mul (hg.comp (by fun_prop))) Cg
      (fun y => ?_) 0 1
    show |τ.θ (2 * π * n1 * y) * g (P * y - Y i - m * P)| ≤ Cg
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (τ.bnd _)).trans (hgb _)
  unfold Phi
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => ii_sum _ _ (fun m _ => hii i m))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [intervalIntegral.integral_finsetSum (fun m _ => hii i m)]
  -- unfolding
  set Φ : ℝ → ℝ → ℝ := fun u w => τ.θ (2 * π * n1 * (u / P)) * g w with hΦ
  have e : ∀ m : ℤ, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * n1 * y) * g (P * y - Y i - m * P) =
      ∫ y in (0 : ℝ)..1, Φ (P * y) (P * y - Y i - m * P) := by
    intro m; apply intervalIntegral.integral_congr; intro y _
    simp only [hΦ]; congr 3; field_simp
  simp_rw [e]
  obtain ⟨c1, c2⟩ := hcov i (Finset.mem_range.mp hi)
  rw [unfold1 Φ P (Y i) R hP Kc
    (fun u w => by
      simp only [hΦ]
      rw [show 2 * π * n1 * ((u + P) / P) = 2 * π * n1 * (u / P) + 2 * π * n1 by field_simp, τ.per_int])
    (fun u w hw => by simp only [hΦ]; rw [hgs w hw, mul_zero])
    (fun d u v => bounded_interval_integrable ((hθm.comp (by fun_prop)).mul hg) Cg (fun w => by
        show |τ.θ (2 * π * n1 * ((w + d) / P)) * g w| ≤ Cg
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (τ.bnd _)).trans (hgb _)) u v)
    c1 c2 hR]
  -- expand the trigonometric factor
  have hoddI : ∫ v in (-R)..R, Real.sin (2 * π * (n1 / P) * v) * g v = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (fun v => Real.sin (2 * π * (n1 / P) * v) * g v)
    simp only [neg_neg, mul_neg, Real.sin_neg, hge, neg_mul] at h
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hiC : IntervalIntegrable (fun v => Real.cos (2 * π * (n1 / P) * v) * g v) volume (-R) R :=
    bounded_interval_integrable ((Real.continuous_cos.measurable.comp (by fun_prop)).mul hg) Cg
      (fun v => by
        show |Real.cos (2 * π * (n1 / P) * v) * g v| ≤ Cg
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hgb _)) _ _
  have hiS : IntervalIntegrable (fun v => Real.sin (2 * π * (n1 / P) * v) * g v) volume (-R) R :=
    bounded_interval_integrable ((Real.continuous_sin.measurable.comp (by fun_prop)).mul hg) Cg
      (fun v => by
        show |Real.sin (2 * π * (n1 / P) * v) * g v| ≤ Cg
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hgb _)) _ _
  set β := 2 * π * (n1 * Y i / P)
  rcases hτ with h | h <;> subst h
  · have ee : ∀ v, trigCos.θ (2 * π * n1 * ((v + Y i) / P)) * g v =
        Real.cos β * (Real.cos (2 * π * (n1 / P) * v) * g v) -
          Real.sin β * (Real.sin (2 * π * (n1 / P) * v) * g v) := by
      intro v; simp only [trigCos, β]
      rw [show 2 * π * n1 * ((v + Y i) / P) = 2 * π * (n1 / P) * v + 2 * π * (n1 * Y i / P) by
        field_simp, Real.cos_add]; ring
    beta_reduce
    rw [intervalIntegral.integral_congr (fun v _ => ee v)]
    rw [intervalIntegral.integral_sub (hiC.const_mul _) (hiS.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hoddI]
    rw [show trigCos.θ β = Real.cos β from rfl]; ring
  · have ee : ∀ v, trigSin.θ (2 * π * n1 * ((v + Y i) / P)) * g v =
        Real.sin β * (Real.cos (2 * π * (n1 / P) * v) * g v) +
          Real.cos β * (Real.sin (2 * π * (n1 / P) * v) * g v) := by
      intro v; simp only [trigSin, β]
      rw [show 2 * π * n1 * ((v + Y i) / P) = 2 * π * (n1 / P) * v + 2 * π * (n1 * Y i / P) by
        field_simp, Real.sin_add]; ring
    beta_reduce
    rw [intervalIntegral.integral_congr (fun v _ => ee v)]
    rw [intervalIntegral.integral_add (hiC.const_mul _) (hiS.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hoddI]
    rw [show trigSin.θ β = Real.sin β from rfl]; ring

end B3c

/-! ### B3d: Parseval + large sieve for the profile -/

section B3d

variable {N : ℕ} {Y : ℕ → ℝ} {P R δ : ℝ} {g : ℝ → ℝ} {Kc : ℕ}

/-- Profile transform `Ĝ(n₁) = ∫ cos(2π n₁ v / P) g(v) dv`. -/
def Ghat (P R : ℝ) (g : ℝ → ℝ) (n1 : ℤ) : ℝ := ∫ v in (-R)..R, Real.cos (2 * π * (n1 / P) * v) * g v

lemma Phi_coef_sq (hP : 0 < P) (hR : 0 ≤ R)
    (hg : Measurable g) {Cg : ℝ} (hgb : ∀ t, |g t| ≤ Cg) (hge : ∀ t, g (-t) = g t)
    (hgs : ∀ t, R < |t| → g t = 0)
    (hcov : ∀ i < N, -Y i - Kc * P ≤ -R ∧ R ≤ -Y i + (Kc + 1) * P) (n : Fin 2 → ℤ) :
    ‖mFourierCoeff (Ftor (fun _ y => Phi N Y P g Kc y)) n‖ ^ 2 =
      if n 0 = 0 then (P⁻¹ * Ghat P R g (n 1)) ^ 2 * ‖Ssum N (fun _ => 1) Y P (n 1)‖ ^ 2 else 0 := by
  have hm : Measurable (uncurry fun (_ : ℝ) (y : ℝ) => Phi N Y P g Kc y) :=
    (Phi_meas hg).comp measurable_snd
  have hb : ∀ x y, |(fun (_ : ℝ) (y : ℝ) => Phi N Y P g Kc y) x y| ≤ N * ((2 * Kc + 1) * Cg) :=
    fun x y => Phi_abs hgb y
  rw [Ftor_coeff hm hb, norm_sq_coeff]
  split_ifs with hn
  · have hcol : ∀ τ : Trig, τ = trigCos ∨ τ = trigSin → coefG τ (fun _ y => Phi N Y P g Kc y) n =
        P⁻¹ * Ghat P R g (n 1) * ∑ i ∈ range N, τ.θ (2 * π * (n 1 * Y i / P)) := by
      intro τ hτ
      unfold coefG
      simp only [hn, Int.cast_zero, zero_mul, zero_add]
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
      rw [show (fun y => τ.θ (2 * π * (n 1 * y)) * Phi N Y P g Kc y) =
        fun y => τ.θ (2 * π * n 1 * y) * Phi N Y P g Kc y by funext y; ring_nf]
      exact Phi_coef τ hτ hP hR hg hgb hge hgs hcov (n 1)
    rw [hcol trigCos (Or.inl rfl), hcol trigSin (Or.inr rfl)]
    have hS : Ssum N (fun _ => 1) Y P (n 1) = ∑ i ∈ range N, ee (n 1 * Y i / P) := by
      unfold Ssum; simp
    rw [hS, norm_sq_sum_ee]
    simp only [trigCos, trigSin]
    have e : ∀ i, 2 * π * (n 1 * Y i / P) = 2 * π * ((n 1 : ℝ) * Y i / P) := fun i => rfl
    ring
  · rw [show coefG trigCos (fun _ y => Phi N Y P g Kc y) n = 0 from
      coef_yonly_zero _ (Phi_meas hg) _ (Phi_abs hgb) trigCos (Or.inl rfl) n hn,
      show coefG trigSin (fun _ y => Phi N Y P g Kc y) n = 0 from
      coef_yonly_zero _ (Phi_meas hg) _ (Phi_abs hgb) trigSin (Or.inr rfl) n hn]
    ring

/-- **One-dimensional large-sieve bound for the profile.** If `Ĝ(n₁)² ≤ Wb j` on the block
`n₁ = j (Q+1) + t`, `t ≤ Q` (`Q = ⌈P⌉`), and `Wb` is summable, then
`∫₀¹ Φ² ≤ P⁻² · 8 N (Q + 1 + P/δ) · Σ' Wb`. -/
theorem Phi_sq_bound (hP : 0 < P) (hR : 0 ≤ R) (hδ : 0 < δ)
    (hg : Measurable g) {Cg : ℝ} (hgb : ∀ t, |g t| ≤ Cg) (hge : ∀ t, g (-t) = g t)
    (hgs : ∀ t, R < |t| → g t = 0)
    (hcov : ∀ i < N, -Y i - Kc * P ≤ -R ∧ R ≤ -Y i + (Kc + 1) * P)
    (hgap : ∀ i, Y i + δ ≤ Y (i + 1)) (hspan : ∀ i < N, ∀ i' < N, |Y i - Y i'| ≤ P / 2)
    (Wb : ℤ → ℝ) (hW0 : ∀ j, 0 ≤ Wb j) (hWs : Summable Wb)
    (hW : ∀ (j : ℤ) (t : ℕ), t < ⌈P⌉₊ + 1 → Ghat P R g (j * (⌈P⌉₊ + 1 : ℕ) + t) ^ 2 ≤ Wb j) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Phi N Y P g Kc y ^ 2 ≤
      P⁻¹ ^ 2 * (8 * N * (⌈P⌉₊ + 1 + P / δ)) * ∑' j, Wb j := by
  have hm : Measurable (uncurry fun (_ : ℝ) (y : ℝ) => Phi N Y P g Kc y) :=
    (Phi_meas hg).comp measurable_snd
  have hPar := parseval_gen hm (fun x y => Phi_abs (N := N) (Y := Y) (P := P) (Kc := Kc) hgb y)
  rw [← hPar.tsum_eq]
  refine Real.tsum_le_of_sum_le (fun n => by positivity) (fun s => ?_)
  set G : (Fin 2 → ℤ) → ℝ := fun n => ‖mFourierCoeff (Ftor (fun _ y => Phi N Y P g Kc y)) n‖ ^ 2 with hG
  set Q := ⌈P⌉₊
  set LS := 8 * (N : ℝ) * (Q + 1 + P / δ)
  have hLS : 0 ≤ LS := by positivity
  set J : ℕ := s.sup (fun n => (n 1).natAbs)
  set DJ : Finset ℤ := Finset.Icc (-(J : ℤ)) J
  set Φ : ℤ × ℕ → Fin 2 → ℤ := fun q => ![0, q.1 * (Q + 1 : ℕ) + q.2] with hΦ
  set D := DJ ×ˢ range (Q + 1)
  have hG0 : ∀ n, 0 ≤ G n := fun n => by positivity
  have hstep1 : ∑ n ∈ s, G n ≤ ∑ q ∈ D, G (Φ q) := by
    rw [← Finset.sum_filter_of_ne (p := fun n : Fin 2 → ℤ => n 0 = 0) (fun n _ hne => by
      by_contra hc
      apply hne
      simp only [hG]
      rw [Phi_coef_sq hP hR hg hgb hge hgs hcov n, if_neg hc])]
    have hinj : Set.InjOn Φ ↑D := by
      intro q hq q' hq' h
      simp only [D, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq hq'
      have e1 := congrFun h 1
      simp only [hΦ, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one] at e1
      have ht := hq.2; have ht' := hq'.2
      have hj : q.1 = q'.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · have : (q.1 + 1) * ((Q + 1 : ℕ) : ℤ) ≤ q'.1 * ((Q + 1 : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          push_cast at this e1; nlinarith
        · have : (q'.1 + 1) * ((Q + 1 : ℕ) : ℤ) ≤ q.1 * ((Q + 1 : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          push_cast at this e1; nlinarith
      have htt : q.2 = q'.2 := by
        rw [hj] at e1
        have : (q.2 : ℤ) = q'.2 := by linarith
        exact_mod_cast this
      exact Prod.ext hj htt
    have hsub : s.filter (fun n : Fin 2 → ℤ => n 0 = 0) ⊆ D.image Φ := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      have hbound : (n 1).natAbs ≤ J := Finset.le_sup (f := fun n : Fin 2 → ℤ => (n 1).natAbs) hn.1
      have hq0 : (0 : ℤ) < ((Q + 1 : ℕ) : ℤ) := by positivity
      set j := n 1 / ((Q + 1 : ℕ) : ℤ)
      set t := n 1 % ((Q + 1 : ℕ) : ℤ)
      have ht0 : 0 ≤ t := Int.emod_nonneg _ hq0.ne'
      have ht1 : t < ((Q + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hq0
      have hdecomp : j * ((Q + 1 : ℕ) : ℤ) + t = n 1 := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod _ _
      have hjb : |j| ≤ |n 1| := by
        rcases le_or_gt 0 j with hj | hj
        · have : j ≤ j * ((Q + 1 : ℕ) : ℤ) := by nlinarith
          rw [abs_of_nonneg hj, abs_of_nonneg (by linarith)]; linarith
        · have : (j + 1) * ((Q + 1 : ℕ) : ℤ) ≤ j + 1 := by nlinarith
          rw [abs_of_neg hj, abs_of_neg (by nlinarith)]; nlinarith
      simp only [Finset.mem_image]
      refine ⟨(j, t.toNat), ?_, ?_⟩
      · simp only [D, DJ, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        have a1 : |n 1| ≤ J := by rw [Int.abs_eq_natAbs]; exact_mod_cast hbound
        refine ⟨⟨by linarith [neg_abs_le j], by linarith [le_abs_self j]⟩, by omega⟩
      · funext i
        fin_cases i
        · simp [hΦ, hn.2]
        · simp only [hΦ, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
          rw [Int.toNat_of_nonneg ht0]; exact hdecomp
    calc ∑ n ∈ s.filter (fun n : Fin 2 → ℤ => n 0 = 0), G n ≤ ∑ n ∈ D.image Φ, G n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hG0 n)
      _ = ∑ q ∈ D, G (Φ q) := Finset.sum_image hinj
  have hstep2 : ∑ q ∈ D, G (Φ q) ≤ ∑ j ∈ DJ, P⁻¹ ^ 2 * LS * Wb j := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hterm : ∀ t ∈ range (Q + 1), G (Φ (j, t)) ≤
        P⁻¹ ^ 2 * Wb j * ‖Ssum N (fun _ => 1) Y P (j * (Q + 1 : ℕ) + t)‖ ^ 2 := by
      intro t ht
      simp only [hG, hΦ]
      rw [Phi_coef_sq hP hR hg hgb hge hgs hcov]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, if_true]
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (hW j t (Finset.mem_range.mp ht)) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hls := large_sieve N (fun _ => 1) (fun _ => by simp) Y hP hδ hgap hspan (j * (Q + 1 : ℕ)) Q
    push_cast at hls ⊢
    have : 0 ≤ P⁻¹ ^ 2 * Wb j := mul_nonneg (by positivity) (hW0 j)
    calc P⁻¹ ^ 2 * Wb j * ∑ t ∈ range (Q + 1), ‖Ssum N (fun _ => 1) Y P (j * ((Q : ℤ) + 1) + t)‖ ^ 2
        ≤ P⁻¹ ^ 2 * Wb j * (8 * N * (Q + 1 + P / δ)) := mul_le_mul_of_nonneg_left hls this
      _ = P⁻¹ ^ 2 * LS * Wb j := by simp only [LS]; ring
  have hstep3 : ∑ j ∈ DJ, P⁻¹ ^ 2 * LS * Wb j ≤ P⁻¹ ^ 2 * LS * ∑' j, Wb j := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hWs.sum_le_tsum _ (fun j _ => hW0 j)) (by positivity)
  calc ∑ n ∈ s, G n ≤ _ := hstep1
    _ ≤ _ := hstep2
    _ ≤ _ := hstep3

end B3d

/-! ### The plane profile `g(t) = IC(√(R² - t²), ξ)` -/

lemma meas_param_gen {α : Type*} [MeasurableSpace α] (H : α → ℝ → ℝ) (hH : Measurable (uncurry H))
    {a b : ℝ} (hab : a ≤ b) : Measurable (fun w => ∫ v in a..b, H w v) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc a b))).measurable

/-- The plane profile. -/
def gprof (R ξ₁ ξ₂ t : ℝ) : ℝ := ICdisk (Real.sqrt (R ^ 2 - t ^ 2)) ξ₁ ξ₂

lemma gC_abs (ρ ξ₁ ξ₂ v₁ v₂ : ℝ) : |gC ρ ξ₁ ξ₂ v₁ v₂| ≤ 1 := by
  unfold gC; split_ifs
  · exact Real.abs_cos_le_one _
  · simp

lemma gprof_fixed {R : ℝ} (hR : 0 ≤ R) (ξ₁ ξ₂ t : ℝ) :
    gprof R ξ₁ ξ₂ t = ∫ v₁ in (-R)..R, ∫ v₂ in (-R)..R, gC (Real.sqrt (R ^ 2 - t ^ 2)) ξ₁ ξ₂ v₁ v₂ := by
  set ρ := Real.sqrt (R ^ 2 - t ^ 2)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρR : ρ ≤ R := by
    rw [show R = Real.sqrt (R ^ 2) from (Real.sqrt_sq hR).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  unfold gprof
  rw [ICdisk_full hρ, iter_eq_full _ (gC_meas ρ ξ₁ ξ₂) hR (C := 1) (fun x y => gC_abs _ _ _ _ _)
    (fun p h => gC_supp hρ p (by rcases h with h | h <;> [left; right] <;> linarith))]

lemma gprof_meas {R : ℝ} (hR : 0 ≤ R) (ξ₁ ξ₂ : ℝ) : Measurable (gprof R ξ₁ ξ₂) := by
  have e : gprof R ξ₁ ξ₂ = fun t => ∫ v₁ in (-R)..R, ∫ v₂ in (-R)..R,
      gC (Real.sqrt (R ^ 2 - t ^ 2)) ξ₁ ξ₂ v₁ v₂ := funext (gprof_fixed hR ξ₁ ξ₂)
  rw [e]
  have hg3 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      gC (Real.sqrt (R ^ 2 - q.1.1 ^ 2)) ξ₁ ξ₂ q.1.2 q.2) := by
    unfold gC
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hin : Measurable (fun p : ℝ × ℝ => ∫ v₂ in (-R)..R,
      gC (Real.sqrt (R ^ 2 - p.1 ^ 2)) ξ₁ ξ₂ p.2 v₂) :=
    meas_param_gen (fun (p : ℝ × ℝ) v₂ => gC (Real.sqrt (R ^ 2 - p.1 ^ 2)) ξ₁ ξ₂ p.2 v₂) hg3 (by linarith)
  exact meas_param (fun t v₁ => ∫ v₂ in (-R)..R, gC (Real.sqrt (R ^ 2 - t ^ 2)) ξ₁ ξ₂ v₁ v₂) hin
    (by linarith)

lemma gprof_abs {R : ℝ} (hR : 0 ≤ R) (ξ₁ ξ₂ t : ℝ) : |gprof R ξ₁ ξ₂ t| ≤ 4 * R ^ 2 := by
  rw [gprof_fixed hR]
  have hin : ∀ v₁, |∫ v₂ in (-R)..R, gC (Real.sqrt (R ^ 2 - t ^ 2)) ξ₁ ξ₂ v₁ v₂| ≤ 2 * R := by
    intro v₁
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := 1)
      (f := fun v₂ => gC (Real.sqrt (R ^ 2 - t ^ 2)) ξ₁ ξ₂ v₁ v₂)
      (fun v₂ _ => by rw [Real.norm_eq_abs]; exact gC_abs _ _ _ _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R - -R)] at this; linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := 2 * R)
    (f := fun v₁ => ∫ v₂ in (-R)..R, gC (Real.sqrt (R ^ 2 - t ^ 2)) ξ₁ ξ₂ v₁ v₂)
    (fun v₁ _ => by rw [Real.norm_eq_abs]; exact hin v₁)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R - -R)] at this; nlinarith

lemma gprof_even (R ξ₁ ξ₂ t : ℝ) : gprof R ξ₁ ξ₂ (-t) = gprof R ξ₁ ξ₂ t := by
  unfold gprof; rw [neg_sq]

lemma gprof_supp (R ξ₁ ξ₂ t : ℝ) (hR : 0 ≤ R) (ht : R < |t|) : gprof R ξ₁ ξ₂ t = 0 := by
  unfold gprof
  have : R ^ 2 - t ^ 2 ≤ 0 := by
    have : R ^ 2 < t ^ 2 := by rw [← sq_abs t]; nlinarith
    linarith
  rw [Real.sqrt_eq_zero'.mpr this, ICdisk_nonpos_radius]

lemma Ghat_gprof {R : ℝ} (hR : 0 ≤ R) (P ξ₁ ξ₂ : ℝ) (n1 : ℤ) :
    Ghat P R (gprof R ξ₁ ξ₂) n1 = ball3F R (n1 / P) ξ₁ ξ₂ := by
  rw [ball3F_slice R _ ξ₁ ξ₂ hR]; rfl

/-- Decay of the profile transform. -/
lemma Ghat_sq_le {R : ℝ} (hR : 0 ≤ R) (P ξ₁ ξ₂ : ℝ) (n1 : ℤ) {m : ℝ} (hm : 0 < m)
    (hms : m ≤ Real.sqrt ((n1 / P) ^ 2 + ξ₁ ^ 2 + ξ₂ ^ 2)) :
    Ghat P R (gprof R ξ₁ ξ₂) n1 ^ 2 ≤ (R / (π * m ^ 2) + 1 / (2 * π ^ 2 * m ^ 3)) ^ 2 := by
  have hpi := Real.pi_pos
  set S2 := (n1 / P : ℝ) ^ 2 + ξ₁ ^ 2 + ξ₂ ^ 2
  have hS : 0 < Real.sqrt S2 := lt_of_lt_of_le hm hms
  have hS2 : 0 < S2 := Real.sqrt_pos.mp hS
  have hb := ball3_ft_bound R (n1 / P) ξ₁ ξ₂ hR hS2
  rw [Ghat_gprof hR]
  have hsq : Real.sqrt S2 ^ 2 = S2 := Real.sq_sqrt hS2.le
  have h1 : R / (π * S2) ≤ R / (π * m ^ 2) := by
    apply div_le_div_of_nonneg_left hR (by positivity)
    rw [← hsq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hms 2) hpi.le
  have h2 : 1 / (2 * π ^ 2 * Real.sqrt S2 ^ 3) ≤ 1 / (2 * π ^ 2 * m ^ 3) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hms 3) (by positivity)
  have hb' : |ball3F R (n1 / P) ξ₁ ξ₂| ≤ R / (π * m ^ 2) + 1 / (2 * π ^ 2 * m ^ 3) :=
    hb.trans (by linarith)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb' 2

/-! ### Lattice weights in `ℤ³` -/

lemma summable_Z3 : Summable (fun v : Fin 3 → ℤ => ‖v‖ ^ (-4 : ℝ)) := by
  set b := Pi.basisFun ℝ (Fin 3)
  set L := Submodule.span ℤ (Set.range b)
  have hL : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ L]; simp
  have hs := ZLattice.summable_norm_rpow (L := L) (-4) (by rw [hL]; norm_num)
  set φ : (Fin 3 → ℤ) → L := fun v => ⟨fun i => (v i : ℝ), by
    rw [show (fun i => (v i : ℝ)) = ∑ i, (v i) • b i by
      ext j; simp [b, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))⟩
  have hφ : Function.Injective φ := by
    intro v w h
    funext i
    have := congrFun (congrArg Subtype.val h) i
    simp only [φ] at this; exact_mod_cast this
  refine (hs.comp_injective hφ).congr (fun v => ?_)
  simp only [Function.comp, φ]
  congr 1

/-- The block weight `m = max(|k₀|/T₁, |k₁|/T₂, |j| - 1)`. -/
def mk3 (T₁ T₂ : ℝ) (k : Fin 2 → ℤ) (j : ℤ) : ℝ :=
  max (max (|(k 0 : ℝ)| / T₁) (|(k 1 : ℝ)| / T₂)) (|(j : ℝ)| - 1)

/-- The constant in `m ≥ c ‖(k, j)‖`. -/
def c3 (T₁ T₂ : ℝ) : ℝ := min (min (1 / T₁) (1 / T₂)) (1 / 2)

lemma c3_pos (h1 : 0 < T₁) (h2 : 0 < T₂) : 0 < c3 T₁ T₂ :=
  lt_min (lt_min (by positivity) (by positivity)) (by norm_num)

lemma mk3_ge (h1 : 0 < T₁) (h2 : 0 < T₂) (k : Fin 2 → ℤ) (hk : k ≠ 0) (j : ℤ) :
    c3 T₁ T₂ * ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ≤ mk3 T₁ T₂ k j := by
  set c := c3 T₁ T₂
  have hc := c3_pos h1 h2
  have hc1 : c ≤ 1 / T₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2 : c ≤ 1 / T₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc3 : c ≤ 1 / 2 := min_le_right _ _
  have hA0 : c * |(k 0 : ℝ)| ≤ mk3 T₁ T₂ k j := by
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
  have hA1 : c * |(k 1 : ℝ)| ≤ mk3 T₁ T₂ k j := by
    refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)
  have hkn : (1 : ℝ) ≤ max |(k 0 : ℝ)| |(k 1 : ℝ)| := by
    by_contra hlt; push Not at hlt
    have a0 : |k 0| < 1 := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hlt)
    have a1 : |k 1| < 1 := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hlt)
    apply hk; funext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.zero_apply]; exact abs_lt.mp a0 |>.elim (fun h1 h2 => by omega)
    · simp only [Fin.mk_one, Pi.zero_apply]; exact abs_lt.mp a1 |>.elim (fun h1 h2 => by omega)
  have hAk : c * max |(k 0 : ℝ)| |(k 1 : ℝ)| ≤ mk3 T₁ T₂ k j := by
    rcases le_total |(k 0 : ℝ)| |(k 1 : ℝ)| with h | h
    · rw [max_eq_right h]; exact hA1
    · rw [max_eq_left h]; exact hA0
  have hB : c * |(j : ℝ)| ≤ mk3 T₁ T₂ k j := by
    rcases le_or_gt 2 |(j : ℝ)| with hj | hj
    · refine le_trans ?_ (le_max_right _ _)
      have := mul_le_mul_of_nonneg_right hc3 (abs_nonneg (j : ℝ)); linarith
    · have hj1 : |(j : ℝ)| ≤ 1 := by
        have : |j| < 2 := by exact_mod_cast hj
        have : |j| ≤ 1 := by omega
        exact_mod_cast this
      exact le_trans (mul_le_mul_of_nonneg_left (hj1.trans hkn) hc.le) hAk
  rw [← le_div_iff₀' hc]
  refine (pi_norm_le_iff_of_nonneg (by have := le_trans (by positivity) hA0; positivity)).mpr (fun i => ?_)
  rw [le_div_iff₀' hc]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Int.norm_eq_abs]; push_cast; exact hA0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Int.norm_eq_abs]; push_cast; exact hA1
  · simp only [Int.norm_eq_abs]
    show c * |(((![k 0, k 1, j] : Fin 3 → ℤ) 2 : ℤ) : ℝ)| ≤ _
    simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons]; exact hB

/-! ### The 3D horizontal bound in torus coordinates -/

section Main3

variable {N : ℕ} {Y : ℕ → ℝ} {P R δ : ℝ} {Kc : ℕ}

variable (Y P R) in
/-- Radii of the periodised planes at normalised height `y'`. -/
def rho3 (y' : ℝ) (q : ℕ × ℤ) : ℝ := Real.sqrt (R ^ 2 - (P * y' - Y q.1 - q.2 * P) ^ 2)

variable (N Kc) in
def I3 : Finset (ℕ × ℤ) := range N ×ˢ Finset.Icc (-(Kc : ℤ)) Kc

lemma rho3_bounds (hR : 0 ≤ R) (y' : ℝ) (q : ℕ × ℤ) :
    0 ≤ rho3 Y P R y' q ∧ rho3 Y P R y' q ≤ R := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold rho3
  calc Real.sqrt (R ^ 2 - (P * y' - Y q.1 - q.2 * P) ^ 2) ≤ Real.sqrt (R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (P * y' - Y q.1 - q.2 * P)])
    _ = R := Real.sqrt_sq hR

lemma rho3_meas (q : ℕ × ℤ) : Measurable (fun p : ℝ × ℝ × ℝ => rho3 Y P R p.1 q) := by
  unfold rho3; fun_prop

lemma psiD_meas3 {α : Type*} [MeasurableSpace α] {r f g : α → ℝ} (hr : Measurable r) (hf : Measurable f)
    (hg : Measurable g) : Measurable (fun p => psiD (r p) (f p) (g p)) := by
  unfold psiD
  exact Measurable.ite (measurableSet_le ((hf.pow_const 2).add (hg.pow_const 2)) (hr.pow_const 2))
    measurable_const measurable_const

lemma FH3_meas :
    Measurable (fun p : ℝ × ℝ × ℝ => Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R p.1) p.2.1 p.2.2) := by
  have hc : ∀ q, Measurable (fun p : ℝ × ℝ × ℝ => cKc bs T₁ T₂ (rho3 Y P R p.1 q) K p.2.1 p.2.2) := by
    intro q; unfold cKc
    exact Finset.measurable_sum _ (fun b _ => Finset.measurable_sum _ (fun m₁ _ =>
      Finset.measurable_sum _ (fun m₂ _ => psiD_meas3 (rho3_meas q) (by fun_prop) (by fun_prop))))
  have hm : ∀ q, Measurable (fun p : ℝ × ℝ × ℝ =>
      (bs.card : ℝ) * (π * rho3 Y P R p.1 q ^ 2) / (T₁ * T₂)) := by
    intro q
    exact ((((rho3_meas (Y := Y) (P := P) (R := R) q).pow_const 2).const_mul π).const_mul _).div_const _
  unfold Fsum
  exact Finset.measurable_sum _ (fun q _ => (hc q).sub (hm q))

lemma coefG_FH3_meas (τ : Trig) (k : Fin 2 → ℤ) :
    Measurable (fun y' => coefG τ (Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R y')) k) := by
  unfold coefG
  have hj : Measurable (fun p : ℝ × ℝ × ℝ => τ.θ (2 * π * (k 0 * p.2.1 + k 1 * p.2.2)) *
      Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R p.1) p.2.1 p.2.2) :=
    (τ.cont.measurable.comp (by fun_prop)).mul FH3_meas
  have hin : Measurable (fun p : ℝ × ℝ => ∫ x₂ in (0 : ℝ)..1, τ.θ (2 * π * (k 0 * p.2 + k 1 * x₂)) *
      Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R p.1) p.2 x₂) := by
    refine meas_param_gen (fun (p : ℝ × ℝ) x₂ => τ.θ (2 * π * (k 0 * p.2 + k 1 * x₂)) *
      Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R p.1) p.2 x₂) ?_ zero_le_one
    have e : (uncurry fun (p : ℝ × ℝ) x₂ => τ.θ (2 * π * (k 0 * p.2 + k 1 * x₂)) *
        Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R p.1) p.2 x₂) =
        (fun p : ℝ × ℝ × ℝ => τ.θ (2 * π * (k 0 * p.2.1 + k 1 * p.2.2)) *
          Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R p.1) p.2.1 p.2.2) ∘
          (fun q : (ℝ × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) := by funext q; rfl
    rw [e]; exact hj.comp (by fun_prop)
  exact meas_param (fun y' x₁ => ∫ x₂ in (0 : ℝ)..1, τ.θ (2 * π * (k 0 * x₁ + k 1 * x₂)) *
      Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R y') x₁ x₂) hin zero_le_one

end Main3

lemma coefG_abs_le {f : ℝ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ} (hC : ∀ x y, |f x y| ≤ C)
    (τ : Trig) (n : Fin 2 → ℤ) : |coefG τ f n| ≤ C := by
  unfold coefG
  have hb := tau_f_bound hf hC τ n
  have hin : ∀ x, |∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * f x y| ≤ C := by
    intro x
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
      (f := fun y => τ.θ (2 * π * (n 0 * x + n 1 * y)) * f x y)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hb x y)
    simpa using this
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
    (f := fun x => ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * f x y)
    (fun x _ => by rw [Real.norm_eq_abs]; exact hin x)
  simpa using this

/-- Weight constant for the lattice sum. -/
def Cw3 (R T₁ T₂ : ℝ) : ℝ := ((R / π + 1 / (2 * π ^ 2 * c3 T₁ T₂)) / c3 T₁ T₂ ^ 2) ^ 2

lemma Wb_le (h1 : 0 < T₁) (h2 : 0 < T₂) (hR : 0 ≤ R) (k : Fin 2 → ℤ) (hk : k ≠ 0) (j : ℤ) :
    (R / (π * mk3 T₁ T₂ k j ^ 2) + 1 / (2 * π ^ 2 * mk3 T₁ T₂ k j ^ 3)) ^ 2 ≤
      Cw3 R T₁ T₂ * ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ) := by
  set c := c3 T₁ T₂
  have hc := c3_pos h1 h2
  set v : Fin 3 → ℤ := ![k 0, k 1, j]
  have hv1 : (1 : ℝ) ≤ ‖v‖ := by
    have hv0 : v ≠ 0 := by
      intro h; apply hk; funext i
      have e0 := congrFun h 0; have e1 := congrFun h 1
      fin_cases i
      · simpa [v] using e0
      · simpa [v] using e1
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc'; push Not at hc'; exact hv0 (funext hc')
    have : (1 : ℝ) ≤ ‖v i‖ := by
      rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi
    exact this.trans (norm_le_pi_norm v i)
  set m := mk3 T₁ T₂ k j
  have hm := mk3_ge h1 h2 k hk j
  have hmc : c ≤ m := le_trans (by nlinarith) hm
  have hm0 : 0 < m := lt_of_lt_of_le hc hmc
  have hpi := Real.pi_pos
  have hstep : R / (π * m ^ 2) + 1 / (2 * π ^ 2 * m ^ 3) ≤ (R / π + 1 / (2 * π ^ 2 * c)) / m ^ 2 := by
    have : 1 / (2 * π ^ 2 * m ^ 3) ≤ 1 / (2 * π ^ 2 * c) / m ^ 2 := by
      rw [div_div, show 2 * π ^ 2 * c * m ^ 2 = 2 * π ^ 2 * (c * m ^ 2) by ring,
        show 2 * π ^ 2 * m ^ 3 = 2 * π ^ 2 * (m * m ^ 2) by ring]
      apply one_div_le_one_div_of_le (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hmc (by positivity)
    have e : R / (π * m ^ 2) = R / π / m ^ 2 := by rw [div_div]
    rw [e, add_div]; linarith
  have hstep2 : (R / π + 1 / (2 * π ^ 2 * c)) / m ^ 2 ≤ (R / π + 1 / (2 * π ^ 2 * c)) / (c ^ 2 * ‖v‖ ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm 2
  have h0 : 0 ≤ R / (π * m ^ 2) + 1 / (2 * π ^ 2 * m ^ 3) := by positivity
  calc (R / (π * m ^ 2) + 1 / (2 * π ^ 2 * m ^ 3)) ^ 2
      ≤ ((R / π + 1 / (2 * π ^ 2 * c)) / (c ^ 2 * ‖v‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ h0 (hstep.trans hstep2) 2
    _ = Cw3 R T₁ T₂ * ‖v‖ ^ (-4 : ℝ) := by
        unfold Cw3
        rw [show c3 T₁ T₂ = c from rfl]
        rw [Real.rpow_neg (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : 0 < ‖v‖ := by linarith
        field_simp

lemma summable_slice (k : Fin 2 → ℤ) :
    Summable (fun j : ℤ => ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ)) := by
  refine summable_Z3.comp_injective (fun j j' h => ?_)
  have := congrFun h 2
  simpa using this

lemma abs_le_sqrt3 (a b c : ℝ) :
    |a| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∧ |b| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ∧
      |c| ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Real.sqrt_sq_eq_abs] <;> apply Real.sqrt_le_sqrt <;>
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

lemma finset_sum_tsum {ι κ : Type*} (s : Finset ι) (f : ι → κ → ℝ) (hf : ∀ i, Summable (f i)) :
    (∑ i ∈ s, ∑' j, f i j = ∑' j, ∑ i ∈ s, f i j) ∧ Summable (fun j => ∑ i ∈ s, f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Finset.sum_insert ha]
    exact ⟨by rw [h1, Summable.tsum_add (hf a) h2], (hf a).add h2⟩

lemma lattice_partial (s : Finset (Fin 2 → ℤ)) :
    ∑ k ∈ s, ∑' j : ℤ, ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ) ≤
      ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ) := by
  obtain ⟨h1, _⟩ := finset_sum_tsum s (fun k j => ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ))
    (fun k => summable_slice k)
  rw [h1]
  refine Real.tsum_le_of_sum_le (fun j => Finset.sum_nonneg (fun _ _ => by positivity)) (fun t => ?_)
  rw [Finset.sum_comm, ← Finset.sum_product']
  have hψ : Set.InjOn (fun q : (Fin 2 → ℤ) × ℤ => (![q.1 0, q.1 1, q.2] : Fin 3 → ℤ)) ↑(s ×ˢ t) := by
    intro q _ q' _ h
    have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2
    simp at e0 e1 e2
    refine Prod.ext (funext fun i => ?_) e2
    fin_cases i
    · exact e0
    · exact e1
  rw [← Finset.sum_image (f := fun v : Fin 3 → ℤ => ‖v‖ ^ (-4 : ℝ)) hψ]
  exact summable_Z3.sum_le_tsum _ (fun v _ => by positivity)

section MainThm

variable {N : ℕ} {Y : ℕ → ℝ} {P R δ : ℝ} {Kc : ℕ}

/-- **Horizontal part in 3D (torus form).** Planes = one planar crystal, stacked at separated
heights `Yᵢ` (periodised with period `P`). The in-plane error, integrated over the torus, is
`O(R²)` uniformly in the stacking. -/
theorem horiz3_torus (hδ : 0 < δ) (hgap : ∀ i, Y i + δ ≤ Y (i + 1))
    (hspan : ∀ i < N, ∀ i' < N, |Y i - Y i'| ≤ P / 2)
    (h1 : 0 < T₁) (h2 : 0 < T₂) (hP : 0 < P) (hR : 0 < R)
    (hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -R ∧ R ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -R ∧ R ≤ -b.2 + (K + 1) * T₂))
    (hcov : ∀ i < N, -Y i - Kc * P ≤ -R ∧ R ≤ -Y i + (Kc + 1) * P) :
    ∫ y' in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
        Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R y') x₁ x₂ ^ 2 ≤
      2 * (bs.card * (T₁ * T₂)⁻¹) ^ 2 * (P⁻¹ ^ 2 * (8 * N * (⌈P⌉₊ + 1 + P / δ))) *
        Cw3 R T₁ T₂ * ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ) := by
  set LS := 8 * (N : ℝ) * (⌈P⌉₊ + 1 + P / δ)
  set W0 := 2 * (bs.card * (T₁ * T₂)⁻¹) ^ 2
  set S3 := ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ)
  set FY : ℝ → ℝ → ℝ → ℝ := fun y' => Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R y') with hFY
  set A : (Fin 2 → ℤ) → ℝ → ℝ := fun k y' => ‖mFourierCoeff (Ftor (FY y')) k‖ ^ 2 with hA
  set φ : (Fin 2 → ℤ) → ℝ → ℝ := fun k => Phi N Y P (gprof R (k 0 / T₁) (k 1 / T₂)) Kc with hφ
  set Wb : (Fin 2 → ℤ) → ℤ → ℝ := fun k j =>
    (R / (π * mk3 T₁ T₂ k j ^ 2) + 1 / (2 * π ^ 2 * mk3 T₁ T₂ k j ^ 3)) ^ 2 with hWb
  have hρs : ∀ y', ∀ q, 0 ≤ rho3 Y P R y' q ∧ rho3 Y P R y' q ≤ R := fun y' q => rho3_bounds hR.le y' q
  -- uniform bound on `FY`
  set CFu := ∑ q ∈ I3 N Kc, (Cb bs K + bs.card * (π * R ^ 2) / (T₁ * T₂))
  have hFYb : ∀ y' x₁ x₂, |FY y' x₁ x₂| ≤ CFu := by
    intro y' x₁ x₂
    refine (Fsum_abs x₁ x₂).trans (Finset.sum_le_sum (fun q _ => ?_))
    have hq := hρs y' q
    rw [abs_of_nonneg (by have := Real.pi_pos; positivity)]
    have : bs.card * (π * rho3 Y P R y' q ^ 2) / (T₁ * T₂) ≤ bs.card * (π * R ^ 2) / (T₁ * T₂) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1 hq.2 2) Real.pi_pos.le
    linarith
  have hFYm : ∀ y', Measurable (uncurry (FY y')) := fun y' => Fsum_meas
  -- (1) Parseval for each height
  have hPar : ∀ y', HasSum (fun k => A k y') (∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, FY y' x₁ x₂ ^ 2) :=
    fun y' => parseval_gen (hFYm y') (hFYb y')
  -- (2) comparison of the coefficients
  have hAle : ∀ k y', A k y' ≤ (if k = 0 then 0 else W0) * φ k y' ^ 2 := by
    intro k y'
    have h := coef_Fsum_le (I := I3 N Kc) (ρs := rho3 Y P R y') (R := R) h1 h2 (hρs y') hK k
    have hsum : ∑ i ∈ I3 N Kc, ICdisk (rho3 Y P R y' i) (k 0 / T₁) (k 1 / T₂) = φ k y' := by
      simp only [hφ, Phi, I3]
      rw [Finset.sum_product]; rfl
    rw [hsum] at h
    by_cases hk : k = 0
    · rw [if_pos hk] at h; rw [if_pos hk, zero_mul]; exact h
    · rw [if_neg hk] at h; rw [if_neg hk]; exact h
  -- (3) measurability, (4) boundedness
  have hAm : ∀ k, Measurable (A k) := by
    intro k
    have e : A k = fun y' => coefG trigCos (FY y') k ^ 2 + coefG trigSin (FY y') k ^ 2 := by
      funext y'; simp only [hA]; rw [Ftor_coeff (hFYm y') (hFYb y'), norm_sq_coeff]
    rw [e]
    exact ((coefG_FH3_meas trigCos k).pow_const 2).add ((coefG_FH3_meas trigSin k).pow_const 2)
  have hAb : ∀ k y', A k y' ≤ 2 * CFu ^ 2 := by
    intro k y'
    simp only [hA]
    rw [Ftor_coeff (hFYm y') (hFYb y'), norm_sq_coeff]
    have a1 := coefG_abs_le (hFYm y') (hFYb y') trigCos k
    have a2 := coefG_abs_le (hFYm y') (hFYb y') trigSin k
    have b1 : coefG trigCos (FY y') k ^ 2 ≤ CFu ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have b2 : coefG trigSin (FY y') k ^ 2 ≤ CFu ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
    linarith
  have hA0 : ∀ k y', 0 ≤ A k y' := fun k y' => by positivity
  have hAint : ∀ k, IntervalIntegrable (A k) volume 0 1 := fun k =>
    bounded_interval_integrable (hAm k) (2 * CFu ^ 2) (fun y' => by rw [abs_of_nonneg (hA0 k y')]; exact hAb k y') 0 1
  -- (5) per-frequency bound
  set β : (Fin 2 → ℤ) → ℝ := fun k => (if k = 0 then 0 else W0) * (P⁻¹ ^ 2 * LS * ∑' j, Wb k j) with hβ
  have hint_le : ∀ k, ∫ y' in (0 : ℝ)..1, A k y' ≤ β k := by
    intro k
    by_cases hk : k = 0
    · have hz : ∀ y', A k y' = 0 := by
        intro y'
        have := hAle k y'
        rw [if_pos hk, zero_mul] at this
        exact le_antisymm this (hA0 k y')
      have : ∫ y' in (0 : ℝ)..1, A k y' = 0 := by simp only [hz, intervalIntegral.integral_zero]
      rw [this]; simp only [hβ, if_pos hk, zero_mul, le_refl]
    · set g := gprof R (k 0 / T₁) (k 1 / T₂)
      have hgm := gprof_meas hR.le (k 0 / T₁) (k 1 / T₂)
      have hgb := gprof_abs hR.le (k 0 / T₁) (k 1 / T₂)
      have hW0 : ∀ j, 0 ≤ Wb k j := fun j => by positivity
      have hWs : Summable (Wb k) := by
        refine Summable.of_nonneg_of_le hW0 (fun j => Wb_le h1 h2 hR.le k hk j)
          ((summable_slice k).mul_left (Cw3 R T₁ T₂))
      have hW : ∀ (j : ℤ) (t : ℕ), t < ⌈P⌉₊ + 1 →
          Ghat P R g (j * (⌈P⌉₊ + 1 : ℕ) + t) ^ 2 ≤ Wb k j := by
        intro j t ht
        have hm0 : 0 < mk3 T₁ T₂ k j := by
          obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
            by_contra hc'; push Not at hc'; exact hk (funext hc')
          unfold mk3
          fin_cases i
          · exact lt_of_lt_of_le (div_pos (abs_pos.mpr (by exact_mod_cast hi)) h1)
              (le_trans (le_max_left _ _) (le_max_left _ _))
          · exact lt_of_lt_of_le (div_pos (abs_pos.mpr (by exact_mod_cast hi)) h2)
              (le_trans (le_max_right _ _) (le_max_left _ _))
        apply Ghat_sq_le hR.le P _ _ _ hm0
        have hb := block_freq_bound hP j t ht
        obtain ⟨s1, s2, s3⟩ := abs_le_sqrt3 (((j * (⌈P⌉₊ + 1 : ℕ) + t : ℤ) : ℝ) / P)
          ((k 0 : ℝ) / T₁) ((k 1 : ℝ) / T₂)
        rw [abs_div, abs_of_pos h1] at s2
        rw [abs_div, abs_of_pos h2] at s3
        rw [abs_div, abs_of_pos hP] at s1
        unfold mk3
        exact max_le (max_le s2 s3) (hb.trans s1)
      have hPhi := Phi_sq_bound (N := N) (Y := Y) (Kc := Kc) hP hR.le hδ hgm hgb
        (gprof_even R _ _) (fun t ht => gprof_supp R _ _ t hR.le ht) hcov hgap hspan (Wb k) hW0 hWs hW
      have e2 : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Phi N Y P g Kc y ^ 2 =
          ∫ y in (0 : ℝ)..1, φ k y ^ 2 := by
        rw [intervalIntegral.integral_const]; simp [hφ]; rfl
      rw [e2] at hPhi
      have hφint : IntervalIntegrable (fun y => φ k y ^ 2) volume 0 1 :=
        bounded_interval_integrable ((Phi_meas hgm).pow_const 2) ((N * ((2 * Kc + 1) * (4 * R ^ 2))) ^ 2)
          (fun y => by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (Phi_abs hgb y) 2) 0 1
      calc ∫ y' in (0 : ℝ)..1, A k y' ≤ ∫ y' in (0 : ℝ)..1, W0 * φ k y' ^ 2 := by
            apply intervalIntegral.integral_mono_on zero_le_one (hAint k) (hφint.const_mul W0)
            intro y' _; have := hAle k y'; simp only [if_neg hk] at this; exact this
        _ = W0 * ∫ y' in (0 : ℝ)..1, φ k y' ^ 2 := intervalIntegral.integral_const_mul _ _
        _ ≤ W0 * (P⁻¹ ^ 2 * LS * ∑' j, Wb k j) :=
            mul_le_mul_of_nonneg_left hPhi (by positivity)
        _ = β k := by simp [hβ, hk]
  -- (6) finite sums of `β`
  set B := W0 * (P⁻¹ ^ 2 * LS) * Cw3 R T₁ T₂ * S3
  have hC : 0 ≤ W0 * (P⁻¹ ^ 2 * LS) * Cw3 R T₁ T₂ := by unfold Cw3; positivity
  have hβs : ∀ s : Finset (Fin 2 → ℤ), ∑ k ∈ s, β k ≤ B := by
    intro s
    have hterm : ∀ k ∈ s, β k ≤ W0 * (P⁻¹ ^ 2 * LS) * Cw3 R T₁ T₂ *
        ∑' j : ℤ, ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ) := by
      intro k _
      by_cases hk : k = 0
      · simp only [hβ, if_pos hk, zero_mul]
        have : 0 ≤ ∑' j : ℤ, ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ) := tsum_nonneg (fun _ => by positivity)
        exact mul_nonneg hC this
      · simp only [hβ, if_neg hk]
        have hW0 : ∀ j, 0 ≤ Wb k j := fun j => by positivity
        have hle : ∑' j, Wb k j ≤ Cw3 R T₁ T₂ * ∑' j : ℤ, ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ) := by
          rw [← (summable_slice k).tsum_mul_left]
          exact Summable.tsum_le_tsum (fun j => Wb_le h1 h2 hR.le k hk j)
            (Summable.of_nonneg_of_le hW0 (fun j => Wb_le h1 h2 hR.le k hk j)
              ((summable_slice k).mul_left _)) ((summable_slice k).mul_left _)
        have : 0 ≤ W0 * (P⁻¹ ^ 2 * LS) := by positivity
        calc W0 * (P⁻¹ ^ 2 * LS * ∑' j, Wb k j) = W0 * (P⁻¹ ^ 2 * LS) * ∑' j, Wb k j := by ring
          _ ≤ W0 * (P⁻¹ ^ 2 * LS) * (Cw3 R T₁ T₂ * ∑' j : ℤ, ‖(![k 0, k 1, j] : Fin 3 → ℤ)‖ ^ (-4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle this
          _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (lattice_partial s) hC
  -- (7) summability of the integrals and exchange
  have hIs : ∀ s : Finset (Fin 2 → ℤ), ∑ k ∈ s, ∫ y' in (0 : ℝ)..1, A k y' ≤ B := fun s =>
    (Finset.sum_le_sum (fun k _ => hint_le k)).trans (hβs s)
  have hI0 : ∀ k, 0 ≤ ∫ y' in (0 : ℝ)..1, A k y' := fun k =>
    intervalIntegral.integral_nonneg zero_le_one (fun y' _ => hA0 k y')
  have hsumI : Summable (fun k => ∫ y' in (0 : ℝ)..1, A k y') := summable_of_sum_le hI0 hIs
  have hpt : ∀ y', ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, FY y' x₁ x₂ ^ 2 = ∑' k, A k y' :=
    fun y' => (hPar y').tsum_eq.symm
  simp_rw [show (fun y' => ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
      Fsum bs T₁ T₂ K (I3 N Kc) (rho3 Y P R y') x₁ x₂ ^ 2) = fun y' => ∑' k, A k y' from funext hpt]
  rw [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_tsum_of_summable_integral_norm (fun k => (hAint k).1) (by
    refine hsumI.congr (fun k => ?_)
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y' => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hA0 k y')])))]
  refine Real.tsum_le_of_sum_le (fun k => setIntegral_nonneg measurableSet_Ioc (fun y' _ => hA0 k y'))
    (fun s => ?_)
  have := hIs s
  simp only [intervalIntegral.integral_of_le zero_le_one] at this
  calc ∑ k ∈ s, ∫ y' in Ioc (0 : ℝ) 1, A k y' ≤ B := this
    _ = _ := by simp only [B, W0]

end MainThm

end

end TorquatoStillinger
