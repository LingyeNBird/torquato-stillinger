module

public import TorquatoStillinger.Kendall.Coeff
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

@[expose] public section


/-!
# Kendall's mean-square bound for a rectangular crystal

Parseval on `UnitAddTorus (Fin 2)` combined with the coefficient formula and the decay of the
disk transform gives `∫₀¹∫₀¹ fK² ≤ C ρ`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Real Finset Function UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Representative of a point of `ℝ/ℤ` in `(0, 1]`. -/
def rep (z : UnitAddCircle) : ℝ := ((AddCircle.measurableEquivIoc 1 0) z : ℝ)

lemma rep_meas : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

lemma rep_of_mem {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : rep (x : UnitAddCircle) = x := by
  unfold rep
  have := AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hx)
  exact this

lemma rep_coe (z : UnitAddCircle) : ((rep z : ℝ) : UnitAddCircle) = z := by
  unfold rep
  exact (AddCircle.equivIoc 1 0).symm_apply_apply z

lemma torus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : ℝ → ℝ → E)
    (hΦ : IntegrableOn (uncurry Φ) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :
    ∫ t : UnitAddTorus (Fin 2), Φ (rep (t 0)) (rep (t 1)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Φ x y := by
  rw [UnitAddTorus.integral_preimage _ 0]
  simp only [Pi.zero_apply, zero_add]
  have hS : {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =
      MeasurableEquiv.finTwoArrow ⁻¹' (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    ext x; simp [MeasurableEquiv.finTwoArrow, Fin.forall_fin_two]
  have hSm : MeasurableSet {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    rw [hS]
    exact (measurableSet_Ioc.prod measurableSet_Ioc).preimage MeasurableEquiv.finTwoArrow.measurable
  have hEq : EqOn (fun x : Fin 2 → ℝ => Φ (rep ((x 0 : ℝ) : UnitAddCircle)) (rep ((x 1 : ℝ) : UnitAddCircle)))
      (fun x => uncurry Φ (MeasurableEquiv.finTwoArrow x)) {x | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    simp [MeasurableEquiv.finTwoArrow, rep_of_mem (hx 0), rep_of_mem (hx 1)]
  rw [setIntegral_congr_fun hSm hEq]
  rw [hS, (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding, Measure.volume_eq_prod,
    setIntegral_prod _ hΦ]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x _ => ?_)
  rw [intervalIntegral.integral_of_le zero_le_one]; rfl

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma square_integrableOn {E : Type*} [NormedAddCommGroup E] (Φ : ℝ × ℝ → E)
    (hΦ : AEStronglyMeasurable Φ (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1))) (C : ℝ)
    (hC : ∀ p, ‖Φ p‖ ≤ C) : IntegrableOn Φ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]; simp)
  exact Integrable.of_bound hΦ C (ae_of_all _ hC)

lemma torus_meas {f : ℝ → ℝ → ℝ} (hf : Measurable (uncurry f)) :
    Measurable (fun t : UnitAddTorus (Fin 2) => f (rep (t 0)) (rep (t 1))) := by
  have h0 : Measurable (fun t : UnitAddTorus (Fin 2) => rep (t 0)) := rep_meas.comp (measurable_pi_apply 0)
  have h1 : Measurable (fun t : UnitAddTorus (Fin 2) => rep (t 1)) := rep_meas.comp (measurable_pi_apply 1)
  show Measurable (uncurry f ∘ fun t : UnitAddTorus (Fin 2) => (rep (t 0), rep (t 1)))
  exact hf.comp (h0.prodMk h1)

variable {bs : Finset (ℝ × ℝ)} {T₁ T₂ ρ : ℝ} {K : ℕ}

variable (bs T₁ T₂ ρ K) in
/-- The crystal count as a function on the torus. -/
def FK (t : UnitAddTorus (Fin 2)) : ℂ := (cKc bs T₁ T₂ ρ K (rep (t 0)) (rep (t 1)) : ℂ)

lemma FK_memLp : MemLp (FK bs T₁ T₂ ρ K) 2 := by
  refine MemLp.of_bound (Complex.measurable_ofReal.comp (torus_meas cK_meas)).aestronglyMeasurable
    (bs.card * ((2 * K + 1) * (2 * K + 1))) (ae_of_all _ (fun t => ?_))
  simp only [FK, Complex.norm_real, Real.norm_eq_abs]
  have := cK_bounds (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) (rep (t 0)) (rep (t 1))
  rw [abs_of_nonneg this.1]; exact this.2

lemma cK_sq_integrableOn : IntegrableOn (uncurry (fun x y => cKc bs T₁ T₂ ρ K x y ^ 2))
    (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  refine square_integrableOn _ ((cK_meas.pow_const 2).aestronglyMeasurable) ((bs.card * ((2 * K + 1) * (2 * K + 1))) ^ 2)
    (fun p => ?_)
  have := cK_bounds (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) p.1 p.2
  simp only [uncurry, Real.norm_eq_abs, abs_pow, abs_of_nonneg this.1]
  exact pow_le_pow_left₀ this.1 this.2 2

/-- **Parseval** for the crystal count. -/
lemma parseval_cK : HasSum (fun n => ‖mFourierCoeff (FK bs T₁ T₂ ρ K) n‖ ^ 2)
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, cKc bs T₁ T₂ ρ K x y ^ 2) := by
  have hm := FK_memLp (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)
  have h := hasSum_sq_mFourierCoeff (MemLp.toLp _ hm)
  have e1 : ∀ n, mFourierCoeff (MemLp.toLp _ hm) n = mFourierCoeff (FK bs T₁ T₂ ρ K) n := fun n =>
    integral_congr_ae (ae_eq_rfl.smul (MemLp.coeFn_toLp hm))
  have e2 : ∫ t, ‖(MemLp.toLp _ hm) t‖ ^ 2 = ∫ t, ‖FK bs T₁ T₂ ρ K t‖ ^ 2 :=
    integral_congr_ae ((MemLp.coeFn_toLp hm).mono (fun t ht => by simp only [ht]))
  simp only [e1, e2] at h
  convert h using 1
  have e3 : ∀ t, ‖FK bs T₁ T₂ ρ K t‖ ^ 2 = cKc bs T₁ T₂ ρ K (rep (t 0)) (rep (t 1)) ^ 2 := by
    intro t; simp [FK, Complex.norm_real, sq_abs]
  simp_rw [e3]
  exact (torus_integral (fun x y => cKc bs T₁ T₂ ρ K x y ^ 2) cK_sq_integrableOn).symm

/-! ### Iterated integrals over the unit square -/

lemma ii_of (k : ℝ → ℝ → ℝ) (hk : Measurable (uncurry k)) (C : ℝ) (hkb : ∀ x y, |k x y| ≤ C) (x : ℝ) :
    IntervalIntegrable (k x) volume 0 1 :=
  bounded_interval_integrable (hk.comp (measurable_const.prodMk measurable_id)) C (hkb x) 0 1

lemma io_of (k : ℝ → ℝ → ℝ) (hk : Measurable (uncurry k)) (C : ℝ) (hkb : ∀ x y, |k x y| ≤ C) :
    IntervalIntegrable (fun x => ∫ y in (0 : ℝ)..1, k x y) volume 0 1 := by
  apply bounded_interval_integrable (meas_param k hk zero_le_one) C
  intro x
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C) (f := k x)
    (fun y _ => by rw [Real.norm_eq_abs]; exact hkb x y)
  simpa using this

lemma ii_ofReal {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun x => (f x : ℂ)) volume 0 1 := ⟨h.1.ofReal, h.2.ofReal⟩

lemma iter_complex (a b : ℝ → ℝ → ℝ) (ha : Measurable (uncurry a)) (hb : Measurable (uncurry b))
    (C : ℝ) (hab : ∀ x y, |a x y| ≤ C) (hbb : ∀ x y, |b x y| ≤ C) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ((a x y : ℂ) - Complex.I * (b x y : ℂ)) =
      ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, a x y : ℝ) : ℂ) -
        Complex.I * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, b x y : ℝ) : ℂ) := by
  have inner : ∀ x, ∫ y in (0 : ℝ)..1, ((a x y : ℂ) - Complex.I * (b x y : ℂ)) =
      ((∫ y in (0 : ℝ)..1, a x y : ℝ) : ℂ) - Complex.I * ((∫ y in (0 : ℝ)..1, b x y : ℝ) : ℂ) := by
    intro x
    rw [intervalIntegral.integral_sub (ii_ofReal (ii_of a ha C hab x))
      ((ii_ofReal (ii_of b hb C hbb x)).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  simp_rw [inner]
  rw [intervalIntegral.integral_sub (ii_ofReal (io_of a ha C hab))
      ((ii_ofReal (io_of b hb C hbb)).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

/-! ### Fourier coefficients of the count -/

/-- Cosine/sine coefficient `∫∫ τ(2π n·x) cKc`. -/
def coefK (τ : Trig) (bs : Finset (ℝ × ℝ)) (T₁ T₂ ρ : ℝ) (K : ℕ) (n : Fin 2 → ℤ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * cKc bs T₁ T₂ ρ K x y

lemma tau_cK_meas (τ : Trig) (n : Fin 2 → ℤ) :
    Measurable (uncurry fun x y => τ.θ (2 * π * (n 0 * x + n 1 * y)) * cKc bs T₁ T₂ ρ K x y) := by
  have : Measurable (fun p : ℝ × ℝ => τ.θ (2 * π * (n 0 * p.1 + n 1 * p.2))) :=
    τ.cont.measurable.comp (by fun_prop)
  exact this.mul cK_meas

lemma tau_cK_bound (τ : Trig) (n : Fin 2 → ℤ) (x y : ℝ) :
    |τ.θ (2 * π * (n 0 * x + n 1 * y)) * cKc bs T₁ T₂ ρ K x y| ≤ bs.card * ((2 * K + 1) * (2 * K + 1)) := by
  rw [abs_mul]
  have h1 := τ.bnd (2 * π * (n 0 * x + n 1 * y))
  have h2 := cK_bounds (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) x y
  rw [abs_of_nonneg h2.1]
  nlinarith [abs_nonneg (τ.θ (2 * π * (n 0 * x + n 1 * y)))]

lemma FK_coeff (n : Fin 2 → ℤ) :
    mFourierCoeff (FK bs T₁ T₂ ρ K) n =
      (coefK trigCos bs T₁ T₂ ρ K n : ℂ) - Complex.I * (coefK trigSin bs T₁ T₂ ρ K n : ℂ) := by
  set a : ℝ → ℝ → ℝ := fun x y => trigCos.θ (2 * π * (n 0 * x + n 1 * y)) * cKc bs T₁ T₂ ρ K x y
  set b : ℝ → ℝ → ℝ := fun x y => trigSin.θ (2 * π * (n 0 * x + n 1 * y)) * cKc bs T₁ T₂ ρ K x y
  have hpt : ∀ t : UnitAddTorus (Fin 2), mFourier (-n) t • FK bs T₁ T₂ ρ K t =
      (fun x y => ((a x y : ℂ) - Complex.I * (b x y : ℂ))) (rep (t 0)) (rep (t 1)) := by
    intro t
    have h0 := rep_coe (t 0)
    have h1 := rep_coe (t 1)
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply, FK, smul_eq_mul, a, b,
      trigCos, trigSin]
    set u := rep (t 0)
    set v := rep (t 1)
    rw [← h0, ← h1, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
    have e : 2 * ↑π * Complex.I * ((-n 0 : ℤ) : ℂ) * (u : ℂ) / ((1 : ℝ) : ℂ) +
        2 * ↑π * Complex.I * ((-n 1 : ℤ) : ℂ) * (v : ℂ) / ((1 : ℝ) : ℂ) =
        ((-(2 * π * (n 0 * u + n 1 * v)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  unfold mFourierCoeff
  simp_rw [hpt]
  have hma := tau_cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) trigCos n
  have hmb := tau_cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) trigSin n
  have hba := tau_cK_bound (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) trigCos n
  have hbb := tau_cK_bound (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) trigSin n
  refine Eq.trans (torus_integral (fun x y => ((a x y : ℂ) - Complex.I * (b x y : ℂ)))
    (square_integrableOn _ ?_ (2 * (bs.card * ((2 * K + 1) * (2 * K + 1)))) ?_)) ?_
  rotate_left 2
  · exact iter_complex a b hma hmb _ hba hbb
  · exact ((Complex.measurable_ofReal.comp hma).sub
      (measurable_const.mul (Complex.measurable_ofReal.comp hmb))).aestronglyMeasurable
  · intro p
    simp only [uncurry]
    calc ‖(a p.1 p.2 : ℂ) - Complex.I * (b p.1 p.2 : ℂ)‖
        ≤ ‖(a p.1 p.2 : ℂ)‖ + ‖Complex.I * (b p.1 p.2 : ℂ)‖ := norm_sub_le _ _
      _ = |a p.1 p.2| + |b p.1 p.2| := by simp
      _ ≤ _ := by linarith [hba p.1 p.2, hbb p.1 p.2]

lemma norm_sq_coeff (A B : ℝ) : ‖(A : ℂ) - Complex.I * (B : ℂ)‖ ^ 2 = A ^ 2 + B ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-! ### Evaluation of the coefficients -/

lemma coefK_eq (τ : Trig) (hτ : τ = trigCos ∨ τ = trigSin) (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 < ρ)
    (hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) (n : Fin 2 → ℤ) :
    coefK τ bs T₁ T₂ ρ K n = ∑ b ∈ bs, (T₁ * T₂)⁻¹ *
      (τ.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2)) * ICdisk ρ (n 0 / T₁) (n 1 / T₂)) := by
  unfold coefK
  rw [coeff_cK τ h1 h2 hρ.le (n 0) (n 1) hK]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [intervalIntegral.integral_const_mul, expand_basis τ hτ ρ _ _ b.1 b.2 hρ.le, mul_inv]
  ring

lemma ICdisk_zero (hρ : 0 < ρ) : ICdisk ρ 0 0 = π * ρ ^ 2 := by
  unfold ICdisk
  rw [double_C hρ le_rfl, ← integral_two_w hρ]
  unfold chiC
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [mul_zero, zero_mul, add_zero, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one]
  ring

lemma ICdisk_sq_bound (hρ : 0 < ρ) (h1 : 0 < T₁) (h2 : 0 < T₂) (n : Fin 2 → ℤ) (hn : n ≠ 0) :
    ICdisk ρ (n 0 / T₁) (n 1 / T₂) ^ 2 ≤ 16 / π ^ 2 * ρ * max T₁ T₂ ^ 3 * ‖n‖ ^ (-3 : ℝ) := by
  set ξ₁ : ℝ := n 0 / T₁
  set ξ₂ : ℝ := n 1 / T₂
  set m := max |ξ₁| |ξ₂| with hm
  set Tm := max T₁ T₂
  have hnz : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hn (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  have hξ : ξ₁ ≠ 0 ∨ ξ₂ ≠ 0 := by
    rcases hnz with h | h
    · left; exact div_ne_zero (by exact_mod_cast h) h1.ne'
    · right; exact div_ne_zero (by exact_mod_cast h) h2.ne'
  have hmpos : 0 < m := by
    rcases hξ with h | h
    · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h) (le_max_right _ _)
  have hTm : 0 < Tm := lt_of_lt_of_le h1 (le_max_left _ _)
  have hI := double_C_bound hρ le_rfl ξ₁ ξ₂ hξ
  rw [← hm] at hI
  have hI2 : ICdisk ρ ξ₁ ξ₂ ^ 2 ≤ 16 / π ^ 2 * ρ / m ^ 3 := by
    have h0 : 0 ≤ 4 / π * Real.sqrt (ρ / m) / m := by positivity
    calc ICdisk ρ ξ₁ ξ₂ ^ 2 = |ICdisk ρ ξ₁ ξ₂| ^ 2 := (sq_abs _).symm
      _ ≤ (4 / π * Real.sqrt (ρ / m) / m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hI 2
      _ = 16 / π ^ 2 * ρ / m ^ 3 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
          ring
  have hnm : ‖n‖ ≤ Tm * m := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    have key : ∀ (T : ℝ) (k : ℤ), 0 < T → T ≤ Tm → |(k : ℝ) / T| ≤ m → ‖k‖ ≤ Tm * m := by
      intro T k hT hT' hk
      rw [Int.norm_eq_abs, show |(k : ℝ)| = T * |(k : ℝ) / T| by
        rw [abs_div, abs_of_pos hT]; field_simp]
      exact mul_le_mul hT' hk (abs_nonneg _) hTm.le
    fin_cases i
    · exact key T₁ (n 0) h1 (le_max_left _ _) (le_max_left _ _)
    · exact key T₂ (n 1) h2 (le_max_right _ _) (le_max_right _ _)
  have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  rw [Real.rpow_neg (norm_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine hI2.trans ?_
  have hpow : ‖n‖ ^ 3 ≤ Tm ^ 3 * m ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hnpos.le hnm 3
  rw [div_le_iff₀ (by positivity)]
  have : 16 / π ^ 2 * ρ * Tm ^ 3 * (‖n‖ ^ 3)⁻¹ * m ^ 3 =
      16 / π ^ 2 * ρ * ((Tm ^ 3 * m ^ 3) / ‖n‖ ^ 3) := by field_simp
  rw [this]
  have hge : 1 ≤ (Tm ^ 3 * m ^ 3) / ‖n‖ ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have : 0 ≤ 16 / π ^ 2 * ρ := by positivity
  nlinarith

lemma coefK_abs (τ : Trig) (hτ : τ = trigCos ∨ τ = trigSin) (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 < ρ)
    (hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) (n : Fin 2 → ℤ) :
    |coefK τ bs T₁ T₂ ρ K n| ≤ bs.card * (T₁ * T₂)⁻¹ * |ICdisk ρ (n 0 / T₁) (n 1 / T₂)| := by
  rw [coefK_eq τ hτ h1 h2 hρ hK n]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ b ∈ bs, |(T₁ * T₂)⁻¹ * (τ.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2)) *
      ICdisk ρ (n 0 / T₁) (n 1 / T₂))| ≤ (T₁ * T₂)⁻¹ * |ICdisk ρ (n 0 / T₁) (n 1 / T₂)| := by
    intro b _
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (T₁ * T₂)⁻¹)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      (τ.bnd (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2)))) (by positivity)
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl

/-! ### Kendall's bound -/

lemma iter_affine (g h : ℝ → ℝ → ℝ) (hg : Measurable (uncurry g)) (hh : Measurable (uncurry h))
    (Cg Ch : ℝ) (hgb : ∀ x y, |g x y| ≤ Cg) (hhb : ∀ x y, |h x y| ≤ Ch) (c d : ℝ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (g x y + c * h x y + d) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, g x y) + c * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, h x y) + d := by
  have inner : ∀ x, ∫ y in (0 : ℝ)..1, (g x y + c * h x y + d) =
      (∫ y in (0 : ℝ)..1, g x y) + c * (∫ y in (0 : ℝ)..1, h x y) + d := by
    intro x
    rw [intervalIntegral.integral_add ((ii_of g hg Cg hgb x).add ((ii_of h hh Ch hhb x).const_mul c))
      intervalIntegrable_const, intervalIntegral.integral_add (ii_of g hg Cg hgb x)
      ((ii_of h hh Ch hhb x).const_mul c), intervalIntegral.integral_const_mul]
    simp
  simp_rw [inner]
  rw [intervalIntegral.integral_add ((io_of g hg Cg hgb).add ((io_of h hh Ch hhb).const_mul c))
    intervalIntegrable_const, intervalIntegral.integral_add (io_of g hg Cg hgb)
    ((io_of h hh Ch hhb).const_mul c), intervalIntegral.integral_const_mul]
  simp

/-- The constant in Kendall's bound. -/
def kendallC (card : ℕ) (T₁ T₂ : ℝ) : ℝ :=
  2 * card ^ 2 * ((T₁ * T₂)⁻¹) ^ 2 * (16 / π ^ 2) * max T₁ T₂ ^ 3 *
    ∑' n : Fin 2 → ℤ, ‖n‖ ^ (-3 : ℝ)

/-- **Kendall's bound** for a rectangular crystal: the mean square deviation of the disk count
over a period cell is `O(ρ)`. -/
theorem kendall_crystal (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 < ρ)
    (hK : ∀ b ∈ bs, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fK bs T₁ T₂ ρ K x y ^ 2 ≤ kendallC bs.card T₁ T₂ * ρ := by
  set mean := bs.card * (π * ρ ^ 2) / (T₁ * T₂) with hmean
  set S := ∑' n : Fin 2 → ℤ, ‖n‖ ^ (-3 : ℝ)
  set D := 2 * bs.card ^ 2 * ((T₁ * T₂)⁻¹) ^ 2 * (16 / π ^ 2 * ρ * max T₁ T₂ ^ 3) with hD
  have hcos0 : coefK trigCos bs T₁ T₂ ρ K 0 = mean := by
    rw [coefK_eq trigCos (Or.inl rfl) h1 h2 hρ hK 0]
    simp only [Pi.zero_apply, Int.cast_zero, zero_div, zero_mul, add_zero, mul_zero, ICdisk_zero hρ,
      trigCos, Real.cos_zero, one_mul, Finset.sum_const, nsmul_eq_mul, hmean]
    field_simp
  have hsin0 : coefK trigSin bs T₁ T₂ ρ K 0 = 0 := by
    unfold coefK; simp [trigSin]
  have hmeanK : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, cKc bs T₁ T₂ ρ K x y = mean := by
    rw [← hcos0]; unfold coefK; simp [trigCos]
  -- coefficient bound
  have hle : ∀ n : Fin 2 → ℤ, ‖mFourierCoeff (FK bs T₁ T₂ ρ K) n‖ ^ 2 ≤
      (if n = 0 then mean ^ 2 else 0) + D * ‖n‖ ^ (-3 : ℝ) := by
    intro n
    rw [FK_coeff, norm_sq_coeff]
    by_cases hn : n = 0
    · subst hn
      rw [hcos0, hsin0, ite_eq_left rfl, norm_zero, Real.zero_rpow (by norm_num)]; simp
    · rw [ite_eq_right hn, zero_add]
      set I := ICdisk ρ (n 0 / T₁) (n 1 / T₂)
      have hA := coefK_abs trigCos (Or.inl rfl) h1 h2 hρ hK n
      have hB := coefK_abs trigSin (Or.inr rfl) h1 h2 hρ hK n
      have hI := ICdisk_sq_bound hρ h1 h2 n hn
      set c := (bs.card : ℝ) * (T₁ * T₂)⁻¹
      have hc : 0 ≤ c := by positivity
      have hA2 : coefK trigCos bs T₁ T₂ ρ K n ^ 2 ≤ c ^ 2 * I ^ 2 := by
        rw [← sq_abs, ← sq_abs I, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
      have hB2 : coefK trigSin bs T₁ T₂ ρ K n ^ 2 ≤ c ^ 2 * I ^ 2 := by
        rw [← sq_abs, ← sq_abs I, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hB 2
      have : D * ‖n‖ ^ (-3 : ℝ) = 2 * c ^ 2 * (16 / π ^ 2 * ρ * max T₁ T₂ ^ 3 * ‖n‖ ^ (-3 : ℝ)) := by
        rw [hD]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 2 * c ^ 2)
      linarith
  have hS : HasSum (fun n : Fin 2 → ℤ => (if n = 0 then mean ^ 2 else 0) + D * ‖n‖ ^ (-3 : ℝ))
      (mean ^ 2 + D * S) :=
    (hasSum_ite_eq 0 (mean ^ 2)).add
      ((EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)).hasSum.mul_left D)
  have hbd := hasSum_le hle parseval_cK hS
  -- expand the square
  have hsq : ∀ x y, fK bs T₁ T₂ ρ K x y ^ 2 =
      cKc bs T₁ T₂ ρ K x y ^ 2 + (-2 * mean) * cKc bs T₁ T₂ ρ K x y + mean ^ 2 := by
    intro x y; unfold fK; rw [← hmean]; ring
  simp_rw [hsq]
  have hcb : ∀ x y, |cKc bs T₁ T₂ ρ K x y| ≤ bs.card * ((2 * K + 1) * (2 * K + 1)) := by
    intro x y
    have := cK_bounds (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) x y
    rw [abs_of_nonneg this.1]; exact this.2
  rw [iter_affine (fun x y => cKc bs T₁ T₂ ρ K x y ^ 2) (cKc bs T₁ T₂ ρ K) (cK_meas.pow_const 2) cK_meas
    ((bs.card * ((2 * K + 1) * (2 * K + 1))) ^ 2) _ (fun x y => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb x y) 2) hcb, hmeanK]
  have : kendallC bs.card T₁ T₂ * ρ = D * S := by
    unfold kendallC; rw [hD]; ring
  rw [this]
  linarith

end

end TorquatoStillinger
