import TorquatoStillinger.Kendall.Parseval
import TorquatoStillinger.Kendall.LargeSieve

/-!
# Horizontal part of a crystal count via the large sieve

For a crystal `bs + T₁ℤ × T₂ℤ`, subtract from the count its average over `x`:
`fH(x, y) = cKc(x, y) - ∫₀¹ cKc(x', y) dx'`. Its torus Fourier coefficients are those of `cKc`
with `n₀ ≠ 0`, and the zero-`n₀` column vanishes. If the basis heights are separated, the large
sieve in `n₁` together with the disk decay bounds `∫∫ fH²` by `C ρ`, **without** any assumption on
the arrangement of the rows.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Real Finset Function UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Generic torus coefficients and Parseval -/

/-- A function on the unit square seen on the torus. -/
def Ftor (f : ℝ → ℝ → ℝ) (t : UnitAddTorus (Fin 2)) : ℂ := (f (rep (t 0)) (rep (t 1)) : ℂ)

/-- Cosine/sine coefficient of a function on the square. -/
def coefG (τ : Trig) (f : ℝ → ℝ → ℝ) (n : Fin 2 → ℤ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * f x y

section generic

variable {f : ℝ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ} (hC : ∀ x y, |f x y| ≤ C)
include hf hC

lemma tau_f_meas (τ : Trig) (n : Fin 2 → ℤ) :
    Measurable (uncurry fun x y => τ.θ (2 * π * (n 0 * x + n 1 * y)) * f x y) := by
  have : Measurable (fun p : ℝ × ℝ => τ.θ (2 * π * (n 0 * p.1 + n 1 * p.2))) :=
    τ.cont.measurable.comp (by fun_prop)
  exact this.mul hf

lemma tau_f_bound (τ : Trig) (n : Fin 2 → ℤ) (x y : ℝ) :
    |τ.θ (2 * π * (n 0 * x + n 1 * y)) * f x y| ≤ C := by
  rw [abs_mul]
  have h1 := τ.bnd (2 * π * (n 0 * x + n 1 * y))
  have h2 := hC x y
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h2

lemma Ftor_coeff (n : Fin 2 → ℤ) :
    mFourierCoeff (Ftor f) n = (coefG trigCos f n : ℂ) - Complex.I * (coefG trigSin f n : ℂ) := by
  set a : ℝ → ℝ → ℝ := fun x y => trigCos.θ (2 * π * (n 0 * x + n 1 * y)) * f x y
  set b : ℝ → ℝ → ℝ := fun x y => trigSin.θ (2 * π * (n 0 * x + n 1 * y)) * f x y
  have hpt : ∀ t : UnitAddTorus (Fin 2), mFourier (-n) t • Ftor f t =
      (fun x y => ((a x y : ℂ) - Complex.I * (b x y : ℂ))) (rep (t 0)) (rep (t 1)) := by
    intro t
    have h0 := rep_coe (t 0)
    have h1 := rep_coe (t 1)
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, Pi.neg_apply, Ftor, smul_eq_mul, a, b,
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
  have hma := tau_f_meas hf hC trigCos n
  have hmb := tau_f_meas hf hC trigSin n
  have hba := tau_f_bound hf hC trigCos n
  have hbb := tau_f_bound hf hC trigSin n
  refine Eq.trans (torus_integral (fun x y => ((a x y : ℂ) - Complex.I * (b x y : ℂ)))
    (square_integrableOn _ ?_ (2 * C) ?_)) ?_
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

lemma Ftor_memLp : MemLp (Ftor f) 2 := by
  refine MemLp.of_bound (Complex.measurable_ofReal.comp (torus_meas hf)).aestronglyMeasurable
    C (ae_of_all _ (fun t => ?_))
  simp only [Ftor, Complex.norm_real, Real.norm_eq_abs]
  exact hC _ _

lemma parseval_gen : HasSum (fun n => ‖mFourierCoeff (Ftor f) n‖ ^ 2)
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f x y ^ 2) := by
  have hm := Ftor_memLp hf hC
  have h := hasSum_sq_mFourierCoeff (MemLp.toLp _ hm)
  have e1 : ∀ n, mFourierCoeff (MemLp.toLp _ hm) n = mFourierCoeff (Ftor f) n := fun n =>
    integral_congr_ae (ae_eq_rfl.smul (MemLp.coeFn_toLp hm))
  have e2 : ∫ t, ‖(MemLp.toLp _ hm) t‖ ^ 2 = ∫ t, ‖Ftor f t‖ ^ 2 :=
    integral_congr_ae ((MemLp.coeFn_toLp hm).mono (fun t ht => by simp only [ht]))
  simp only [e1, e2] at h
  convert h using 1
  have e3 : ∀ t, ‖Ftor f t‖ ^ 2 = f (rep (t 0)) (rep (t 1)) ^ 2 := by
    intro t; simp [Ftor, Complex.norm_real, sq_abs]
  simp_rw [e3]
  refine (torus_integral (fun x y => f x y ^ 2) (square_integrableOn _
    ((hf.pow_const 2).aestronglyMeasurable) (C ^ 2) (fun p => ?_))).symm
  simp only [uncurry, Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2

end generic

/-! ### Subtracting the `x`-average -/

lemma int_cos_int (m : ℤ) (hm : m ≠ 0) : ∫ x in (0 : ℝ)..1, Real.cos (2 * π * m * x) = 0 := by
  have hc : (2 * π * m : ℝ) ≠ 0 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have := Real.pi_pos; positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
  simp only [mul_one, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
  rw [show 2 * π * (m : ℝ) = ((2 * m : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi, mul_zero]

lemma int_sin_int (m : ℤ) (hm : m ≠ 0) : ∫ x in (0 : ℝ)..1, Real.sin (2 * π * m * x) = 0 := by
  have hc : (2 * π * m : ℝ) ≠ 0 := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have := Real.pi_pos; positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hc, integral_sin]
  simp only [mul_one, mul_zero, Real.cos_zero, smul_eq_mul]
  rw [show 2 * π * (m : ℝ) = (m : ℝ) * (2 * π) by ring, Real.cos_int_mul_two_pi, sub_self, mul_zero]

variable (bs : Finset (ℝ × ℝ)) (T₁ T₂ ρ : ℝ) (K : ℕ)

/-- Average of the count over `x`. -/
def avgX (y : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, cKc bs T₁ T₂ ρ K x y

/-- The count minus its `x`-average. -/
def fHc (x y : ℝ) : ℝ := cKc bs T₁ T₂ ρ K x y - avgX bs T₁ T₂ ρ K y

variable {bs T₁ T₂ ρ K}

/-- Bound on the count. -/
def Cb (bs : Finset (ℝ × ℝ)) (K : ℕ) : ℝ := bs.card * ((2 * K + 1) * (2 * K + 1))

lemma cK_abs (x y : ℝ) : |cKc bs T₁ T₂ ρ K x y| ≤ Cb bs K := by
  have := cK_bounds (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) x y
  rw [abs_of_nonneg this.1]; exact this.2

lemma avgX_meas : Measurable (avgX bs T₁ T₂ ρ K) := by
  have h := (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)).comp measurable_swap
  have e : (uncurry fun y x => cKc bs T₁ T₂ ρ K x y) = uncurry (cKc bs T₁ T₂ ρ K) ∘ Prod.swap := by
    funext p; rfl
  have := meas_param (fun y x => cKc bs T₁ T₂ ρ K x y) (by rw [e]; exact h) (zero_le_one (α := ℝ))
  exact this

lemma avgX_abs (y : ℝ) : |avgX bs T₁ T₂ ρ K y| ≤ Cb bs K := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := Cb bs K)
    (f := fun x => cKc bs T₁ T₂ ρ K x y) (fun x _ => by rw [Real.norm_eq_abs]; exact cK_abs x y)
  simpa [avgX] using this

lemma fHc_meas : Measurable (uncurry (fHc bs T₁ T₂ ρ K)) := by
  show Measurable (fun p : ℝ × ℝ => cKc bs T₁ T₂ ρ K p.1 p.2 - avgX bs T₁ T₂ ρ K p.2)
  exact (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)).sub (avgX_meas.comp measurable_snd)

lemma fHc_abs (x y : ℝ) : |fHc bs T₁ T₂ ρ K x y| ≤ 2 * Cb bs K := by
  unfold fHc
  have := abs_sub (cKc bs T₁ T₂ ρ K x y) (avgX bs T₁ T₂ ρ K y)
  linarith [cK_abs (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) x y,
    avgX_abs (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) y]

lemma avg_term_meas (τ : Trig) (n : Fin 2 → ℤ) :
    Measurable (uncurry fun x y => τ.θ (2 * π * (n 0 * x + n 1 * y)) * avgX bs T₁ T₂ ρ K y) := by
  have : Measurable (fun p : ℝ × ℝ => τ.θ (2 * π * (n 0 * p.1 + n 1 * p.2))) :=
    τ.cont.measurable.comp (by fun_prop)
  exact this.mul (avgX_meas.comp measurable_snd)

lemma coefG_fH (τ : Trig) (n : Fin 2 → ℤ) :
    coefG τ (fHc bs T₁ T₂ ρ K) n = coefG τ (cKc bs T₁ T₂ ρ K) n -
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * avgX bs T₁ T₂ ρ K y := by
  have hm1 := tau_f_meas (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)) cK_abs τ n
  have hb1 := tau_f_bound (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)) cK_abs τ n
  have hm2 := avg_term_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) τ n
  have hb2 : ∀ x y, |τ.θ (2 * π * (n 0 * x + n 1 * y)) * avgX bs T₁ T₂ ρ K y| ≤ Cb bs K :=
    tau_f_bound (f := fun _ y => avgX bs T₁ T₂ ρ K y) (avgX_meas.comp measurable_snd)
      (fun _ y => avgX_abs y) τ n
  unfold coefG fHc
  have inner : ∀ x, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) *
      (cKc bs T₁ T₂ ρ K x y - avgX bs T₁ T₂ ρ K y) =
      (∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * cKc bs T₁ T₂ ρ K x y) -
        ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * avgX bs T₁ T₂ ρ K y := by
    intro x
    rw [← intervalIntegral.integral_sub (ii_of _ hm1 _ hb1 x) (ii_of _ hm2 _ hb2 x)]
    congr 1; funext y; ring
  simp_rw [inner]
  rw [intervalIntegral.integral_sub (io_of _ hm1 _ hb1) (io_of _ hm2 _ hb2)]

lemma avg_coef_zero (τ : Trig) (hτ : τ = trigCos ∨ τ = trigSin) (n : Fin 2 → ℤ) (hn : n 0 ≠ 0) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, τ.θ (2 * π * (n 0 * x + n 1 * y)) * avgX bs T₁ T₂ ρ K y = 0 := by
  set A := avgX bs T₁ T₂ ρ K
  have hA : Measurable A := avgX_meas
  have hAb : ∀ y, |A y| ≤ Cb bs K := avgX_abs
  have hi : ∀ τ' : Trig, IntervalIntegrable (fun y => τ'.θ (2 * π * n 1 * y) * A y) volume 0 1 := by
    intro τ'
    refine bounded_interval_integrable ((τ'.cont.measurable.comp (by fun_prop)).mul hA) (Cb bs K)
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
      simp only [Cy, Sy, trigCos, trigSin]; ring
    · refine ⟨Sy, Cy, fun x => ?_⟩
      have e : ∀ y, trigSin.θ (2 * π * (n 0 * x + n 1 * y)) * A y =
          Real.sin (2 * π * n 0 * x) * (Real.cos (2 * π * n 1 * y) * A y) +
            Real.cos (2 * π * n 0 * x) * (Real.sin (2 * π * n 1 * y) * A y) := by
        intro y; simp only [trigSin]
        rw [show 2 * π * (n 0 * x + n 1 * y) = 2 * π * n 0 * x + 2 * π * n 1 * y by ring, Real.sin_add]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_add (hiC.const_mul _) (hiS.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [Cy, Sy, trigCos, trigSin]; ring
  obtain ⟨p, q, hpq⟩ := key
  simp_rw [hpq]
  have hc : IntervalIntegrable (fun x => p * Real.cos (2 * π * n 0 * x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs : IntervalIntegrable (fun x => q * Real.sin (2 * π * n 0 * x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add hc hs,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    int_cos_int _ hn, int_sin_int _ hn]
  ring

lemma coefG_fH_col (τ : Trig) (n : Fin 2 → ℤ) (hn : n 0 = 0) :
    coefG τ (fHc bs T₁ T₂ ρ K) n = 0 := by
  rw [coefG_fH]
  unfold coefG
  simp only [hn, Int.cast_zero, zero_mul, zero_add]
  have hsq : IntegrableOn (uncurry fun x y => τ.θ (2 * π * (n 1 * y)) * cKc bs T₁ T₂ ρ K x y)
      (uIoc 0 1 ×ˢ uIoc 0 1) := by
    rw [uIoc_of_le zero_le_one]
    refine square_integrableOn _ ?_ (Cb bs K) (fun p => ?_)
    · exact ((τ.cont.measurable.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => 2 * π * (n 1 * p.2)))).mul
        (cK_meas (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K))).aestronglyMeasurable
    · simp only [uncurry, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (τ.bnd _)).trans (cK_abs _ _)
  rw [intervalIntegral_intervalIntegral_swap hsq]
  simp_rw [intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul, avgX]
  ring

/-! ### Coefficients of `fH` for an indexed basis -/

lemma ee_re (t : ℝ) : (ee t).re = Real.cos (2 * π * t) := by
  unfold ee; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re _

lemma ee_im (t : ℝ) : (ee t).im = Real.sin (2 * π * t) := by
  unfold ee; rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im _

lemma norm_sq_sum_ee (N : ℕ) (t : ℕ → ℝ) :
    ‖∑ i ∈ range N, ee (t i)‖ ^ 2 =
      (∑ i ∈ range N, Real.cos (2 * π * t i)) ^ 2 + (∑ i ∈ range N, Real.sin (2 * π * t i)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [ee_re, ee_im]; ring

/-- Row phases `a_i = e(n₀ xᵢ / T₁)`. -/
def aX (xr : ℕ → ℝ) (T₁ : ℝ) (n0 : ℤ) (i : ℕ) : ℂ := ee (n0 * xr i / T₁)

lemma aX_norm (xr : ℕ → ℝ) (T₁ : ℝ) (n0 : ℤ) (i : ℕ) : ‖aX xr T₁ n0 i‖ ≤ 1 := by
  rw [aX, ee_norm]

section indexed

variable {N : ℕ} {xr yr : ℕ → ℝ}

/-- The basis `{(xᵢ, yᵢ) : i < N}`. -/
def bsOf (N : ℕ) (xr yr : ℕ → ℝ) : Finset (ℝ × ℝ) := (range N).image (fun i => (xr i, yr i))

lemma bsOf_injOn {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ i, yr i + δ ≤ yr (i + 1)) :
    Set.InjOn (fun i => (xr i, yr i)) ↑(range N) := by
  intro i _ i' _ h
  simp only [Prod.mk.injEq] at h
  have := sep_abs hδ.le hgap i i'
  rw [h.2, sub_self, abs_zero] at this
  have h0 : |(i : ℝ) - i'| = 0 := by
    have := abs_nonneg ((i : ℝ) - i'); nlinarith
  have : (i : ℝ) = i' := by rw [abs_eq_zero, sub_eq_zero] at h0; exact h0
  exact_mod_cast this

/-- Exact coefficient of `fH` for `n₀ ≠ 0`. -/
lemma coef_fH_sq {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ i, yr i + δ ≤ yr (i + 1))
    (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 < ρ)
    (hK : ∀ b ∈ bsOf N xr yr, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) (n : Fin 2 → ℤ) (hn : n 0 ≠ 0) :
    ‖mFourierCoeff (Ftor (fHc (bsOf N xr yr) T₁ T₂ ρ K)) n‖ ^ 2 =
      ((T₁ * T₂)⁻¹ * ICdisk ρ (n 0 / T₁) (n 1 / T₂)) ^ 2 * ‖Ssum N (aX xr T₁ (n 0)) yr T₂ (n 1)‖ ^ 2 := by
  set bs := bsOf N xr yr
  rw [Ftor_coeff fHc_meas fHc_abs, norm_sq_coeff, coefG_fH, coefG_fH,
    avg_coef_zero trigCos (Or.inl rfl) n hn, avg_coef_zero trigSin (Or.inr rfl) n hn, sub_zero, sub_zero]
  have eC : coefG trigCos (cKc bs T₁ T₂ ρ K) n = coefK trigCos bs T₁ T₂ ρ K n := rfl
  have eS : coefG trigSin (cKc bs T₁ T₂ ρ K) n = coefK trigSin bs T₁ T₂ ρ K n := rfl
  rw [eC, eS, coefK_eq trigCos (Or.inl rfl) h1 h2 hρ hK n, coefK_eq trigSin (Or.inr rfl) h1 h2 hρ hK n]
  have hinj := bsOf_injOn (xr := xr) (N := N) hδ hgap
  rw [show bs = (range N).image (fun i => (xr i, yr i)) from rfl]
  rw [Finset.sum_image (f := fun b : ℝ × ℝ => (T₁ * T₂)⁻¹ * (trigCos.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2)) *
      ICdisk ρ (n 0 / T₁) (n 1 / T₂))) hinj,
    Finset.sum_image (f := fun b : ℝ × ℝ => (T₁ * T₂)⁻¹ * (trigSin.θ (2 * π * (n 0 / T₁ * b.1 + n 1 / T₂ * b.2)) *
      ICdisk ρ (n 0 / T₁) (n 1 / T₂))) hinj]
  have hS : Ssum N (aX xr T₁ (n 0)) yr T₂ (n 1) =
      ∑ i ∈ range N, ee (n 0 / T₁ * xr i + n 1 / T₂ * yr i) := by
    unfold Ssum aX
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← ee_add]; congr 1; ring
  rw [hS, norm_sq_sum_ee]
  simp only [trigCos, trigSin]
  have eg : ∀ g : ℕ → ℝ, ∑ x ∈ range N, (T₁ * T₂)⁻¹ * (g x * ICdisk ρ (n 0 / T₁) (n 1 / T₂)) =
      (T₁ * T₂)⁻¹ * ICdisk ρ (n 0 / T₁) (n 1 / T₂) * ∑ x ∈ range N, g x := by
    intro g; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); ring
  rw [eg (fun x => Real.cos (2 * π * (n 0 / T₁ * xr x + n 1 / T₂ * yr x))),
    eg (fun x => Real.sin (2 * π * (n 0 / T₁ * xr x + n 1 / T₂ * yr x)))]
  ring

lemma coef_fH_col (n : Fin 2 → ℤ) (hn : n 0 = 0) :
    ‖mFourierCoeff (Ftor (fHc (bsOf N xr yr) T₁ T₂ ρ K)) n‖ ^ 2 = 0 := by
  rw [Ftor_coeff fHc_meas fHc_abs, coefG_fH_col trigCos n hn, coefG_fH_col trigSin n hn]
  simp

end indexed

end

end TorquatoStillinger
