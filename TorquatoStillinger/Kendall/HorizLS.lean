module

public import TorquatoStillinger.Kendall.Parseval
public import TorquatoStillinger.Kendall.LargeSieve

@[expose] public section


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

/-! ### Summation by blocks -/

lemma IC_sq_le (hρ : 0 < ρ) (ξ₁ ξ₂ : ℝ) (hξ : ξ₁ ≠ 0) {m : ℝ} (hm : 0 < m) (hm' : m ≤ max |ξ₁| |ξ₂|) :
    ICdisk ρ ξ₁ ξ₂ ^ 2 ≤ 16 / π ^ 2 * ρ / m ^ 3 := by
  have hb := double_C_bound hρ le_rfl ξ₁ ξ₂ (Or.inl hξ)
  set M := max |ξ₁| |ξ₂|
  have hM : 0 < M := lt_of_lt_of_le hm hm'
  have hpi := Real.pi_pos
  have h0 : 0 ≤ 4 / π * Real.sqrt (ρ / M) / M := by positivity
  calc ICdisk ρ ξ₁ ξ₂ ^ 2 = |ICdisk ρ ξ₁ ξ₂| ^ 2 := (sq_abs _).symm
    _ ≤ (4 / π * Real.sqrt (ρ / M) / M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = 16 / π ^ 2 * ρ / M ^ 3 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
    _ ≤ 16 / π ^ 2 * ρ / m ^ 3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ hm.le hm' 3

lemma block_freq_bound {T₂ : ℝ} (h2 : 0 < T₂) (j : ℤ) (t : ℕ) (ht : t < ⌈T₂⌉₊ + 1) :
    (|j| : ℝ) - 1 ≤ |((j * (⌈T₂⌉₊ + 1 : ℕ) + t : ℤ) : ℝ)| / T₂ := by
  set q : ℕ := ⌈T₂⌉₊ + 1
  have hq : T₂ ≤ q := by simp only [q]; push_cast; linarith [Nat.le_ceil T₂]
  rw [le_div_iff₀ h2]
  rcases le_or_gt 0 j with hj | hj
  · have hn : (0 : ℝ) ≤ ((j * q + t : ℤ) : ℝ) := by push_cast; positivity
    rw [abs_of_nonneg hn, abs_of_nonneg (by exact_mod_cast hj)]
    push_cast
    have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [mul_le_mul_of_nonneg_left hq hj']
  · have htq : (t : ℤ) + 1 ≤ q := by omega
    have hneg : j * (q : ℤ) + t < 0 := by nlinarith
    have hn : ((j * q + t : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
    rw [abs_of_neg hn, abs_of_neg (by exact_mod_cast hj)]
    have h3 : (((j + 1) * q : ℤ) : ℝ) ≥ ((j * q + t : ℤ) : ℝ) + 1 := by exact_mod_cast (by linarith : (j + 1) * (q : ℤ) ≥ j * q + t + 1)
    push_cast at h3 ⊢
    have hj1 : (j : ℝ) + 1 ≤ 0 := by exact_mod_cast (show j + 1 ≤ 0 by omega)
    nlinarith [mul_le_mul_of_nonpos_left hq hj1]

section final

variable {N : ℕ} {xr yr : ℕ → ℝ} {δ : ℝ}

/-- Block weight `m_j = max(|n₀|/T₁, |j| - 1)`. -/
def mj (T₁ : ℝ) (n0 j : ℤ) : ℝ := max (|(n0 : ℝ)| / T₁) (|(j : ℝ)| - 1)

lemma block_sum (hδ : 0 < δ) (hgap : ∀ i, yr i + δ ≤ yr (i + 1))
    (hspan : ∀ i < N, ∀ i' < N, |yr i - yr i'| ≤ T₂ / 2)
    (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 < ρ)
    (hK : ∀ b ∈ bsOf N xr yr, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) (n0 j : ℤ) (hn0 : n0 ≠ 0) :
    ∑ t ∈ range (⌈T₂⌉₊ + 1), ‖mFourierCoeff (Ftor (fHc (bsOf N xr yr) T₁ T₂ ρ K))
        ![n0, j * (⌈T₂⌉₊ + 1 : ℕ) + t]‖ ^ 2 ≤
      ((T₁ * T₂)⁻¹) ^ 2 * (16 / π ^ 2 * ρ / mj T₁ n0 j ^ 3) * (8 * N * (⌈T₂⌉₊ + 1 + T₂ / δ)) := by
  set Q := ⌈T₂⌉₊
  have hn0' : (0 : ℝ) < |(n0 : ℝ)| / T₁ := div_pos (abs_pos.mpr (by exact_mod_cast hn0)) h1
  have hm : 0 < mj T₁ n0 j := lt_of_lt_of_le hn0' (le_max_left _ _)
  have hterm : ∀ t ∈ range (Q + 1), ‖mFourierCoeff (Ftor (fHc (bsOf N xr yr) T₁ T₂ ρ K))
      ![n0, j * (Q + 1 : ℕ) + t]‖ ^ 2 ≤ ((T₁ * T₂)⁻¹) ^ 2 * (16 / π ^ 2 * ρ / mj T₁ n0 j ^ 3) *
        ‖Ssum N (aX xr T₁ n0) yr T₂ (j * (Q + 1 : ℕ) + t)‖ ^ 2 := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    rw [coef_fH_sq hδ hgap h1 h2 hρ hK _ (by simpa using hn0)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply IC_sq_le hρ _ _ (div_ne_zero (by exact_mod_cast hn0) h1.ne') hm
    unfold mj
    apply max_le_max
    · rw [abs_div, abs_of_pos h1]
    · rw [abs_div, abs_of_pos h2]; exact block_freq_bound h2 j t ht'
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := large_sieve N (aX xr T₁ n0) (aX_norm xr T₁ n0) yr h2 hδ hgap hspan (j * (Q + 1 : ℕ)) Q
  push_cast at this ⊢
  exact this

/-- The constant `c = min(1/T₁, 1/2)` in `m_j ≥ c ‖(n₀, j)‖`. -/
lemma mj_ge (h1 : 0 < T₁) (n0 j : ℤ) (hn0 : n0 ≠ 0) :
    min (1 / T₁) (1 / 2) * ‖(![n0, j] : Fin 2 → ℤ)‖ ≤ mj T₁ n0 j := by
  set c := min (1 / T₁) (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hcT : c ≤ 1 / T₁ := min_le_left _ _
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  have hn : (1 : ℝ) ≤ |(n0 : ℝ)| := by
    have : (1 : ℤ) ≤ |n0| := Int.one_le_abs hn0
    exact_mod_cast this
  have hA : c * |(n0 : ℝ)| ≤ mj T₁ n0 j := by
    refine le_trans ?_ (le_max_left _ _)
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hcT (abs_nonneg _)
  have hB : c * |(j : ℝ)| ≤ mj T₁ n0 j := by
    rcases le_or_gt 2 |(j : ℝ)| with hj | hj
    · refine le_trans ?_ (le_max_right _ _)
      have := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (j : ℝ))
      linarith
    · have hj1 : |(j : ℝ)| ≤ 1 := by
        have : |j| < 2 := by exact_mod_cast hj
        have : |j| ≤ 1 := by omega
        exact_mod_cast this
      exact le_trans (mul_le_mul_of_nonneg_left (hj1.trans hn) hc.le) hA
  have hm0 : 0 ≤ mj T₁ n0 j := le_trans (by positivity) hA
  rw [← le_div_iff₀' hc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Int.norm_eq_abs]
    rw [le_div_iff₀' hc]; push_cast; exact hA
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, Int.norm_eq_abs]
    rw [le_div_iff₀' hc]; push_cast; exact hB


lemma inv_mj_cube (h1 : 0 < T₁) (n0 j : ℤ) (hn0 : n0 ≠ 0) :
    1 / mj T₁ n0 j ^ 3 ≤ (min (1 / T₁) (1 / 2))⁻¹ ^ 3 * ‖(![n0, j] : Fin 2 → ℤ)‖ ^ (-3 : ℝ) := by
  set c := min (1 / T₁) (1 / 2)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  set v : Fin 2 → ℤ := ![n0, j]
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (by
    intro h; apply hn0; have := congrFun h 0; simpa [v] using this)
  have hle := mj_ge h1 n0 j hn0
  have e : c⁻¹ ^ 3 * ‖v‖ ^ (-3 : ℝ) = 1 / (c * ‖v‖) ^ 3 := by
    rw [Real.rpow_neg (norm_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 3)

/-- **Horizontal Kendall bound via the large sieve.** For separated rows (gaps `≥ δ`, spread
`≤ T₂/2`), the count minus its `x`-average has mean square `O(ρ · N (T₂ + T₂/δ) / (T₁T₂)²)`,
whatever the row offsets. -/
theorem horiz_crystal (hδ : 0 < δ) (hgap : ∀ i, yr i + δ ≤ yr (i + 1))
    (hspan : ∀ i < N, ∀ i' < N, |yr i - yr i'| ≤ T₂ / 2)
    (h1 : 0 < T₁) (h2 : 0 < T₂) (hρ : 0 < ρ)
    (hK : ∀ b ∈ bsOf N xr yr, (-b.1 - K * T₁ ≤ -ρ ∧ ρ ≤ -b.1 + (K + 1) * T₁) ∧
      (-b.2 - K * T₂ ≤ -ρ ∧ ρ ≤ -b.2 + (K + 1) * T₂)) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fHc (bsOf N xr yr) T₁ T₂ ρ K x y ^ 2 ≤
      ((T₁ * T₂)⁻¹) ^ 2 * (16 / π ^ 2 * ρ) * (8 * N * (⌈T₂⌉₊ + 1 + T₂ / δ)) *
        (min (1 / T₁) (1 / 2))⁻¹ ^ 3 * ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-3 : ℝ) := by
  have hP := parseval_gen (fHc_meas (bs := bsOf N xr yr) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)) fHc_abs
  rw [← hP.tsum_eq]
  refine Real.tsum_le_of_sum_le (fun n => by positivity) (fun s => ?_)
  set g : (Fin 2 → ℤ) → ℝ := fun n => ‖mFourierCoeff (Ftor (fHc (bsOf N xr yr) T₁ T₂ ρ K)) n‖ ^ 2 with hg
  set Q := ⌈T₂⌉₊
  set c := min (1 / T₁) (1 / 2)
  set Cst := ((T₁ * T₂)⁻¹) ^ 2 * (16 / π ^ 2 * ρ) * (8 * N * (Q + 1 + T₂ / δ)) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set K0 : ℕ := s.sup (fun n => (n 0).natAbs + (n 1).natAbs)
  set D0 : Finset ℤ := (Finset.Icc (-(K0 : ℤ)) K0).filter (· ≠ 0)
  set DJ : Finset ℤ := Finset.Icc (-(K0 : ℤ)) K0
  set Φ : ℤ × ℤ × ℕ → Fin 2 → ℤ := fun q => ![q.1, q.2.1 * (Q + 1 : ℕ) + q.2.2] with hΦ
  set D := D0 ×ˢ DJ ×ˢ range (Q + 1)
  have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
  -- step 1: only `n₀ ≠ 0` contributes, and those lie in `Φ(D)`
  have hstep1 : ∑ n ∈ s, g n ≤ ∑ q ∈ D, g (Φ q) := by
    rw [← Finset.sum_filter_of_ne (p := fun n : Fin 2 → ℤ => n 0 ≠ 0) (fun n _ hne h0 => hne (by
      simp only [hg]; exact coef_fH_col n h0))]
    have hinj : Set.InjOn Φ ↑D := by
      intro q hq q' hq' h
      simp only [D, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hq hq'
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp only [hΦ, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      have ht := hq.2.2; have ht' := hq'.2.2
      have hj : q.2.1 = q'.2.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · have : (q.2.1 + 1) * ((Q + 1 : ℕ) : ℤ) ≤ q'.2.1 * ((Q + 1 : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          push_cast at this e1; nlinarith
        · have : (q'.2.1 + 1) * ((Q + 1 : ℕ) : ℤ) ≤ q.2.1 * ((Q + 1 : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by positivity)
          push_cast at this e1; nlinarith
      have htt : q.2.2 = q'.2.2 := by rw [hj] at e1; omega
      exact Prod.ext e0 (Prod.ext hj htt)
    have hsub : s.filter (fun n : Fin 2 → ℤ => n 0 ≠ 0) ⊆ D.image Φ := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      have hbound : (n 0).natAbs + (n 1).natAbs ≤ K0 := Finset.le_sup (f := fun n : Fin 2 → ℤ =>
        (n 0).natAbs + (n 1).natAbs) hn.1
      have hq0 : (0 : ℤ) < ((Q + 1 : ℕ) : ℤ) := by positivity
      set j := n 1 / ((Q + 1 : ℕ) : ℤ)
      set t := n 1 % ((Q + 1 : ℕ) : ℤ)
      have ht0 : 0 ≤ t := Int.emod_nonneg _ hq0.ne'
      have ht1 : t < ((Q + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ hq0
      have hdecomp : j * ((Q + 1 : ℕ) : ℤ) + t = n 1 := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod _ _
      have hq1 : (1 : ℤ) ≤ ((Q + 1 : ℕ) : ℤ) := by omega
      have hjb : |j| ≤ |n 1| := by
        rcases le_or_gt 0 j with hj | hj
        · have : j ≤ j * ((Q + 1 : ℕ) : ℤ) := by nlinarith
          rw [abs_of_nonneg hj, abs_of_nonneg (by linarith)]; linarith
        · have : (j + 1) * ((Q + 1 : ℕ) : ℤ) ≤ j + 1 := by nlinarith
          rw [abs_of_neg hj, abs_of_neg (by nlinarith)]; nlinarith
      simp only [Finset.mem_image]
      refine ⟨(n 0, j, t.toNat), ?_, ?_⟩
      · simp only [D, D0, DJ, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        have a0 : |n 0| ≤ K0 := by rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (n 0).natAbs ≤ K0)
        have a1 : |n 1| ≤ K0 := by rw [Int.abs_eq_natAbs]; exact_mod_cast (by omega : (n 1).natAbs ≤ K0)
        refine ⟨⟨⟨by linarith [neg_abs_le (n 0)], by linarith [le_abs_self (n 0)]⟩, hn.2⟩,
          ⟨by linarith [neg_abs_le j], by linarith [le_abs_self j]⟩, by omega⟩
      · funext i
        fin_cases i
        · simp [hΦ]
        · simp only [hΦ, Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
          rw [Int.toNat_of_nonneg ht0]; exact hdecomp
    calc ∑ n ∈ s.filter (fun n : Fin 2 → ℤ => n 0 ≠ 0), g n ≤ ∑ n ∈ D.image Φ, g n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg0 n)
      _ = ∑ q ∈ D, g (Φ q) := Finset.sum_image hinj
  -- step 2: blocks
  have hstep2 : ∑ q ∈ D, g (Φ q) ≤
      ∑ p ∈ D0 ×ˢ DJ, Cst * (c⁻¹ ^ 3 * ‖(![p.1, p.2] : Fin 2 → ℤ)‖ ^ (-3 : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_product]
    refine Finset.sum_le_sum (fun n0 hn0 => ?_)
    rw [Finset.sum_product]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hn0' : n0 ≠ 0 := (Finset.mem_filter.mp hn0).2
    have hb := block_sum (K := K) (xr := xr) hδ hgap hspan h1 h2 hρ hK n0 j hn0'
    have hm := inv_mj_cube h1 n0 j hn0'
    calc ∑ t ∈ range (Q + 1), g (Φ (n0, j, t))
        ≤ ((T₁ * T₂)⁻¹) ^ 2 * (16 / π ^ 2 * ρ / mj T₁ n0 j ^ 3) * (8 * N * (⌈T₂⌉₊ + 1 + T₂ / δ)) := hb
      _ = Cst * (1 / mj T₁ n0 j ^ 3) := by rw [hCst]; ring
      _ ≤ Cst * (c⁻¹ ^ 3 * ‖(![n0, j] : Fin 2 → ℤ)‖ ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hm hCst0
  -- step 3: compare with the full lattice sum
  have hsum := EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)
  have hψ : Set.InjOn (fun p : ℤ × ℤ => (![p.1, p.2] : Fin 2 → ℤ)) ↑(D0 ×ˢ DJ) := by
    intro p _ p' _ h
    have e0 := congrFun h 0; have e1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e0 e1
    exact Prod.ext e0 e1
  have hstep3 : ∑ p ∈ D0 ×ˢ DJ, Cst * (c⁻¹ ^ 3 * ‖(![p.1, p.2] : Fin 2 → ℤ)‖ ^ (-3 : ℝ)) ≤
      Cst * c⁻¹ ^ 3 * ∑' v : Fin 2 → ℤ, ‖v‖ ^ (-3 : ℝ) := by
    rw [show (∑ p ∈ D0 ×ˢ DJ, Cst * (c⁻¹ ^ 3 * ‖(![p.1, p.2] : Fin 2 → ℤ)‖ ^ (-3 : ℝ))) =
      Cst * c⁻¹ ^ 3 * ∑ p ∈ D0 ×ˢ DJ, ‖(![p.1, p.2] : Fin 2 → ℤ)‖ ^ (-3 : ℝ) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => ?_); ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.sum_image (f := fun v : Fin 2 → ℤ => ‖v‖ ^ (-3 : ℝ)) hψ]
    exact hsum.sum_le_tsum _ (fun v _ => by positivity)
  calc ∑ n ∈ s, g n ≤ _ := hstep1
    _ ≤ _ := hstep2
    _ ≤ _ := hstep3
    _ = _ := by rw [hCst]


end final

end

end TorquatoStillinger
