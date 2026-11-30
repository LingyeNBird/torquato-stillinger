import TorquatoStillinger.Kendall.Coeff
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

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
def FK (t : UnitAddTorus (Fin 2)) : ℂ := (cK bs T₁ T₂ ρ K (rep (t 0)) (rep (t 1)) : ℂ)

lemma FK_memLp : MemLp (FK bs T₁ T₂ ρ K) 2 := by
  refine MemLp.of_bound (Complex.measurable_ofReal.comp (torus_meas cK_meas)).aestronglyMeasurable
    (bs.card * ((2 * K + 1) * (2 * K + 1))) (ae_of_all _ (fun t => ?_))
  simp only [FK, Complex.norm_real, Real.norm_eq_abs]
  have := cK_bound (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) (rep (t 0)) (rep (t 1))
  rw [abs_of_nonneg this.1]; exact this.2

lemma cK_sq_integrableOn : IntegrableOn (uncurry (fun x y => cK bs T₁ T₂ ρ K x y ^ 2))
    (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  refine square_integrableOn _ ((cK_meas.pow_const 2).aestronglyMeasurable) ((bs.card * ((2 * K + 1) * (2 * K + 1))) ^ 2)
    (fun p => ?_)
  have := cK_bound (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K) p.1 p.2
  simp only [uncurry, Real.norm_eq_abs, abs_pow, abs_of_nonneg this.1]
  exact pow_le_pow_left₀ this.1 this.2 2

/-- **Parseval** for the crystal count. -/
lemma parseval_cK : HasSum (fun n => ‖mFourierCoeff (FK bs T₁ T₂ ρ K) n‖ ^ 2)
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, cK bs T₁ T₂ ρ K x y ^ 2) := by
  have hm := FK_memLp (bs := bs) (T₁ := T₁) (T₂ := T₂) (ρ := ρ) (K := K)
  have h := hasSum_sq_mFourierCoeff (MemLp.toLp _ hm)
  have e1 : ∀ n, mFourierCoeff (MemLp.toLp _ hm) n = mFourierCoeff (FK bs T₁ T₂ ρ K) n := fun n =>
    integral_congr_ae (ae_eq_rfl.smul (MemLp.coeFn_toLp hm))
  have e2 : ∫ t, ‖(MemLp.toLp _ hm) t‖ ^ 2 = ∫ t, ‖FK bs T₁ T₂ ρ K t‖ ^ 2 :=
    integral_congr_ae ((MemLp.coeFn_toLp hm).mono (fun t ht => by simp only [ht]))
  simp only [e1, e2] at h
  convert h using 1
  have e3 : ∀ t, ‖FK bs T₁ T₂ ρ K t‖ ^ 2 = cK bs T₁ T₂ ρ K (rep (t 0)) (rep (t 1)) ^ 2 := by
    intro t; simp [FK, Complex.norm_real, sq_abs]
  simp_rw [e3]
  exact (torus_integral (fun x y => cK bs T₁ T₂ ρ K x y ^ 2) cK_sq_integrableOn).symm

end

end TorquatoStillinger
