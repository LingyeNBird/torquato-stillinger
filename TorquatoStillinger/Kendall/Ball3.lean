module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section


/-!
# Fourier decay of the three-dimensional ball

`|∫_{|v| ≤ R} cos(2π K·v) dv| ≤ R/(π|K|²) + 1/(2π²|K|³)` (`ball3_ft_bound`).

Proof: rotation invariance (a reflection in `WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))` maps `K` to `|K| e₁`),
Fubini with the area `π(R² - t²)` of the slices, and the explicit integral
`∫_{-R}^{R} (R² - s²) cos(a s) ds = 4 (sin aR - aR cos aR)/a³`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Real

/-! ### The one-dimensional integral -/

lemma profile_integral (R a : ℝ) (ha : a ≠ 0) :
    ∫ s in (-R)..R, (R ^ 2 - s ^ 2) * Real.cos (a * s) =
      4 * (Real.sin (a * R) - a * R * Real.cos (a * R)) / a ^ 3 := by
  set F : ℝ → ℝ := fun s => (R ^ 2 - s ^ 2) * Real.sin (a * s) / a - 2 * s * Real.cos (a * s) / a ^ 2 +
    2 * Real.sin (a * s) / a ^ 3
  have hF : ∀ s, HasDerivAt F ((R ^ 2 - s ^ 2) * Real.cos (a * s)) s := by
    intro s
    have hl : HasDerivAt (fun s => a * s) a s := by simpa using (hasDerivAt_id s).const_mul a
    have h1 := hl.sin
    have h2 := hl.cos
    have hp : HasDerivAt (fun s => R ^ 2 - s ^ 2) (-(2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_sub (R ^ 2))
    have hs2 : HasDerivAt (fun s : ℝ => 2 * s) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have := (((hp.mul h1).div_const a).sub ((hs2.mul h2).div_const (a ^ 2))).add
      ((h1.const_mul 2).div_const (a ^ 3))
    convert this using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
    ((Continuous.intervalIntegrable (by fun_prop) _ _))]
  simp only [F, Real.sin_neg, Real.cos_neg, mul_neg]
  field_simp
  ring

lemma profile_bound (R a : ℝ) (hR : 0 ≤ R) (ha : 0 < a) :
    |∫ s in (-R)..R, (R ^ 2 - s ^ 2) * Real.cos (a * s)| ≤ 4 * (1 + a * R) / a ^ 3 := by
  rw [profile_integral R a ha.ne', abs_div, abs_of_pos (by positivity : (0 : ℝ) < a ^ 3), abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc |Real.sin (a * R) - a * R * Real.cos (a * R)| ≤ |Real.sin (a * R)| + |a * R * Real.cos (a * R)| :=
        abs_sub _ _
    _ ≤ 1 + a * R := by
        have h1 := Real.abs_sin_le_one (a * R)
        have h2 := Real.abs_cos_le_one (a * R)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * R)]
        have : a * R * |Real.cos (a * R)| ≤ a * R := mul_le_of_le_one_right (by positivity) h2
        linarith

/-! ### Rotation invariance in `W3 = ℓ²(ℝ × ℓ²(ℝ × ℝ))` -/

abbrev V2 := WithLp 2 (ℝ × ℝ)
abbrev W3 := WithLp 2 (ℝ × V2)

lemma finrank_V2 : Module.finrank ℝ V2 = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq]; simp

/-- The ball integrand. -/
def gW (R : ℝ) (κ w : W3) : ℝ := if ‖w‖ ≤ R then Real.cos (2 * π * inner ℝ κ w) else 0

lemma gW_iso (R : ℝ) (κ : W3) (Q : W3 ≃ₗᵢ[ℝ] W3) :
    ∫ w, gW R κ w = ∫ w, gW R (Q.symm κ) w := by
  rw [← (Q.measurePreserving).integral_comp Q.toHomeomorph.measurableEmbedding]
  congr 1; funext w
  unfold gW
  rw [LinearIsometryEquiv.norm_map]
  congr 3
  conv_lhs => rw [← Q.apply_symm_apply κ]
  exact Q.inner_map_map _ _

def e1 : W3 := WithLp.toLp 2 ((1 : ℝ), (0 : V2))

lemma norm_e1 : ‖e1‖ = 1 := by
  have h : ‖e1‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [e1]
  have h0 := norm_nonneg e1
  nlinarith

lemma gW_radial (R : ℝ) (κ : W3) : ∫ w, gW R κ w = ∫ w, gW R (‖κ‖ • e1) w := by
  set Q := Submodule.reflection (ℝ ∙ (κ - ‖κ‖ • e1))ᗮ
  have hn : ‖κ‖ = ‖‖κ‖ • e1‖ := by rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs, abs_norm]
  have hQ : Q κ = ‖κ‖ • e1 := Submodule.reflection_sub hn
  rw [gW_iso R κ Q, Submodule.reflection_symm, hQ]

/-! ### Slicing along the axis -/

lemma area_V2 (r : ℝ) (hr : 0 ≤ r) : volume.real (Metric.closedBall (0 : V2) r) = π * r ^ 2 := by
  rw [Measure.real, InnerProductSpace.volume_closedBall_of_dim_even (k := 1) finrank_V2, finrank_V2]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma inner_slice (R s t : ℝ) :
    ∫ u : V2, (if t ^ 2 + ‖u‖ ^ 2 ≤ R ^ 2 then Real.cos (2 * π * (s * t)) else 0) =
      if t ^ 2 ≤ R ^ 2 then π * (R ^ 2 - t ^ 2) * Real.cos (2 * π * (s * t)) else 0 := by
  split_ifs with ht
  · set r := Real.sqrt (R ^ 2 - t ^ 2)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have e : (fun u : V2 => if t ^ 2 + ‖u‖ ^ 2 ≤ R ^ 2 then Real.cos (2 * π * (s * t)) else 0) =
        (Metric.closedBall (0 : V2) r).indicator (fun _ => Real.cos (2 * π * (s * t))) := by
      funext u
      have hiff : t ^ 2 + ‖u‖ ^ 2 ≤ R ^ 2 ↔ u ∈ Metric.closedBall (0 : V2) r := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by linarith)]
        constructor <;> intro h <;> linarith
      by_cases h : t ^ 2 + ‖u‖ ^ 2 ≤ R ^ 2
      · rw [if_pos h, Set.indicator_of_mem (hiff.mp h)]
      · rw [if_neg h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]
    rw [e, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, area_V2 r hr, smul_eq_mul,
      Real.sq_sqrt (by linarith)]
  · have e : (fun u : V2 => if t ^ 2 + ‖u‖ ^ 2 ≤ R ^ 2 then Real.cos (2 * π * (s * t)) else 0) = fun _ => 0 := by
      funext u; rw [if_neg]; push Not at ht ⊢; nlinarith [sq_nonneg ‖u‖]
    rw [e, integral_zero]

lemma gW_axis (R s : ℝ) (hR : 0 ≤ R) :
    ∫ w, gW R (s • e1) w = π * ∫ t in (-R)..R, (R ^ 2 - t ^ 2) * Real.cos ((2 * π * s) * t) := by
  have hmp := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ V2
  set H : ℝ × V2 → ℝ := fun p =>
    if p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 then Real.cos (2 * π * (s * p.1)) else 0 with hH
  have hpt : ∀ w : W3, gW R (s • e1) w = H ((MeasurableEquiv.toLp 2 (ℝ × V2)).symm w) := by
    intro w
    simp only [gW, hH]
    have hn : ‖w‖ ^ 2 = (w.ofLp.1) ^ 2 + ‖w.ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rfl
    have hi : inner ℝ (s • e1) w = s * w.ofLp.1 := by
      rw [real_inner_smul_left, WithLp.prod_inner_apply]; simp [e1]
    have hiff : ‖w‖ ≤ R ↔ (w.ofLp.1) ^ 2 + ‖w.ofLp.2‖ ^ 2 ≤ R ^ 2 := by
      rw [← hn]; exact (sq_le_sq₀ (norm_nonneg _) hR).symm
    simp only [MeasurableEquiv.toLp_symm_apply, hi]
    exact if_congr hiff rfl rfl
  simp_rw [hpt]
  rw [hmp.integral_comp' (g := H)]
  -- Fubini
  have hS : IsCompact {p : ℝ × V2 | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × V2)) (r := R)).subset (fun p hp => ?_)
      simp only [Set.mem_ofPred_eq] at hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
      constructor
      · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖p.2‖]) hR |> fun h => abs_le.mpr h
      · exact (sq_le_sq₀ (norm_nonneg _) hR).mp (by nlinarith [sq_nonneg p.1])
  have hHind : H = {p : ℝ × V2 | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}.indicator
      (fun p => Real.cos (2 * π * (s * p.1))) := by
    funext p; simp only [hH, Set.indicator_apply, Set.mem_ofPred_eq]
  have hint : Integrable H := by
    rw [hHind, integrable_indicator_iff (hS.isClosed.measurableSet)]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact hS
  rw [Measure.volume_eq_prod, integral_prod H (by rw [← Measure.volume_eq_prod]; exact hint)]
  simp only [hH]
  simp_rw [inner_slice]
  -- the outer integral
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-R) R)
    (f := fun t => if t ^ 2 ≤ R ^ 2 then π * (R ^ 2 - t ^ 2) * Real.cos (2 * π * (s * t)) else 0)
    (fun t ht => ?_)]
  · refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have : t ^ 2 ≤ R ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [if_pos this]; ring_nf
  · simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    split_ifs with h
    · have ht' : t = -R := by rcases ht with ht | ht <;> nlinarith
      rw [ht']; ring
    · rfl

/-! ### Back to coordinates; the bound -/

/-- `∫_{|v| ≤ R} cos(2π (a, b, c)·v) dv` in the coordinates `ℝ × (ℝ × ℝ)`. -/
def ball3F (R a b c : ℝ) : ℝ :=
  ∫ v : ℝ × (ℝ × ℝ), (if v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤ R ^ 2 then
    Real.cos (2 * π * (a * v.1 + b * v.2.1 + c * v.2.2)) else 0)

def e3 : W3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (ℝ × V2)).symm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm)

lemma e3_mp : MeasurePreserving e3 := by
  refine (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ V2).trans ?_
  exact (MeasurePreserving.id volume).prod (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ)

lemma ball3F_eq (R a b c : ℝ) (hR : 0 ≤ R) :
    ball3F R a b c = ∫ w, gW R (WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))) w := by
  unfold ball3F
  rw [← e3_mp.integral_comp']
  congr 1; funext w
  simp only [gW]
  have h2 : ‖w.ofLp.2‖ ^ 2 = (w.ofLp.2.ofLp.1) ^ 2 + (w.ofLp.2.ofLp.2) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]; rfl
  have hn : ‖w‖ ^ 2 = (w.ofLp.1) ^ 2 + ((w.ofLp.2.ofLp.1) ^ 2 + (w.ofLp.2.ofLp.2) ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, ← h2]; rfl
  have hi : inner ℝ (WithLp.toLp 2 (a, WithLp.toLp 2 (b, c)) : W3) w =
      a * w.ofLp.1 + b * w.ofLp.2.ofLp.1 + c * w.ofLp.2.ofLp.2 := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp; ring
  have hiff : ‖w‖ ≤ R ↔ (w.ofLp.1) ^ 2 + (w.ofLp.2.ofLp.1) ^ 2 + (w.ofLp.2.ofLp.2) ^ 2 ≤ R ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) hR, hn, add_assoc]
  rw [hi]
  exact (if_congr hiff rfl rfl).symm

/-- **Fourier decay of the 3D ball.** -/
theorem ball3_ft_bound (R a b c : ℝ) (hR : 0 ≤ R) (hs : 0 < a ^ 2 + b ^ 2 + c ^ 2) :
    |ball3F R a b c| ≤ R / (π * (a ^ 2 + b ^ 2 + c ^ 2)) +
      1 / (2 * π ^ 2 * Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) ^ 3) := by
  set κ : W3 := WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))
  set S := Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2)
  have hS : 0 < S := Real.sqrt_pos.mpr hs
  have hS2 : S ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := Real.sq_sqrt hs.le
  have hκ : ‖κ‖ = S := by
    have h : ‖κ‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [κ, WithLp.prod_norm_sq_eq_of_L2]; ring
    rw [← Real.sqrt_sq (norm_nonneg κ), h]
  rw [ball3F_eq R a b c hR, gW_radial, hκ, gW_axis R S hR]
  have hpi := Real.pi_pos
  have hb := profile_bound R (2 * π * S) hR (by positivity)
  rw [abs_mul, abs_of_pos hpi]
  calc π * |∫ t in (-R)..R, (R ^ 2 - t ^ 2) * Real.cos (2 * π * S * t)|
      ≤ π * (4 * (1 + 2 * π * S * R) / (2 * π * S) ^ 3) := mul_le_mul_of_nonneg_left hb hpi.le
    _ = R / (π * S ^ 2) + 1 / (2 * π ^ 2 * S ^ 3) := by field_simp; ring
    _ = _ := by rw [hS2]

end

end TorquatoStillinger
