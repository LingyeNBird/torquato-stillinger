module

public import TorquatoStillinger.Pisot.Rows

@[expose] public section


/-!
# The horizontal average of a product of two row errors

For `M = N₀ L / 2` (an integer number of horizontal periods) and a fixed window height `x₂`,

  `∫_{-M}^{M} rowErr₁ · rowErr₂ dx₁ = 2M · pairCorr(x₂)`

when both rows meet the disk, and `0` otherwise. Integrating over `x₂ ∈ [-M, M]` then gives the
per-pair box bounds used in `Horizontal`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set

lemma saw_prod_intervalIntegrable (p q a b : ℝ) :
    IntervalIntegrable (fun v => saw (v + p) * saw (v + q)) volume a b := by
  refine (intervalIntegrable_iff.mpr ?_)
  refine Measure.integrableOn_of_bounded (M := 1 / 4) ?_ ?_ ?_
  · simp
  · exact ((saw_measurable.comp (measurable_id.add_const p)).mul
      (saw_measurable.comp (measurable_id.add_const q))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_saw_le (v + p); have h2 := abs_saw_le (v + q)
    nlinarith [abs_nonneg (saw (v + p)), abs_nonneg (saw (v + q))]

/-- The periodic integrand after the substitution `v = x₁ / L`. -/
def gPair (p1 q1 p2 q2 v : ℝ) : ℝ := (-saw (v + p1) + saw (v + q1)) * (-saw (v + p2) + saw (v + q2))

lemma gPair_expand (p1 q1 p2 q2 v : ℝ) : gPair p1 q1 p2 q2 v =
    saw (v + p1) * saw (v + p2) - saw (v + p1) * saw (v + q2) - saw (v + q1) * saw (v + p2) +
      saw (v + q1) * saw (v + q2) := by unfold gPair; ring

lemma gPair_intervalIntegrable (p1 q1 p2 q2 a b : ℝ) :
    IntervalIntegrable (gPair p1 q1 p2 q2) volume a b := by
  have e : gPair p1 q1 p2 q2 = fun v => saw (v + p1) * saw (v + p2) - saw (v + p1) * saw (v + q2) -
      saw (v + q1) * saw (v + p2) + saw (v + q1) * saw (v + q2) := funext (gPair_expand p1 q1 p2 q2)
  rw [e]
  exact (((saw_prod_intervalIntegrable _ _ a b).sub (saw_prod_intervalIntegrable _ _ a b)).sub
    (saw_prod_intervalIntegrable _ _ a b)).add (saw_prod_intervalIntegrable _ _ a b)

lemma gPair_periodic (p1 q1 p2 q2 : ℝ) : Function.Periodic (gPair p1 q1 p2 q2) 1 := by
  intro v
  have h : ∀ c, saw (v + 1 + c) = saw (v + c) := fun c => by
    rw [show v + 1 + c = (v + c) + ((1 : ℤ) : ℝ) by push_cast; ring, saw_add_int]
  simp only [gPair, h]

lemma gPair_integral (p1 q1 p2 q2 : ℝ) : ∫ v in (0 : ℝ)..1, gPair p1 q1 p2 q2 v =
    kap (p1 - p2) - kap (p1 - q2) - kap (q1 - p2) + kap (q1 - q2) := by
  simp_rw [gPair_expand]
  have i := fun p q => saw_prod_intervalIntegrable p q 0 1
  rw [intervalIntegral.integral_add (((i _ _).sub (i _ _)).sub (i _ _)) (i _ _),
    intervalIntegral.integral_sub ((i _ _).sub (i _ _)) (i _ _),
    intervalIntegral.integral_sub (i _ _) (i _ _), saw_corr, saw_corr, saw_corr, saw_corr]

/-- **Inner integral.** -/
theorem inner_x1 (R y1 a1 y2 a2 x2 : ℝ) (N0 : ℕ) (h1 : |y1 - x2| ≤ R) (h2 : |y2 - x2| ≤ R) :
    ∫ x1 in (-((N0 : ℝ) * L / 2))..((N0 : ℝ) * L / 2),
        rowErr R y1 a1 (x1, x2) * rowErr R y2 a2 (x1, x2) =
      (N0 : ℝ) * L * pairCorr R y1 y2 (a1 / L) (a2 / L) x2 := by
  have hL := L_pos
  set w1 := rowW R y1 x2; set w2 := rowW R y2 x2
  set p1 := w1 - a1 / L; set q1 := -w1 - a1 / L
  set p2 := w2 - a2 / L; set q2 := -w2 - a2 / L
  -- a.e. identification with `gPair (x₁/L)`
  set S1 := Set.range (fun k : ℤ => a1 + L * (w1 + k))
  set S2 := Set.range (fun k : ℤ => a2 + L * (w2 + k))
  have hS : (S1 ∪ S2).Countable := (Set.countable_range _).union (Set.countable_range _)
  have hae : ∀ᵐ x1 ∂(volume : Measure ℝ), x1 ∈ Set.uIoc (-((N0 : ℝ) * L / 2)) ((N0 : ℝ) * L / 2) →
      rowErr R y1 a1 (x1, x2) * rowErr R y2 a2 (x1, x2) = gPair p1 q1 p2 q2 (x1 / L) := by
    filter_upwards [hS.ae_notMem volume] with x1 hx1 _
    have hf : ∀ (a w : ℝ), x1 ∉ Set.range (fun k : ℤ => a + L * (w + k)) →
        Int.fract ((x1 - a) / L - w) ≠ 0 := by
      intro a w hn hz
      apply hn
      obtain ⟨k, hk⟩ : ∃ k : ℤ, (x1 - a) / L - w = k := ⟨⌊(x1 - a) / L - w⌋, by
        rw [← Int.self_sub_fract, hz, sub_zero]⟩
      refine ⟨k, ?_⟩
      show a + L * (w + k) = x1
      rw [← hk]; field_simp; ring
    have e1 := rowErr_eq_saw R y1 a1 (x1, x2) h1 (hf a1 w1 (fun h => hx1 (Or.inl h)))
    have e2 := rowErr_eq_saw R y2 a2 (x1, x2) h2 (hf a2 w2 (fun h => hx1 (Or.inr h)))
    simp only at e1 e2
    rw [e1, e2]
    unfold gPair
    have r : ∀ a w : ℝ, (x1 - a) / L + w = x1 / L + (w - a / L) := fun a w => by ring
    have r' : ∀ a w : ℝ, (x1 - a) / L - w = x1 / L + (-w - a / L) := fun a w => by ring
    rw [r, r', r, r']
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_comp_div (gPair p1 q1 p2 q2) (ne_of_gt hL)]
  have e3 : ((N0 : ℝ) * L / 2) / L = -((N0 : ℝ) / 2) + (N0 : ℤ) • (1 : ℝ) := by
    rw [zsmul_eq_mul]; push_cast; field_simp; ring
  have e4 : -((N0 : ℝ) * L / 2) / L = -((N0 : ℝ) / 2) := by field_simp
  rw [e3, e4, (gPair_periodic p1 q1 p2 q2).intervalIntegral_add_zsmul_eq (N0 : ℤ) _
      (gPair_intervalIntegrable p1 q1 p2 q2),
    (gPair_periodic p1 q1 p2 q2).intervalIntegral_add_eq (-((N0 : ℝ) / 2)) 0, zero_add,
    gPair_integral]
  -- identify with `pairCorr`
  unfold pairCorr
  have k1 : p1 - p2 = (sqc R y1 x2 + (-1) * sqc R y2 x2) / L + -(a1 / L - a2 / L) := by
    simp only [p1, p2, w1, w2, rowW]; ring
  have k2 : q1 - q2 = -((sqc R y1 x2 + (-1) * sqc R y2 x2) / L + (a1 / L - a2 / L)) := by
    simp only [q1, q2, w1, w2, rowW]; ring
  have k3 : p1 - q2 = (sqc R y1 x2 + 1 * sqc R y2 x2) / L + -(a1 / L - a2 / L) := by
    simp only [p1, q2, w1, w2, rowW]; ring
  have k4 : q1 - p2 = -((sqc R y1 x2 + 1 * sqc R y2 x2) / L + (a1 / L - a2 / L)) := by
    simp only [q1, p2, w1, w2, rowW]; ring
  rw [k1, k2, k3, k4, kap_neg, kap_neg]
  simp only [zsmul_eq_mul, Int.cast_natCast, smul_eq_mul]
  ring

/-- Outside the disk, a row error vanishes identically in `x₁`. -/
theorem inner_x1_out (R y1 a1 y2 a2 x2 : ℝ) (N0 : ℕ) (hR : 0 ≤ R)
    (h : R < |y1 - x2| ∨ R < |y2 - x2|) :
    ∫ x1 in (-((N0 : ℝ) * L / 2))..((N0 : ℝ) * L / 2),
        rowErr R y1 a1 (x1, x2) * rowErr R y2 a2 (x1, x2) = 0 := by
  rcases h with h | h
  · simp [rowErr_out R y1 a1 (_, x2) h hR]
  · simp [rowErr_out R y2 a2 (_, x2) h hR]

/-! ### Box integral of a product of two row errors -/

/-- Product of two row errors. -/
def errProd (R y1 a1 y2 a2 : ℝ) (x : Vec2) : ℝ := rowErr R y1 a1 x * rowErr R y2 a2 x

lemma errProd_measurable (R y1 a1 y2 a2 : ℝ) : Measurable (errProd R y1 a1 y2 a2) :=
  (rowErr_measurable R y1 a1).mul (rowErr_measurable R y2 a2)

lemma abs_errProd_le (R y1 a1 y2 a2 : ℝ) (x : Vec2) : |errProd R y1 a1 y2 a2 x| ≤ 1 := by
  unfold errProd; rw [abs_mul]
  have := abs_rowErr_le R y1 a1 x; have := abs_rowErr_le R y2 a2 x
  nlinarith [abs_nonneg (rowErr R y1 a1 x), abs_nonneg (rowErr R y2 a2 x)]

/-- The square box `[-M, M]²`. -/
def sqBox (M : ℝ) : Set Vec2 := Set.Icc (-M) M ×ˢ Set.Icc (-M) M

lemma integrableOn_bounded_box {f : Vec2 → ℝ} (M : ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : IntegrableOn f (sqBox M) := by
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC x))
  unfold sqBox
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

/-- Fubini with `x₂` outside. -/
lemma box_integral_swap (M : ℝ) (f : Vec2 → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    ∫ x in sqBox M, f x = ∫ x2 in Set.Icc (-M) M, ∫ x1 in Set.Icc (-M) M, f (x1, x2) := by
  have hint := integrableOn_bounded_box M (hf.comp measurable_swap) C (fun x => hC _)
  unfold sqBox at hint ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at hint ⊢
  rw [← setIntegral_prod_swap, setIntegral_prod (fun z : ℝ × ℝ => f z.swap) hint]
  rfl

lemma inDisk_iff (R y x2 : ℝ) : |y - x2| ≤ R ↔ x2 ∈ Set.Icc (y - R) (y + R) := by
  rw [abs_le, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- **Per-pair box integral.** With `M = N₀ L / 2`,
`∫_{[-M,M]²} rowErr₁ rowErr₂ = 2M ∫_{Icc lo hi} pairCorr`. -/
theorem errProd_box (R y1 a1 y2 a2 : ℝ) (N0 : ℕ) (hR : 0 ≤ R) :
    ∫ x in sqBox ((N0 : ℝ) * L / 2), errProd R y1 a1 y2 a2 x =
      (N0 : ℝ) * L * ∫ x2 in Set.Icc (max (-((N0 : ℝ) * L / 2)) (max (y1 - R) (y2 - R)))
          (min ((N0 : ℝ) * L / 2) (min (y1 + R) (y2 + R))), pairCorr R y1 y2 (a1 / L) (a2 / L) x2 := by
  set M := (N0 : ℝ) * L / 2
  have hM : 0 ≤ M := by have := L_pos; positivity
  rw [box_integral_swap M _ (errProd_measurable R y1 a1 y2 a2) 1 (abs_errProd_le R y1 a1 y2 a2)]
  set J := Set.Icc (max (y1 - R) (y2 - R)) (min (y1 + R) (y2 + R))
  have hinner : ∀ x2, ∫ x1 in Set.Icc (-M) M, errProd R y1 a1 y2 a2 (x1, x2) =
      J.indicator (fun x2 => (N0 : ℝ) * L * pairCorr R y1 y2 (a1 / L) (a2 / L) x2) x2 := by
    intro x2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    unfold errProd
    by_cases hJ : x2 ∈ J
    · rw [Set.indicator_of_mem hJ]
      have h1 : |y1 - x2| ≤ R := (inDisk_iff R y1 x2).mpr ⟨le_trans (le_max_left _ _) hJ.1,
        le_trans hJ.2 (min_le_left _ _)⟩
      have h2 : |y2 - x2| ≤ R := (inDisk_iff R y2 x2).mpr ⟨le_trans (le_max_right _ _) hJ.1,
        le_trans hJ.2 (min_le_right _ _)⟩
      exact inner_x1 R y1 a1 y2 a2 x2 N0 h1 h2
    · rw [Set.indicator_of_notMem hJ]
      apply inner_x1_out R y1 a1 y2 a2 x2 N0 hR
      by_contra hc; push_neg at hc
      apply hJ
      have h1 := (inDisk_iff R y1 x2).mp hc.1
      have h2 := (inDisk_iff R y2 x2).mp hc.2
      exact ⟨max_le h1.1 h2.1, le_min h1.2 h2.2⟩
  simp_rw [hinner]
  rw [setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc, MeasureTheory.integral_const_mul]

/-- Bounds on the per-pair box integral. -/
theorem errProd_box_bounds (R y1 a1 y2 a2 : ℝ) (N0 : ℕ) (hR : 0 < R) :
    let M := (N0 : ℝ) * L / 2
    (|∫ x in sqBox M, errProd R y1 a1 y2 a2 x| ≤ (N0 : ℝ) * L * (2 * R / 3)) ∧
    (y1 ≠ y2 → |∫ x in sqBox M, errProd R y1 a1 y2 a2 x| ≤
      (N0 : ℝ) * L * (R * L / (4 * |y1 - y2|) + Real.sqrt (R * L) / 2)) ∧
    (2 * R < |y1 - y2| → ∫ x in sqBox M, errProd R y1 a1 y2 a2 x = 0) ∧
    (M + R < |y1| → ∫ x in sqBox M, errProd R y1 a1 y2 a2 x = 0) := by
  intro M
  have hL := L_pos
  have hNL : 0 ≤ (N0 : ℝ) * L := by positivity
  rw [errProd_box R y1 a1 y2 a2 N0 hR.le]
  set lo := max (-M) (max (y1 - R) (y2 - R))
  set hi := min M (min (y1 + R) (y2 + R))
  have hempty : hi < lo → ∫ x2 in Set.Icc lo hi, pairCorr R y1 y2 (a1 / L) (a2 / L) x2 = 0 := by
    intro h; rw [Set.Icc_eq_empty (not_le.mpr h)]; simp
  have hint : lo ≤ hi → ∫ x2 in Set.Icc lo hi, pairCorr R y1 y2 (a1 / L) (a2 / L) x2 =
      ∫ x2 in lo..hi, pairCorr R y1 y2 (a1 / L) (a2 / L) x2 := by
    intro h; rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]
  have hin : lo ≤ hi → InDiskC R y1 y2 lo hi := by
    intro _ x hx
    refine ⟨(inDisk_iff R y1 x).mpr ⟨?_, ?_⟩, (inDisk_iff R y2 x).mpr ⟨?_, ?_⟩⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx.1
    · exact le_trans hx.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx.1
    · exact le_trans hx.2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have hlen : hi - lo ≤ 2 * R := by
    have : hi ≤ y1 + R := le_trans (min_le_right _ _) (min_le_left _ _)
    have : y1 - R ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge hi lo with h | h
    · rw [hempty h, mul_zero, abs_zero]; positivity
    · rw [hint h, abs_mul, abs_of_nonneg hNL]
      apply mul_le_mul_of_nonneg_left _ hNL
      exact le_trans (pairCorr_trivial h) (by linarith)
  · intro hne
    rcases lt_or_ge hi lo with h | h
    · rw [hempty h, mul_zero, abs_zero]
      have : 0 < |y1 - y2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      positivity
    · rw [hint h, abs_mul, abs_of_nonneg hNL]
      exact mul_le_mul_of_nonneg_left (pairCorr_bound hR h (hin h) hne) hNL
  · intro hfar
    rw [hempty, mul_zero]
    rcases le_total y1 y2 with h | h
    · rw [abs_of_nonpos (by linarith)] at hfar
      have : hi ≤ y1 + R := le_trans (min_le_right _ _) (min_le_left _ _)
      have : y2 - R ≤ lo := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    · rw [abs_of_nonneg (by linarith)] at hfar
      have : hi ≤ y2 + R := le_trans (min_le_right _ _) (min_le_right _ _)
      have : y1 - R ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
  · intro hfar
    rw [hempty, mul_zero]
    rcases le_total 0 y1 with h | h
    · rw [abs_of_nonneg h] at hfar
      have : hi ≤ M := min_le_left _ _
      have : y1 - R ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    · rw [abs_of_nonpos h] at hfar
      have : hi ≤ y1 + R := le_trans (min_le_right _ _) (min_le_left _ _)
      have : -M ≤ lo := le_max_left _ _
      linarith

end

end TorquatoStillinger
