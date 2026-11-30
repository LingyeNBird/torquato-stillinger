module

public import TorquatoStillinger.Pisot.HorizInt

@[expose] public section


/-!
# Horizontal part: the sawtooth error has mean square `O(R^{3/2})` for every slab sequence

`Eerr ω R B x = Σ_{rows r} rowErr_r(x)` (rows of blocks in `[-B, B)`). For `M = N₀ L / 2 ≥ R ≥ 1`,

  `(1/(2M)²) ∫_{[-M,M]²} Eerr² ≤ 8000 R^{3/2}`,

uniformly in `ω` and `B`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set

/-- Horizontal (sawtooth) error of the disk count. -/
def Eerr (ω : ℤ → Bool) (R : ℝ) (B : ℕ) (x : Vec2) : ℝ :=
  ∑ r ∈ rowsIn ω B, rowErr R (rY ω r) (rA ω r) x

lemma Eerr_sq (ω : ℤ → Bool) (R : ℝ) (B : ℕ) (x : Vec2) :
    Eerr ω R B x ^ 2 = ∑ r ∈ rowsIn ω B, ∑ r' ∈ rowsIn ω B,
      errProd R (rY ω r) (rA ω r) (rY ω r') (rA ω r') x := by
  unfold Eerr errProd; rw [sq, Finset.sum_mul_sum]

lemma errProd_integrableOn (R y1 a1 y2 a2 M : ℝ) : IntegrableOn (errProd R y1 a1 y2 a2) (sqBox M) :=
  integrableOn_bounded_box M (errProd_measurable R y1 a1 y2 a2) 1 (abs_errProd_le R y1 a1 y2 a2)

lemma sqrt_L_lt : Real.sqrt L < 163 / 100 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have : L < 26458 / 10000 := by
    unfold L s7; rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma L_lt : L < 265 / 100 := by
  unfold L s7; rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Pointwise pair bound with indicator-type splitting at `√R` and `2R`. -/
lemma pair_split_bound (R y1 a1 y2 a2 : ℝ) (N0 : ℕ) (hR : 1 ≤ R) :
    |∫ x in sqBox ((N0 : ℝ) * L / 2), errProd R y1 a1 y2 a2 x| ≤
      (N0 : ℝ) * L * ((if |y2 - y1| ≤ Real.sqrt R then 2 * R / 3 else 0) +
        (if |y2 - y1| ≤ 2 * R then Real.sqrt R * L / 4 + Real.sqrt R * Real.sqrt L / 2 else 0)) := by
  have hR0 : 0 < R := by linarith
  have hL := L_pos
  have hNL : 0 ≤ (N0 : ℝ) * L := by positivity
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR0
  have hsR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
  obtain ⟨b1, b2, b3, _⟩ := errProd_box_bounds R y1 a1 y2 a2 N0 hR0
  have hc1 : 0 ≤ Real.sqrt R * L / 4 + Real.sqrt R * Real.sqrt L / 2 := by positivity
  have hsym : |y2 - y1| = |y1 - y2| := abs_sub_comm _ _
  rcases lt_or_ge (2 * R) |y2 - y1| with hfar | hnear
  · rw [hsym] at hfar; rw [b3 hfar, abs_zero]
    apply mul_nonneg hNL
    split_ifs <;> positivity
  rw [if_pos hnear]
  rcases le_or_gt |y2 - y1| (Real.sqrt R) with hclose | hmid
  · rw [if_pos hclose]
    refine le_trans b1 (mul_le_mul_of_nonneg_left (by linarith) hNL)
  · rw [if_neg (not_le.mpr hmid), zero_add]
    have hne : y1 ≠ y2 := by
      intro h; rw [h, sub_self, abs_zero] at hmid; linarith
    refine le_trans (b2 hne) (mul_le_mul_of_nonneg_left ?_ hNL)
    rw [hsym] at hmid
    have h1 : R * L / (4 * |y1 - y2|) ≤ Real.sqrt R * L / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : R * L * 4 = Real.sqrt R * L * (4 * Real.sqrt R) := by linear_combination (-4 * L) * hsR
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : Real.sqrt (R * L) / 2 = Real.sqrt R * Real.sqrt L / 2 := by
      rw [Real.sqrt_mul hR0.le]
    linarith

/-- Sum of an indicator constant over rows near a height. -/
lemma sum_ite_rows (ω : ℤ → Bool) (B : ℕ) (c D v : ℝ) (hD : 0 ≤ D) (hv : 0 ≤ v) :
    ∑ r' ∈ rowsIn ω B, (if |rY ω r' - c| ≤ D then v else 0) ≤ 18 * (2 * D / hA + 3) * v := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (rows_near_card ω B c D hD) hv

/-- Row-sum bound `Σ_{r'} (pair bound) ≤ 200 R^{3/2}`. -/
lemma row_sum_bound (ω : ℤ → Bool) (B : ℕ) (R c : ℝ) (hR : 1 ≤ R) :
    ∑ r' ∈ rowsIn ω B, ((if |rY ω r' - c| ≤ Real.sqrt R then 2 * R / 3 else 0) +
        (if |rY ω r' - c| ≤ 2 * R then Real.sqrt R * L / 4 + Real.sqrt R * Real.sqrt L / 2 else 0)) ≤
      200 * (R * Real.sqrt R) := by
  have hR0 : 0 < R := by linarith
  have hs1 : 1 ≤ Real.sqrt R := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR
  have hsR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
  have hL := L_pos
  have hL2 := L_lt
  have hsL := sqrt_L_lt
  have hsL0 := Real.sqrt_nonneg L
  have hAg := hA_gt
  rw [Finset.sum_add_distrib]
  have t1 := sum_ite_rows ω B c (Real.sqrt R) (2 * R / 3) (by positivity) (by positivity)
  have t2 := sum_ite_rows ω B c (2 * R) (Real.sqrt R * L / 4 + Real.sqrt R * Real.sqrt L / 2)
    (by positivity) (by positivity)
  set s := Real.sqrt R
  have hA0 : 0 < hA := hA_pos
  -- `1/hA < 1/4`
  have hinv : 2 * s / hA ≤ s / 2 := by rw [div_le_div_iff₀ hA0 (by norm_num)]; nlinarith
  have hinv2 : 2 * (2 * R) / hA ≤ R := by rw [div_le_iff₀ hA0]; nlinarith
  have k1 : 18 * (2 * s / hA + 3) * (2 * R / 3) ≤ 18 * (s / 2 + 3 * s) * (2 * R / 3) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
  have k2 : 18 * (2 * (2 * R) / hA + 3) * (s * L / 4 + s * Real.sqrt L / 2) ≤
      18 * (R + 3 * R) * (s * (265 / 100) / 4 + s * (163 / 100) / 2) := by
    apply mul_le_mul (by nlinarith) _ (by positivity) (by positivity)
    have : s * L ≤ s * (265 / 100) := by nlinarith
    have : s * Real.sqrt L ≤ s * (163 / 100) := by nlinarith
    linarith
  have hRs : R * s = s ^ 3 := by rw [← hsR]; ring
  nlinarith [hRs]

/-- **Horizontal bound.** -/
theorem horizontal_bound (ω : ℤ → Bool) (R : ℝ) (hR : 1 ≤ R) (N0 : ℕ)
    (hM : R ≤ (N0 : ℝ) * L / 2) (B : ℕ) :
    (1 / (2 * ((N0 : ℝ) * L / 2)) ^ 2) * ∫ x in sqBox ((N0 : ℝ) * L / 2), Eerr ω R B x ^ 2 ≤
      8000 * (R * Real.sqrt R) := by
  set M := (N0 : ℝ) * L / 2
  have hR0 : 0 < R := by linarith
  have hM0 : 0 < M := by linarith
  have hL := L_pos
  have hNL : (N0 : ℝ) * L = 2 * M := by simp only [M]; ring
  have hs0 : 0 ≤ R * Real.sqrt R := by positivity
  -- expand the square and exchange sum and integral
  have hexp : ∫ x in sqBox M, Eerr ω R B x ^ 2 =
      ∑ r ∈ rowsIn ω B, ∑ r' ∈ rowsIn ω B,
        ∫ x in sqBox M, errProd R (rY ω r) (rA ω r) (rY ω r') (rA ω r') x := by
    simp_rw [Eerr_sq]
    rw [MeasureTheory.integral_finsetSum _ (fun r _ => integrable_finsetSum _
      (fun r' _ => errProd_integrableOn _ _ _ _ _ M))]
    apply Finset.sum_congr rfl; intro r _
    rw [MeasureTheory.integral_finsetSum _ (fun r' _ => errProd_integrableOn _ _ _ _ _ M)]
  -- per-row bound
  have hrow : ∀ r ∈ rowsIn ω B, ∑ r' ∈ rowsIn ω B,
      |∫ x in sqBox M, errProd R (rY ω r) (rA ω r) (rY ω r') (rA ω r') x| ≤
        (if |rY ω r - 0| ≤ M + R then 2 * M * (200 * (R * Real.sqrt R)) else 0) := by
    intro r _
    split_ifs with hnear
    · calc _ ≤ ∑ r' ∈ rowsIn ω B, (N0 : ℝ) * L *
            ((if |rY ω r' - rY ω r| ≤ Real.sqrt R then 2 * R / 3 else 0) +
              (if |rY ω r' - rY ω r| ≤ 2 * R then
                Real.sqrt R * L / 4 + Real.sqrt R * Real.sqrt L / 2 else 0)) :=
            Finset.sum_le_sum (fun r' _ => pair_split_bound R _ _ _ _ N0 hR)
        _ = (N0 : ℝ) * L * ∑ r' ∈ rowsIn ω B,
            ((if |rY ω r' - rY ω r| ≤ Real.sqrt R then 2 * R / 3 else 0) +
              (if |rY ω r' - rY ω r| ≤ 2 * R then
                Real.sqrt R * L / 4 + Real.sqrt R * Real.sqrt L / 2 else 0)) := by
            rw [Finset.mul_sum]
        _ ≤ _ := by
            rw [hNL]
            exact mul_le_mul_of_nonneg_left (row_sum_bound ω B R (rY ω r) hR) (by positivity)
    · apply le_of_eq
      apply Finset.sum_eq_zero; intro r' _
      rw [sub_zero] at hnear; push_neg at hnear
      have := (errProd_box_bounds R (rY ω r) (rA ω r) (rY ω r') (rA ω r') N0 hR0).2.2.2 hnear
      rw [this, abs_zero]
  have htot : |∫ x in sqBox M, Eerr ω R B x ^ 2| ≤
      18 * (2 * (M + R) / hA + 3) * (2 * M * (200 * (R * Real.sqrt R))) := by
    rw [hexp]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun r hr => le_trans (Finset.abs_sum_le_sum_abs _ _) (hrow r hr))) ?_
    exact sum_ite_rows ω B 0 (M + R) _ (by linarith) (by positivity)
  have hint_nonneg : 0 ≤ ∫ x in sqBox M, Eerr ω R B x ^ 2 :=
    integral_nonneg (fun x => sq_nonneg _)
  rw [abs_of_nonneg hint_nonneg] at htot
  have hAg := hA_gt
  have hA0 := hA_pos
  have hcoef : 18 * (2 * (M + R) / hA + 3) ≤ 18 * (M + 3 * M) := by
    have : 2 * (M + R) / hA ≤ M := by rw [div_le_iff₀ hA0]; nlinarith
    have : (3 : ℝ) ≤ 3 * M := by nlinarith
    linarith
  calc (1 / (2 * M) ^ 2) * ∫ x in sqBox M, Eerr ω R B x ^ 2
      ≤ (1 / (2 * M) ^ 2) * (18 * (M + 3 * M) * (2 * M * (200 * (R * Real.sqrt R)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine le_trans htot (mul_le_mul_of_nonneg_right hcoef (by positivity))
    _ = 7200 * (R * Real.sqrt R) := by field_simp; ring
    _ ≤ 8000 * (R * Real.sqrt R) := by nlinarith

end

end TorquatoStillinger
