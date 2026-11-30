module

public import TorquatoStillinger.Pisot.Horizontal
public import TorquatoStillinger.Pisot.VerticalMain

@[expose] public section


/-!
# Hyperuniformity criterion

`hyperuniform_of_vertHyp`: if the slab sequence `ω` satisfies `VertHyp ω λ` (bounded
`ψ_λ`-discrepancy, bounded height discrepancy, uniform Cesàro means of `W`), then
`Sigma7Packing ω` is hyperuniform:

  `boxSpatialVar ≤ 2 sup_y A(y)² + 2 · (mean square sawtooth error) ≤ 2 η² R² + 16000 R^{3/2}`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

lemma sum_Ico_int_eq_range' (f : ℤ → ℝ) (a : ℤ) (K : ℕ) :
    ∑ n ∈ Finset.Ico a (a + K), f n = ∑ i ∈ Finset.range K, f (a + i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : Finset.Ico a (a + ((K + 1 : ℕ) : ℤ)) = insert (a + K) (Finset.Ico a (a + K)) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Ico]; push_cast; omega
    rw [this, Finset.sum_insert (by simp)]; ring

lemma sqBox_real_volume (M : ℝ) (hM : 0 ≤ M) : (volume : Measure Vec2).real (sqBox M) = (2 * M) ^ 2 := by
  unfold sqBox Measure.real
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith)]
  ring

lemma Eerr_sq_integrableOn (ω : ℤ → Bool) (R : ℝ) (B : ℕ) (M : ℝ) :
    IntegrableOn (fun x => Eerr ω R B x ^ 2) (sqBox M) := by
  have : (fun x => Eerr ω R B x ^ 2) = fun x => ∑ r ∈ rowsIn ω B, ∑ r' ∈ rowsIn ω B,
      errProd R (rY ω r) (rA ω r) (rY ω r') (rA ω r') x := funext (Eerr_sq ω R B)
  rw [this]
  exact integrable_finsetSum _ (fun r _ => integrable_finsetSum _ (fun r' _ => errProd_integrableOn _ _ _ _ _ M))

/-- The vertical block sum equals row chords minus the mean. -/
lemma epsBlk_sum_eq (ω : ℤ → Bool) (lam R y : ℝ) (hR : 0 ≤ R) (B : ℕ)
    (h1 : blockBaseY ω (-(B : ℤ)) ≤ y - R) (h2 : y + R ≤ blockBaseY ω B) :
    ∑ i ∈ range (2 * B), epsBlk ω lam R y (-(B : ℤ) + i) =
      ∑ n ∈ Finset.Ico (-(B : ℤ)) B, rowChord ω R y n - lam * ∫ t in (-R)..R, chordLen R t := by
  have hcont : Continuous (fun t => chordLen R (t - y)) := (continuous_chordLen R).comp (by fun_prop)
  have hIco : Finset.Ico (-(B : ℤ)) B = Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B : ℕ) : ℤ)) := by
    congr 1; push_cast; ring
  rw [hIco, sum_Ico_int_eq_range']
  unfold epsBlk
  rw [sum_sub_distrib, ← mul_sum]
  congr 2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => blockBaseY ω (-(B : ℤ) + i))
    (f := fun t => chordLen R (t - y)) (μ := volume) (n := 2 * B) (fun k _ => hcont.intervalIntegrable _ _)
  have e1 : ∀ i : ℕ, blockBaseY ω (-(B : ℤ) + ↑i + 1) = blockBaseY ω (-(B : ℤ) + ↑(i + 1)) := by
    intro i; congr 1; push_cast; ring
  simp only [e1]
  rw [hsum]
  simp only [Nat.cast_zero, add_zero]
  rw [show -(B : ℤ) + ((2 * B : ℕ) : ℤ) = B by push_cast; ring]
  exact integral_cover R y _ _ hR h1 h2

set_option maxHeartbeats 1000000 in
/-- **Hyperuniformity criterion.** -/
theorem hyperuniform_of_vertHyp (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (H : VertHyp ω lam) :
    IsHyperuniformDeterministic (Sigma7Packing ω) := by
  refine ⟨fun R => lam * ∫ t in (-R)..R, chordLen R t, ?_⟩
  intro ε hε
  set η : ℝ := min (1 / 2) (ε / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨R1, hR1pos, hR1⟩ := vertical_oR ω lam hlam H η hη
  refine ⟨max (max R1 1) ((32000 / ε) ^ 2), fun R hR M₀ => ?_⟩
  have hRR1 : R1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR1' : 1 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRe : (32000 / ε) ^ 2 ≤ R := le_trans (le_max_right _ _) hR
  have hR0 : 0 < R := by linarith
  have hL := L_pos
  have hAp := hA_pos
  -- choose `M = N₀ L / 2 ≥ max M₀ R`
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * max M₀ R / L)
  set M : ℝ := (N0 : ℝ) * L / 2
  have hMge : max M₀ R ≤ M := by
    rw [div_lt_iff₀ hL] at hN0; simp only [M]; linarith
  have hMR : R ≤ M := le_trans (le_max_right _ _) hMge
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M, le_trans (le_max_left _ _) hMge, ?_⟩
  -- block range
  obtain ⟨B0, hB0⟩ := ballCount_eq_rows ω M R hM0 hR0.le
  obtain ⟨B1, hB1⟩ := exists_nat_gt ((M + R) / hA)
  set B := max B0 B1
  have hBB0 : B0 ≤ B := le_max_left _ _
  have hBM : M + R ≤ (B : ℝ) * hA := by
    have : (B1 : ℝ) ≤ B := by exact_mod_cast le_max_right B0 B1
    rw [div_lt_iff₀ hAp] at hB1; nlinarith
  have hYB : M + R ≤ blockBaseY ω B := by
    have := blockBaseY_add_nat_ge ω 0 B
    simp only [zero_add, blockBaseY_zero, sub_zero] at this; linarith
  have hYmB : blockBaseY ω (-(B : ℤ)) ≤ -(M + R) := by
    have := blockBaseY_add_nat_ge ω (-(B : ℤ)) B
    simp only [neg_add_cancel, blockBaseY_zero, zero_sub] at this; linarith
  -- pointwise decomposition on the box
  set μ := lam * ∫ t in (-R)..R, chordLen R t
  set Aofy : ℝ → ℝ := fun y => ∑ i ∈ range (2 * B), epsBlk ω lam R y (-(B : ℤ) + i)
  have hdecomp : ∀ x ∈ sqBox M, (ballCount (Sigma7Packing ω) x R : ℝ) - μ = Aofy x.2 + Eerr ω R B x := by
    intro x hx
    have hx1 : |x.1| ≤ M := abs_le.mpr ⟨hx.1.1, hx.1.2⟩
    have hx2 : |x.2| ≤ M := abs_le.mpr ⟨hx.2.1, hx.2.2⟩
    rw [hB0 B hBB0 x hx1 hx2]
    have hrows : ∑ r ∈ rowsIn ω B, chordLen R (rY ω r - x.2) =
        ∑ n ∈ Finset.Ico (-(B : ℤ)) B, rowChord ω R x.2 n := by
      rw [sum_rowsIn]; rfl
    simp only [Aofy]
    rw [epsBlk_sum_eq ω lam R x.2 hR0.le B (by linarith [hx.2.1]) (by linarith [hx.2.2]), ← hrows]
    unfold Eerr rowErr
    rw [sum_sub_distrib]; ring
  have hAbound : ∀ x ∈ sqBox M, |Aofy x.2| ≤ η * R := by
    intro x hx
    exact hR1 R hRR1 x.2 (-(B : ℤ)) (2 * B) (by linarith [hx.2.1])
      (by rw [show -(B : ℤ) + ((2 * B : ℕ) : ℤ) = B by push_cast; ring]; linarith [hx.2.2])
  -- integrate
  have hbox_meas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hint_g : IntegrableOn (fun x => 2 * (η * R) ^ 2 + 2 * Eerr ω R B x ^ 2) (sqBox M) := by
    refine (integrableOn_const ?_).add ((Eerr_sq_integrableOn ω R B M).const_mul 2)
    unfold sqBox
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hmono : ∫ x in sqBox M, ((ballCount (Sigma7Packing ω) x R : ℝ) - μ) ^ 2 ≤
      ∫ x in sqBox M, (2 * (η * R) ^ 2 + 2 * Eerr ω R B x ^ 2) := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => sq_nonneg _)) hint_g
    filter_upwards [ae_restrict_mem hbox_meas] with x hx
    rw [hdecomp x hx]
    have := hAbound x hx
    have h2 : Aofy x.2 ^ 2 ≤ (η * R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    nlinarith [sq_nonneg (Aofy x.2 - Eerr ω R B x)]
  rw [integral_add (integrableOn_const (by
      unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)))
    ((Eerr_sq_integrableOn ω R B M).const_mul 2), setIntegral_const, sqBox_real_volume M hM0,
    integral_const_mul] at hmono
  have hhor := horizontal_bound ω R hR1' N0 hMR B
  unfold boxSpatialVar
  have hM2 : 0 < (2 * M) ^ 2 := by
    have : 0 < M := by linarith
    positivity
  have hsq : (1 / (2 * M) ^ 2) * ∫ x in sqBox M, ((ballCount (Sigma7Packing ω) x R : ℝ) - μ) ^ 2 ≤
      2 * (η * R) ^ 2 + 2 * (8000 * (R * Real.sqrt R)) := by
    have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 2)
    rw [smul_eq_mul] at this
    calc _ ≤ 1 / (2 * M) ^ 2 * ((2 * M) ^ 2 * (2 * (η * R) ^ 2) +
          2 * ∫ x in sqBox M, Eerr ω R B x ^ 2) := this
      _ = 2 * (η * R) ^ 2 + 2 * ((1 / (2 * M) ^ 2) * ∫ x in sqBox M, Eerr ω R B x ^ 2) := by
          rw [mul_add, ← mul_assoc, one_div_mul_cancel (ne_of_gt hM2), one_mul]; ring
      _ ≤ _ := by linarith
  -- final arithmetic
  have hsR : 32000 / ε ≤ Real.sqrt R := by
    rw [show 32000 / ε = Real.sqrt ((32000 / ε) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hRe
  have hsR2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0.le
  have h1 : 2 * (η * R) ^ 2 ≤ ε / 4 * R ^ 2 := by
    have : η ^ 2 ≤ ε / 8 := by nlinarith
    nlinarith
  have h2 : 2 * (8000 * (R * Real.sqrt R)) ≤ ε / 2 * R ^ 2 := by
    have hs0 : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
    have : 16000 * Real.sqrt R ≤ ε / 2 * R := by
      have := mul_le_mul_of_nonneg_left hsR (by positivity : (0 : ℝ) ≤ ε / 2 * Real.sqrt R)
      rw [show ε / 2 * Real.sqrt R * (32000 / ε) = 16000 * Real.sqrt R by field_simp; ring] at this
      nlinarith
    nlinarith
  show (1 / (2 * M) ^ 2) * ∫ x in sqBox M, ((ballCount (Sigma7Packing ω) x R : ℝ) - μ) ^ 2 ≤ ε * R ^ 2
  nlinarith

end

end TorquatoStillinger
