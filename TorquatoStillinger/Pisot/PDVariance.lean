module

public import TorquatoStillinger.Pisot.PDBound
public import TorquatoStillinger.Pisot.Criterion

@[expose] public section


/-!
# Variance lower bounds from vertical chord sums

General tools:
* `rowChord_zero_of_far`: blocks away from the window contribute nothing;
* `box_decomp`: on the box, `ballCount = Ag(x₂) + Eerr(x)` with `Ag = Σ_blocks rowChord`;
* `horizontal_bound_general`: the sawtooth part is `O(R^{3/2})` on every box `[-M, M]²`, `M ≥ max R L`;
* `var_lower`: `boxSpatialVar ≥ (1/(4M)) ∫_{-M}^{M} (Ag - μ)² - 32000 R^{3/2}`;
* `sum_ordered_intervals_le`: integrals over ordered disjoint subintervals of a nonnegative function.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

lemma rowChord_zero_of_far (ω : ℤ → Bool) (R y : ℝ) (n : ℤ) (hR : 0 ≤ R)
    (h : blockBaseY ω (n + 1) ≤ y - R ∨ y + R ≤ blockBaseY ω n) : rowChord ω R y n = 0 := by
  unfold rowChord
  apply sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
  have hU := rowY_in_block ω n false k hk
  have hD := rowY_in_block ω n true k hk
  have z : ∀ t, blockBaseY ω n ≤ t → t < blockBaseY ω (n + 1) → chordLen R (t - y) = 0 := by
    intro t h1 h2
    apply chordLen_eq_zero_of_abs_ge hR
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  rw [z _ hU.1 hU.2, z _ hD.1 hD.2, add_zero]

/-- Vertical chord sum over the blocks `[-B, B)`. -/
def Ag (ω : ℤ → Bool) (R : ℝ) (B : ℕ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Ico (-(B : ℤ)) B, rowChord ω R y n

lemma Ag_continuous (ω : ℤ → Bool) (R : ℝ) (B : ℕ) : Continuous (Ag ω R B) := by
  unfold Ag rowChord
  apply continuous_finsetSum; intro n _
  apply continuous_finsetSum; intro k _
  exact ((continuous_chordLen R).comp (by fun_prop)).add ((continuous_chordLen R).comp (by fun_prop))

lemma abs_Ag_le (ω : ℤ → Bool) (R : ℝ) (hR : 0 ≤ R) (B : ℕ) (y : ℝ) :
    |Ag ω R B y| ≤ (2 * B) * (18 * (2 / L * R)) := by
  have hL := L_pos
  have hc : ∀ t, chordLen R t ≤ 2 / L * R := by
    intro t; have := chordLen_le_zero_val R t; rw [chordLen_zero R hR] at this
    have e : 2 * R / L = 2 / L * R := by ring
    linarith
  unfold Ag
  calc _ ≤ ∑ n ∈ Finset.Ico (-(B : ℤ)) B, |rowChord ω R y n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ico (-(B : ℤ)) B, 18 * (2 / L * R) := by
        apply sum_le_sum; intro n _
        unfold rowChord
        rw [abs_of_nonneg (sum_nonneg fun k _ => add_nonneg (chordLen_nonneg _ _) (chordLen_nonneg _ _))]
        calc _ ≤ ∑ _k ∈ range (blockH (ω n)), 2 * (2 / L * R) :=
              sum_le_sum (fun k _ => by linarith [hc (rowY ω n false k - y), hc (rowY ω n true k - y)])
          _ = (blockH (ω n) : ℝ) * (2 * (2 / L * R)) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ ≤ 18 * (2 / L * R) := by
              have := blockH_le_nine_real (ω n)
              have h0 : 0 ≤ 2 / L * R := by positivity
              nlinarith
    _ = _ := by
        rw [sum_const, Int.card_Ico, nsmul_eq_mul]
        rw [show ((B : ℤ) - -(B : ℤ)).toNat = 2 * B by omega]; push_cast; ring

lemma box_decomp (ω : ℤ → Bool) (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ B0 : ℕ, ∀ B : ℕ, B0 ≤ B → ∀ x ∈ sqBox M,
      (ballCount (Sigma7Packing ω) x R : ℝ) = Ag ω R B x.2 + Eerr ω R B x := by
  obtain ⟨B0, hB0⟩ := ballCount_eq_rows ω M R hM hR
  refine ⟨B0, fun B hB x hx => ?_⟩
  have hx1 : |x.1| ≤ M := abs_le.mpr ⟨hx.1.1, hx.1.2⟩
  have hx2 : |x.2| ≤ M := abs_le.mpr ⟨hx.2.1, hx.2.2⟩
  rw [hB0 B hB x hx1 hx2]
  have hrows : ∑ r ∈ rowsIn ω B, chordLen R (rY ω r - x.2) = Ag ω R B x.2 := by
    rw [sum_rowsIn]; rfl
  rw [← hrows]
  unfold Eerr rowErr
  rw [sum_sub_distrib]; ring

/-- The horizontal bound on an arbitrary box. -/
theorem horizontal_bound_general (ω : ℤ → Bool) (R : ℝ) (hR : 1 ≤ R) (M : ℝ) (hM : max R L ≤ M)
    (B : ℕ) : (1 / (2 * M) ^ 2) * ∫ x in sqBox M, Eerr ω R B x ^ 2 ≤ 32000 * (R * Real.sqrt R) := by
  have hL := L_pos
  have hRM : R ≤ M := le_trans (le_max_left _ _) hM
  have hLM : L ≤ M := le_trans (le_max_right _ _) hM
  have hM0 : 0 < M := by linarith
  set N0 := ⌈2 * M / L⌉₊
  set M' : ℝ := (N0 : ℝ) * L / 2
  have h1 : 2 * M / L ≤ N0 := Nat.le_ceil _
  have h2 : (N0 : ℝ) < 2 * M / L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM'1 : M ≤ M' := by
    have := (div_le_iff₀ hL).mp h1; simp only [M']; linarith
  have hM'2 : M' ≤ 2 * M := by
    have : (N0 : ℝ) * L < (2 * M / L + 1) * L := mul_lt_mul_of_pos_right h2 hL
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hL)] at this
    simp only [M']; linarith
  have hhor := horizontal_bound ω R hR N0 (by simp only [M'] at hM'1 ⊢; linarith) B
  have hsub : sqBox M ⊆ sqBox M' := by
    unfold sqBox; exact prod_mono (Icc_subset_Icc (by linarith) hM'1) (Icc_subset_Icc (by linarith) hM'1)
  have hmono : ∫ x in sqBox M, Eerr ω R B x ^ 2 ≤ ∫ x in sqBox M', Eerr ω R B x ^ 2 :=
    setIntegral_mono_set (Eerr_sq_integrableOn ω R B M') (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hpos : 0 ≤ ∫ x in sqBox M', Eerr ω R B x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hs : 0 ≤ R * Real.sqrt R := by positivity
  have hM'pos : 0 < M' := by linarith
  have key : ∫ x in sqBox M', Eerr ω R B x ^ 2 ≤ (2 * M') ^ 2 * (8000 * (R * Real.sqrt R)) := by
    have := hhor
    rw [show (N0 : ℝ) * L / 2 = M' from rfl] at this
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)] at this
    linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc _ ≤ (2 * M') ^ 2 * (8000 * (R * Real.sqrt R)) := le_trans hmono key
    _ ≤ (4 * M) ^ 2 * (8000 * (R * Real.sqrt R)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = _ := by ring

/-- **Variance lower bound from the vertical part.** -/
theorem var_lower (ω : ℤ → Bool) (R μ M : ℝ) (hR : 1 ≤ R) (hM : max R L ≤ M) (B : ℕ)
    (hdec : ∀ x ∈ sqBox M, (ballCount (Sigma7Packing ω) x R : ℝ) = Ag ω R B x.2 + Eerr ω R B x) :
    (1 / (4 * M)) * (∫ y in (-M)..M, (Ag ω R B y - μ) ^ 2) - 32000 * (R * Real.sqrt R) ≤
      boxSpatialVar (Sigma7Packing ω) M R μ := by
  have hL := L_pos
  have hRM : R ≤ M := le_trans (le_max_left _ _) hM
  have hM0 : 0 < M := by linarith
  have hbox_meas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  set f : Vec2 → ℝ := fun x => ((ballCount (Sigma7Packing ω) x R : ℝ) - μ) ^ 2
  set g : Vec2 → ℝ := fun x => (Ag ω R B x.2 - μ) ^ 2 / 2 - Eerr ω R B x ^ 2
  have hfi : IntegrableOn f (sqBox M) := integrableOn_ballCount_sub_sq ω M R μ hM0.le (by linarith)
  have hAc : Continuous fun x : Vec2 => (Ag ω R B x.2 - μ) ^ 2 :=
    ((Ag_continuous ω R B).comp continuous_snd |>.sub continuous_const).pow 2
  have hAi : IntegrableOn (fun x : Vec2 => (Ag ω R B x.2 - μ) ^ 2) (sqBox M) :=
    hAc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hgi : IntegrableOn g (sqBox M) := (hAi.div_const 2).sub (Eerr_sq_integrableOn ω R B M)
  have hfg : ∫ x in sqBox M, g x ≤ ∫ x in sqBox M, f x := by
    apply setIntegral_mono_on hgi hfi hbox_meas
    intro x hx
    simp only [f, g]
    rw [hdec x hx]
    nlinarith [sq_nonneg (Ag ω R B x.2 - μ + 2 * Eerr ω R B x)]
  -- the vertical part as a one-dimensional integral
  have hCbound : ∀ x : Vec2, |(Ag ω R B x.2 - μ) ^ 2| ≤ ((2 * B) * (18 * (2 / L * R)) + |μ|) ^ 2 := by
    intro x
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have := abs_Ag_le ω R (by linarith) B x.2
    have := abs_sub (Ag ω R B x.2) μ
    linarith
  have hvert : ∫ x in sqBox M, (Ag ω R B x.2 - μ) ^ 2 = (2 * M) * ∫ y in (-M)..M, (Ag ω R B y - μ) ^ 2 := by
    rw [box_integral_swap M _ (hAc.measurable) _ hCbound]
    simp only
    have : ∀ y : ℝ, ∫ _x1 in Set.Icc (-M) M, (Ag ω R B y - μ) ^ 2 = (2 * M) * (Ag ω R B y - μ) ^ 2 := by
      intro y
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    simp_rw [this]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hgval : ∫ x in sqBox M, g x =
      (∫ x in sqBox M, (Ag ω R B x.2 - μ) ^ 2) / 2 - ∫ x in sqBox M, Eerr ω R B x ^ 2 := by
    simp only [g]
    rw [integral_sub (hAi.div_const 2) (Eerr_sq_integrableOn ω R B M), integral_div]
  have hhor := horizontal_bound_general ω R hR M hM B
  unfold boxSpatialVar
  have hM2 : 0 < (2 * M) ^ 2 := by positivity
  have hfg' := mul_le_mul_of_nonneg_left hfg (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 2)
  rw [hgval, hvert] at hfg'
  have : 1 / (2 * M) ^ 2 * ((2 * M) * (∫ y in (-M)..M, (Ag ω R B y - μ) ^ 2) / 2 -
      ∫ x in sqBox M, Eerr ω R B x ^ 2) =
      (1 / (4 * M)) * (∫ y in (-M)..M, (Ag ω R B y - μ) ^ 2) -
        (1 / (2 * M) ^ 2) * ∫ x in sqBox M, Eerr ω R B x ^ 2 := by
    field_simp; ring
  rw [this] at hfg'
  show _ ≤ 1 / (2 * M) ^ 2 * ∫ x in Set.Icc (-M) M ×ˢ Set.Icc (-M) M, f x
  have e : ∫ x in Set.Icc (-M) M ×ˢ Set.Icc (-M) M, f x = ∫ x in sqBox M, f x := rfl
  rw [e]
  linarith

/-- Integrals of a nonnegative function over ordered disjoint subintervals. -/
lemma sum_ordered_intervals_le (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x)
    (a b : ℝ) (s t : ℕ → ℝ) (m : ℕ) (hst : ∀ i < m, s i ≤ t i)
    (hord : ∀ i, i + 1 < m → t i ≤ s (i + 1)) (ha : 0 < m → a ≤ s 0) (hb : 0 < m → t (m - 1) ≤ b)
    (hab : a ≤ b) : ∑ i ∈ range m, ∫ x in (s i)..(t i), f x ≤ ∫ x in a..b, f x := by
  have hint : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => hf.intervalIntegrable u v
  have hnn : ∀ u v : ℝ, u ≤ v → 0 ≤ ∫ x in u..v, f x :=
    fun u v huv => intervalIntegral.integral_nonneg huv (fun x _ => hf0 x)
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp; exact hnn a b hab
  -- `Σ_{i ≤ k} ∫ ≤ ∫_a^{t k}`
  have key : ∀ k, k < m → ∑ i ∈ range (k + 1), ∫ x in (s i)..(t i), f x ≤ ∫ x in a..(t k), f x := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [sum_range_one, ← intervalIntegral.integral_add_adjacent_intervals (hint a (s 0)) (hint (s 0) (t 0))]
      linarith [hnn a (s 0) (ha hpos)]
    | succ k ih =>
      intro hk
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := hord k (by omega)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (t k)) (hint (t k) (t (k + 1))),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (t k) (s (k + 1))) (hint (s (k + 1)) (t (k + 1)))]
      linarith [hnn (t k) (s (k + 1)) h2]
  have := key (m - 1) (by omega)
  rw [show m - 1 + 1 = m by omega] at this
  have hlast : a ≤ t (m - 1) := by
    have := ha hpos; have := hst 0 hpos
    -- `t (m-1) ≥ s 0`: monotone chain
    have chain : ∀ k, k < m → s 0 ≤ t k := by
      intro k; induction k with
      | zero => intro h; exact hst 0 h
      | succ k ih => intro h; linarith [ih (by omega), hord k (by omega), hst (k + 1) h]
    linarith [chain (m - 1) (by omega)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (t (m - 1))) (hint (t (m - 1)) b)]
  linarith [hnn (t (m - 1)) b (hb hpos)]

lemma sum_range_two_mul (F : ℕ → ℝ) (J : ℕ) :
    ∑ i ∈ range (2 * J), F i = ∑ j ∈ range J, (F (2 * j) + F (2 * j + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

end

end TorquatoStillinger
