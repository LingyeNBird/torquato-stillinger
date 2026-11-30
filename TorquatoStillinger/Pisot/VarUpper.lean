module

public import TorquatoStillinger.Pisot.PDMain

@[expose] public section


/-!
# Upper bounds on the number variance from window discrepancies

* `vert_upper`: on a covering block range, `|Σ ε_n| ≤ (18 + λh_B)·8·(2R/L) + S_max·6·(2R/L)`,
  where `S_max` bounds the `ψ_λ`-partial sums inside the range (no hypothesis on the order).
* `var_upper`: `boxSpatialVar ≤ 2 (vertical bound)² + 64000 R^{3/2}` for all large boxes,
  provided every window of `≤ 2R/h_A + 2` blocks has `|Σ ψ_λ| ≤ S_max`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

lemma chordLen_le_max (R t : ℝ) (hR : 0 ≤ R) : chordLen R t ≤ 2 * R / L := by
  have := chordLen_le_zero_val R t; rwa [chordLen_zero R hR] at this

/-- **Vertical upper bound** on a covering range. -/
theorem vert_upper_main (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (R y : ℝ) (hR : 0 < R) (a : ℤ) (K : ℕ)
    (ha : blockBaseY ω a ≤ y - R) (hK : y + R ≤ blockBaseY ω (a + K)) (T : ℝ)
    (hT : |∑ i ∈ range K, psiL lam (ω (a + i)) * chordLen R (blockBaseY ω (a + i) - y)| ≤ T) :
    |∑ i ∈ range K, epsBlk ω lam R y (a + i)| ≤ (18 + lam * hB) * (8 * (2 * R / L)) + T := by
  have hL := L_pos
  have hBp := hB_pos
  set Gm := 2 * R / L
  have hGm : 0 ≤ Gm := by positivity
  set z : ℕ → ℝ := fun i => blockBaseY ω (a + i) - y with hz
  set g : ℕ → ℝ := fun i => chordLen R (z i) with hg
  have hcast : ∀ i : ℕ, blockBaseY ω (a + ↑i + 1) - y = z (i + 1) := by
    intro i; simp only [hz]; congr 2; push_cast; ring
  have hzmono : ∀ i, z i ≤ z (i + 1) := by
    intro i; rw [← hcast]; simp only [hz]; rw [blockBaseY_succ]; linarith [blockHeight_pos (ω (a + i))]
  have hzmono' : ∀ i j, i ≤ j → z i ≤ z j := by
    intro i j hij; induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hzmono _)
  have hg0 : g 0 = 0 := by
    simp only [hg, hz]; apply chordLen_eq_zero_of_abs_ge hR.le
    rw [Nat.cast_zero, add_zero, abs_of_neg (by linarith)]; linarith
  have hgK : g K = 0 := by
    simp only [hg, hz]; apply chordLen_eq_zero_of_abs_ge hR.le
    rw [abs_of_pos (by linarith)]; linarith
  have hgb : ∀ i, |g i| ≤ Gm := fun i => by
    rw [abs_of_nonneg (chordLen_nonneg _ _)]; exact chordLen_le_max R _ hR.le
  -- crossing index (first `i` with `0 ≤ z i`)
  classical
  have hex : ∃ i, 0 ≤ z i := ⟨K, by simp only [hz]; linarith⟩
  set q := Nat.find hex
  have hqK : q ≤ K := Nat.find_min' hex (by simp only [hz]; linarith)
  have hbelow : ∀ i, i < q → z i < 0 := fun i hi => by have := Nat.find_min hex hi; push_neg at this; exact this
  have habove : ∀ i, q ≤ i → 0 ≤ z i := fun i hi => le_trans (Nat.find_spec hex) (hzmono' q i hi)
  have hTV : ∑ i ∈ range K, |g (i + 1) - g i| ≤ 6 * Gm :=
    sum_abs_diff_unimodal g K q hqK
      (fun i hi => chordLen_mono_neg R (hzmono i) (hbelow (i + 1) hi).le)
      (fun i hi _ => chordLen_anti_pos R (habove i hi) (hzmono i)) Gm (fun i _ => hgb i)
  -- per-block errors
  set C : ℕ → ℝ := fun i => |g (i + 1) - g i| + (if i + 1 = q then 2 * Gm else 0)
  have hblk : ∀ i, i < K → |epsBlk ω lam R y (a + i) - psiL lam (ω (a + i)) * g i| ≤ (18 + lam * hB) * C i := by
    intro i _
    by_cases hc : i + 1 = q
    · have := epsF_crude ω lam (chordLen R) (continuous_chordLen R) y (a + i) hlam (2 * Gm) (by
        intro u _
        have := chordLen_le_max R u hR.le; have := chordLen_nonneg R u
        have := chordLen_le_max R (blockBaseY ω (a + ↑i) - y) hR.le
        have := chordLen_nonneg R (blockBaseY ω (a + ↑i) - y)
        have eG : Gm = 2 * R / L := rfl
        rw [abs_le]; constructor <;> linarith)
      have e : epsF ω lam (chordLen R) y (a + i) = epsBlk ω lam R y (a + i) := rfl
      rw [e] at this
      simp only [C, hc, if_true]
      refine le_trans this (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (g q - g i)])
        (by positivity))
    · have hmono : blockBaseY ω (a + ↑i + 1) - y ≤ 0 ∨ 0 ≤ blockBaseY ω (a + ↑i) - y := by
        rcases lt_or_ge i q with h | h
        · left; rw [hcast]; exact (hbelow (i + 1) (by omega)).le
        · right; exact habove i h
      have := epsBlk_edge ω lam R y (a + i) hlam hmono
      rw [hcast] at this
      simp only [C, hc, if_false, add_zero]
      exact this
  have hCsum : ∑ i ∈ range K, C i ≤ 8 * Gm := by
    simp only [C]; rw [sum_add_distrib]
    have : ∑ i ∈ range K, (if i + 1 = q then 2 * Gm else 0) ≤ 2 * Gm := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : ((range K).filter (fun i => i + 1 = q)).card ≤ 1 := by
        apply Finset.card_le_one.mpr; intro x hx w hw; simp only [mem_filter] at hx hw; omega
      have : (((range K).filter (fun i => i + 1 = q)).card : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
    linarith
  have hpsi : |∑ i ∈ range K, psiL lam (ω (a + i)) * g i| ≤ T := hT
  have herr : |∑ i ∈ range K, epsBlk ω lam R y (a + i) - ∑ i ∈ range K, psiL lam (ω (a + i)) * g i| ≤
      (18 + lam * hB) * (8 * Gm) := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ i ∈ range K, (18 + lam * hB) * C i :=
          le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => hblk i (Finset.mem_range.mp hi))
      _ = (18 + lam * hB) * ∑ i ∈ range K, C i := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCsum (by positivity)
  have := abs_sub_abs_le_abs_sub (∑ i ∈ range K, epsBlk ω lam R y (a + i))
    (∑ i ∈ range K, psiL lam (ω (a + i)) * g i)
  linarith


/-- Abel bound for the main `ψ`-chord sum. -/
theorem main_abel (ω : ℤ → Bool) (lam : ℝ) (R y : ℝ) (hR : 0 < R) (a : ℤ) (K : ℕ)
    (ha : blockBaseY ω a ≤ y - R) (hK : y + R ≤ blockBaseY ω (a + K)) (Sm : ℝ)
    (hS : ∀ k ≤ K, |∑ l ∈ range k, psiL lam (ω (a + l))| ≤ Sm) :
    |∑ i ∈ range K, psiL lam (ω (a + i)) * chordLen R (blockBaseY ω (a + i) - y)| ≤ Sm * (6 * (2 * R / L)) := by
  have hL := L_pos
  set Gm := 2 * R / L
  set z : ℕ → ℝ := fun i => blockBaseY ω (a + i) - y with hz
  set g : ℕ → ℝ := fun i => chordLen R (z i) with hg
  have hcast : ∀ i : ℕ, blockBaseY ω (a + ↑i + 1) - y = z (i + 1) := by
    intro i; simp only [hz]; congr 2; push_cast; ring
  have hzmono : ∀ i, z i ≤ z (i + 1) := by
    intro i; rw [← hcast]; simp only [hz]; rw [blockBaseY_succ]; linarith [blockHeight_pos (ω (a + i))]
  have hzmono' : ∀ i j, i ≤ j → z i ≤ z j := by
    intro i j hij; induction hij with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hzmono _)
  have hg0 : g 0 = 0 := by
    simp only [hg, hz]; apply chordLen_eq_zero_of_abs_ge hR.le
    rw [Nat.cast_zero, add_zero, abs_of_neg (by linarith)]; linarith
  have hgK : g K = 0 := by
    simp only [hg, hz]; apply chordLen_eq_zero_of_abs_ge hR.le
    rw [abs_of_pos (by linarith)]; linarith
  have hgb : ∀ i, |g i| ≤ Gm := fun i => by
    rw [abs_of_nonneg (chordLen_nonneg _ _)]; exact chordLen_le_max R _ hR.le
  classical
  have hex : ∃ i, 0 ≤ z i := ⟨K, by simp only [hz]; linarith⟩
  set q := Nat.find hex
  have hqK : q ≤ K := Nat.find_min' hex (by simp only [hz]; linarith)
  have hbelow : ∀ i, i < q → z i < 0 := fun i hi => by have := Nat.find_min hex hi; push_neg at this; exact this
  have habove : ∀ i, q ≤ i → 0 ≤ z i := fun i hi => le_trans (Nat.find_spec hex) (hzmono' q i hi)
  have hTV : ∑ i ∈ range K, |g (i + 1) - g i| ≤ 6 * Gm :=
    sum_abs_diff_unimodal g K q hqK
      (fun i hi => chordLen_mono_neg R (hzmono i) (hbelow (i + 1) hi).le)
      (fun i hi _ => chordLen_anti_pos R (habove i hi) (hzmono i)) Gm (fun i _ => hgb i)
  -- Abel for the `ψ` part
  set S' : ℕ → ℝ := fun k => ∑ l ∈ range k, psiL lam (ω (a + l))
  have hstep : ∀ i, S' (i + 1) - S' i = psiL lam (ω (a + i)) := by intro i; simp only [S', sum_range_succ]; ring
  have habel := abel_S S' g K
  have hS'0 : S' 0 = 0 := by simp [S']
  have hL' : ∑ i ∈ range K, psiL lam (ω (a + i)) * g i = ∑ i ∈ range K, (S' (i + 1) - S' i) * g i :=
    sum_congr rfl (fun i _ => by rw [hstep])
  have hpsi : |∑ i ∈ range K, psiL lam (ω (a + i)) * g i| ≤ Sm * (6 * Gm) := by
    rw [hL', habel, hgK, hg0, hS'0, mul_zero, mul_zero, sub_zero, zero_sub, abs_neg]
    calc _ ≤ ∑ i ∈ range K, |S' (i + 1) * (g (i + 1) - g i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range K, Sm * |g (i + 1) - g i| := by
          apply sum_le_sum; intro i hi; rw [Finset.mem_range] at hi
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hS (i + 1) (by omega)) (abs_nonneg _)
      _ = Sm * ∑ i ∈ range K, |g (i + 1) - g i| := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTV (le_trans (abs_nonneg _) (hS 0 (Nat.zero_le _)))
  exact hpsi

/-- **Vertical upper bound** on a covering range, from window discrepancies. -/
theorem vert_upper (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (R y : ℝ) (hR : 0 < R) (a : ℤ) (K : ℕ)
    (ha : blockBaseY ω a ≤ y - R) (hK : y + R ≤ blockBaseY ω (a + K)) (Sm : ℝ)
    (hS : ∀ k ≤ K, |∑ l ∈ range k, psiL lam (ω (a + l))| ≤ Sm) :
    |∑ i ∈ range K, epsBlk ω lam R y (a + i)| ≤ (18 + lam * hB) * (8 * (2 * R / L)) + Sm * (6 * (2 * R / L)) :=
  vert_upper_main ω lam hlam R y hR a K ha hK _ (main_abel ω lam R y hR a K ha hK Sm hS)

/-- Block errors of blocks away from the window vanish. -/
lemma epsBlk_zero_of_far (ω : ℤ → Bool) (lam R y : ℝ) (n : ℤ) (hR : 0 ≤ R)
    (h : blockBaseY ω (n + 1) ≤ y - R ∨ y + R ≤ blockBaseY ω n) : epsBlk ω lam R y n = 0 := by
  unfold epsBlk
  rw [rowChord_zero_of_far ω R y n hR h]
  have hab : blockBaseY ω n ≤ blockBaseY ω (n + 1) := blockBaseY_mono ω (by omega)
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro t ht; rw [uIcc_of_le hab] at ht
    apply chordLen_eq_zero_of_abs_ge hR
    rcases h with h | h
    · rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2]
    · rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]

/-- Number of blocks of a covering range. -/
def Kcov (R : ℝ) : ℕ := ⌈2 * R / hA⌉₊ + 2

set_option maxHeartbeats 1000000 in
/-- **Variance upper bound from a bound on the vertical block errors.** -/
theorem var_upper_eps' (ω : ℤ → Bool) (lam : ℝ) (R : ℝ) (hR : 1 ≤ R) (V : ℝ)
    (hEps : ∀ (y : ℝ) (a : ℤ), blockBaseY ω a ≤ y - R → y - R < blockBaseY ω (a + 1) →
      y + R ≤ blockBaseY ω (a + Kcov R) →
      |∑ i ∈ range (Kcov R), epsBlk ω lam R y (a + i)| ≤ V) :
    ∀ M ≥ R + L, boxSpatialVar (Sigma7Packing ω) M R (lam * ∫ t in (-R)..R, chordLen R t) ≤
      2 * V ^ 2 + 64000 * (R * Real.sqrt R) := by
  have hL := L_pos; have hAp := hA_pos; have hBp := hB_pos
  have hR0 : 0 < R := by linarith
  intro M hM
  have hM0 : 0 ≤ M := by linarith
  have hMbig : max R L ≤ M := max_le (by linarith) (by linarith)
  obtain ⟨B0, hB0⟩ := box_decomp ω M R hM0 hR0.le
  set Kc := Kcov R
  have hKc : 2 * R / hA + 2 ≤ (Kc : ℝ) := by
    simp only [Kc, Kcov]; push_cast; linarith [Nat.le_ceil (2 * R / hA)]
  obtain ⟨B1, hB1⟩ := exists_nat_gt ((M + R) / hA + 2)
  set B := B0 + B1 + Kc
  have hBB0 : B0 ≤ B := by omega
  have hB1' : M + R + 2 * hA < (B1 : ℝ) * hA := by
    have := (div_lt_iff₀ hAp).mp (show (M + R) / hA < (B1 : ℝ) - 2 by linarith); linarith
  have hBA' : M + R + 2 * hA < (B : ℝ) * hA := by
    have : (B1 : ℝ) ≤ B := by exact_mod_cast (show B1 ≤ B by omega)
    nlinarith
  have hYB : M + R ≤ blockBaseY ω B := by
    have := blockBaseY_add_nat_ge ω 0 B
    simp only [zero_add, blockBaseY_zero, sub_zero] at this; linarith
  have hYmB : blockBaseY ω (-(B : ℤ)) ≤ -(M + R) := by
    have := blockBaseY_add_nat_ge ω (-(B : ℤ)) B
    simp only [neg_add_cancel, blockBaseY_zero, zero_sub] at this; linarith
  -- pointwise bound on the vertical part
  have hvert : ∀ y : ℝ, |y| ≤ M → |Ag ω R B y - lam * ∫ t in (-R)..R, chordLen R t| ≤ V := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    obtain ⟨a, ha1, ha2⟩ := exists_block_of_y ω (y - R)
    have hcovK : y + R ≤ blockBaseY ω (a + Kc) := by
      have := blockBaseY_add_nat_ge ω (a + 1) (Kc - 1)
      rw [show a + 1 + ((Kc - 1 : ℕ) : ℤ) = a + Kc by
        have : 1 ≤ Kc := by simp only [Kc, Kcov]; omega
        push_cast [Nat.cast_sub this]; ring] at this
      have h2 : (2 * R / hA + 1) * hA ≤ ((Kc - 1 : ℕ) : ℝ) * hA := by
        apply mul_le_mul_of_nonneg_right _ hAp.le
        have : 1 ≤ Kc := by simp only [Kc, Kcov]; omega
        push_cast [Nat.cast_sub this]; linarith
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hAp)] at h2
      linarith
    -- the covering range lies inside `[-B, B)`
    have haB : -(B : ℤ) ≤ a := by
      by_contra hc; push_neg at hc
      have := blockBaseY_mono ω (show a + 1 ≤ -(B : ℤ) by omega); linarith
    have haB2 : a + Kc ≤ B := by
      have haB1 : a < B1 := by
        by_contra hc; push_neg at hc
        have h1 := blockBaseY_mono ω hc
        have h2 := blockBaseY_add_nat_ge ω 0 B1
        simp only [zero_add, blockBaseY_zero, sub_zero] at h2
        linarith
      omega
    have hU := hEps y a ha1 ha2 hcovK
    -- identify the global sum with the covering-range sum
    have e1 := epsBlk_sum_eq ω lam R y hR0.le B (by linarith) (by linarith)
    have e2 : ∑ i ∈ range (2 * B), epsBlk ω lam R y (-(B : ℤ) + i) = ∑ i ∈ range Kc, epsBlk ω lam R y (a + i) := by
      rw [← sum_Ico_int_eq_range', ← sum_Ico_int_eq_range']
      rw [show -(B : ℤ) + ((2 * B : ℕ) : ℤ) = B by push_cast; ring]
      symm
      apply Finset.sum_subset
      · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      · intro n hn hnot
        simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
        apply epsBlk_zero_of_far ω lam R y n hR0.le
        rcases hnot with h | h
        · left; have := blockBaseY_mono ω (show n + 1 ≤ a by omega); linarith
        · right; have := blockBaseY_mono ω (show a + (Kc : ℤ) ≤ n by omega); linarith
    unfold Ag
    rw [← e1, e2]; exact hU
  -- integrate
  have hfi := integrableOn_ballCount_sub_sq ω M R (lam * ∫ t in (-R)..R, chordLen R t) hM0 hR0.le
  have hgi : IntegrableOn (fun x => 2 * V ^ 2 + 2 * Eerr ω R B x ^ 2) (sqBox M) := by
    refine (integrableOn_const ?_).add ((Eerr_sq_integrableOn ω R B M).const_mul 2)
    unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hbox_meas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hmono : ∫ x in sqBox M, ((ballCount (Sigma7Packing ω) x R : ℝ) - lam * ∫ t in (-R)..R, chordLen R t) ^ 2 ≤
      ∫ x in sqBox M, (2 * V ^ 2 + 2 * Eerr ω R B x ^ 2) := by
    apply setIntegral_mono_on hfi hgi hbox_meas
    intro x hx
    rw [hB0 B hBB0 x hx]
    have h := hvert x.2 (abs_le.mpr ⟨hx.2.1, hx.2.2⟩)
    have hsq : (Ag ω R B x.2 - lam * ∫ t in (-R)..R, chordLen R t) ^ 2 ≤ V ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    set A0 := Ag ω R B x.2 - lam * ∫ t in (-R)..R, chordLen R t
    have key : (Ag ω R B x.2 + Eerr ω R B x - lam * ∫ t in (-R)..R, chordLen R t) ^ 2 ≤
        2 * A0 ^ 2 + 2 * Eerr ω R B x ^ 2 := by
      have e : Ag ω R B x.2 + Eerr ω R B x - lam * ∫ t in (-R)..R, chordLen R t = A0 + Eerr ω R B x := by
        simp only [A0]; ring
      rw [e]; nlinarith [sq_nonneg (A0 - Eerr ω R B x)]
    linarith
  rw [integral_add (integrableOn_const (by
      unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)))
    ((Eerr_sq_integrableOn ω R B M).const_mul 2), setIntegral_const, sqBox_real_volume M hM0,
    integral_const_mul] at hmono
  have hhor := horizontal_bound_general ω R hR M hMbig B
  unfold boxSpatialVar
  have hM2 : 0 < (2 * M) ^ 2 := by have : 0 < M := by linarith
                                   positivity
  have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 2)
  rw [smul_eq_mul] at this
  have e : 1 / (2 * M) ^ 2 * ((2 * M) ^ 2 * (2 * V ^ 2) + 2 * ∫ x in sqBox M, Eerr ω R B x ^ 2) =
      2 * V ^ 2 + 2 * ((1 / (2 * M) ^ 2) * ∫ x in sqBox M, Eerr ω R B x ^ 2) := by
    rw [mul_add, ← mul_assoc, one_div_mul_cancel (ne_of_gt hM2), one_mul]; ring
  rw [e] at this
  show 1 / (2 * M) ^ 2 * ∫ x in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
    ((ballCount (Sigma7Packing ω) x R : ℝ) - lam * ∫ t in (-R)..R, chordLen R t) ^ 2 ≤ _
  have e2 : ∫ x in Set.Icc (-M) M ×ˢ Set.Icc (-M) M,
      ((ballCount (Sigma7Packing ω) x R : ℝ) - lam * ∫ t in (-R)..R, chordLen R t) ^ 2 =
      ∫ x in sqBox M, ((ballCount (Sigma7Packing ω) x R : ℝ) - lam * ∫ t in (-R)..R, chordLen R t) ^ 2 := rfl
  rw [e2]
  linarith

/-- Existential form of `var_upper_eps'`. -/
theorem var_upper_eps (ω : ℤ → Bool) (lam : ℝ) (R : ℝ) (hR : 1 ≤ R) (V : ℝ)
    (hEps : ∀ (y : ℝ) (a : ℤ), blockBaseY ω a ≤ y - R → y - R < blockBaseY ω (a + 1) →
      y + R ≤ blockBaseY ω (a + Kcov R) →
      |∑ i ∈ range (Kcov R), epsBlk ω lam R y (a + i)| ≤ V) :
    ∃ M1 : ℝ, ∀ M ≥ M1, boxSpatialVar (Sigma7Packing ω) M R (lam * ∫ t in (-R)..R, chordLen R t) ≤
      2 * V ^ 2 + 64000 * (R * Real.sqrt R) :=
  ⟨R + L, var_upper_eps' ω lam R hR V hEps⟩

/-- **Variance upper bound from the main vertical sum.** -/
theorem var_upper_main (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (R : ℝ) (hR : 1 ≤ R) (T : ℝ)
    (hMain : ∀ (y : ℝ) (a : ℤ), blockBaseY ω a ≤ y - R → y - R < blockBaseY ω (a + 1) →
      y + R ≤ blockBaseY ω (a + Kcov R) →
      |∑ i ∈ range (Kcov R), psiL lam (ω (a + i)) * chordLen R (blockBaseY ω (a + i) - y)| ≤ T) :
    ∃ M1 : ℝ, ∀ M ≥ M1, boxSpatialVar (Sigma7Packing ω) M R (lam * ∫ t in (-R)..R, chordLen R t) ≤
      2 * ((18 + lam * hB) * (8 * (2 * R / L)) + T) ^ 2 + 64000 * (R * Real.sqrt R) :=
  var_upper_eps ω lam R hR _ (fun y a ha1 _ hcov =>
    vert_upper_main ω lam hlam R y (by linarith) a (Kcov R) ha1 hcov T (hMain y a ha1 ‹_› hcov))

/-- **Variance upper bound from window discrepancies.** -/
theorem var_upper (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (R : ℝ) (hR : 1 ≤ R) (Sm : ℝ)
    (hSm : ∀ (n0 : ℤ) (k : ℕ), k ≤ Kcov R → |∑ l ∈ range k, psiL lam (ω (n0 + l))| ≤ Sm) :
    ∃ M1 : ℝ, ∀ M ≥ M1, boxSpatialVar (Sigma7Packing ω) M R (lam * ∫ t in (-R)..R, chordLen R t) ≤
      2 * ((18 + lam * hB) * (8 * (2 * R / L)) + Sm * (6 * (2 * R / L))) ^ 2 +
        64000 * (R * Real.sqrt R) :=
  var_upper_main ω lam hlam R hR _ (fun y a ha1 _ hcov =>
    main_abel ω lam R y (by linarith) a (Kcov R) ha1 hcov Sm (fun k hk => hSm a k hk))

end

end TorquatoStillinger
