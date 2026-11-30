module

public import TorquatoStillinger.Pisot.PDFinal

@[expose] public section


/-!
# Main theorem of the critical case

`periodDoubling_not_hyperuniform`: the Σ7 laminate ordered by the two-sided period-doubling
sequence (`a ↦ ab, b ↦ aa`, `|λ₂| = 1`) is **not** hyperuniform, although it is strictly jammed,
saturated and its slab order is limit-periodic with pure point spectrum.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset Filter

/-- Exponentials beat linear functions. -/
lemma pow_eventually (c d : ℝ) (hd : 0 ≤ d) : ∃ N0 : ℕ, ∀ N ≥ N0, c + d * N ≤ (2 : ℝ) ^ N := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  have h2 := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have e1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 1 / 2 ^ n ≤ 1 / (2 * (d + 1)) :=
    h1.eventually (ge_mem_nhds (by positivity))
  have e2 : ∀ᶠ n : ℕ in atTop, 2 * c ≤ (2 : ℝ) ^ n := h2.eventually_ge_atTop (2 * c)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (e1.and e2)
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨a1, a2⟩ := hN0 N hN
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  rw [pow_one, div_le_div_iff₀ hp (by positivity)] at a1
  have : d * N ≤ 2 ^ N / 2 := by
    have : d * N * (2 * (d + 1)) ≤ 2 ^ N * (d + 1) := by nlinarith
    rw [div_eq_mul_inv]
    nlinarith
  linarith

/-- **Variance lower bound for fixed `(K, R)`.** -/
theorem pd_var_lower (K : ℕ) (hK : 2 ≤ K) (hKe : K % 2 = 0) (R μ : ℝ) (hR1 : 1 ≤ R) (hRL : L ≤ R)
    (hR2 : 2 * hB ≤ R) (hcov : 3 * R + 2 * hA ≤ 2 * (hhPD K : ℝ) * hA)
    (hErr : ErrPD K R ≤ γ0 * R / 2) (hP : (2 : ℝ) ^ K ≤ 16 * R) (hP2 : R ≤ (2 : ℝ) ^ K * hA) :
    ∃ M1 : ℝ, ∀ M ≥ M1, γ0 ^ 2 * R ^ 2 / (8192 * hB) - 32000 * (R * Real.sqrt R) ≤
      boxSpatialVar (Sigma7Packing ωPD) M R μ := by
  have hBp := hB_pos; have hAp := hA_pos; have hL := L_pos
  refine ⟨256 * R * hB + R + L, fun M hM => ?_⟩
  have hM0 : 0 ≤ M := by nlinarith
  have hMbig : max R L ≤ M := max_le (by nlinarith) (by nlinarith)
  obtain ⟨B0, hB0⟩ := box_decomp ωPD M R hM0 (by linarith)
  set J : ℕ := ⌊M / (128 * R * hB)⌋₊
  have hJ : (J : ℝ) * (128 * R * hB) ≤ M := by
    have := Nat.floor_le (show 0 ≤ M / (128 * R * hB) by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  have hJlow : M / (256 * R * hB) ≤ J := by
    have h1 := Nat.lt_floor_add_one (M / (128 * R * hB))
    have : M / (128 * R * hB) - 1 ≥ M / (256 * R * hB) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      rw [show (M / (128 * R * hB) - 1) * (256 * R * hB) = 2 * M - 256 * R * hB by field_simp; ring]
      nlinarith
    linarith
  set B : ℕ := max B0 (2 ^ K * (4 * J + 4))
  have hBB0 : B0 ≤ B := le_max_left _ _
  have hBbig : 2 ^ K * (4 * J + 4) ≤ B := le_max_right _ _
  have hhP : (hhPD K : ℤ) ≤ 2 ^ K := by
    unfold hhPD
    have : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le K 1)
    have : 2 ^ (K - 1) - 1 ≤ 2 ^ K := le_trans (Nat.sub_le _ _) this
    exact_mod_cast this
  have hBcov : ∀ j : ℕ, j < J → -(B : ℤ) ≤ nsPD K j - hhPD K ∧ nsPD K j + hhPD K + 1 + 2 ^ K ≤ B := by
    intro j hj
    have hPpos : (1 : ℤ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    have hBz : ((2 ^ K * (4 * J + 4) : ℕ) : ℤ) ≤ B := by exact_mod_cast hBbig
    push_cast at hBz
    have hjJ : (j : ℤ) + 1 ≤ J := by exact_mod_cast hj
    unfold nsPD
    constructor
    · have : (0 : ℤ) ≤ (B : ℤ) := by positivity
      nlinarith
    · nlinarith
  have hdec := hB0 B hBB0
  have hvar := var_lower ωPD R μ M hR1 hMbig B hdec
  have hint := pd_integral_lower K hK hKe R μ M hR1 hR2 hcov hErr hP hP2 (by nlinarith) B J hJ hBcov
  have hM0' : 0 < M := by nlinarith
  have key : γ0 ^ 2 * R ^ 2 / (8192 * hB) ≤ (1 / (4 * M)) * (∫ y in (-M)..M, (Ag ωPD R B y - μ) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hint (by positivity))
    have h1 : (1 / (4 * M)) * ((M / (256 * R * hB)) * (R * ((γ0 * R / 2) ^ 2 / 2))) =
        γ0 ^ 2 * R ^ 2 / (8192 * hB) := by field_simp; ring
    rw [← h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right hJlow (by positivity)
  linarith

/-- **Lower bound along a sequence**: `σ²(R) ≥ c R²` for arbitrarily large `R`, for every `μ`. -/
theorem pd_variance_lower_seq : ∃ c > 0, ∀ R0 : ℝ, ∃ R ≥ R0, ∀ μ : ℝ, ∃ M1 : ℝ, ∀ M ≥ M1,
    c * R ^ 2 ≤ boxSpatialVar (Sigma7Packing ωPD) M R μ := by
  refine ⟨γ0 ^ 2 / (8192 * hB) / 2, by have := γ0_pos; have := hB_pos; positivity, fun R0 => ?_⟩
  have hBp := hB_pos; have hAp := hA_pos; have hL := L_pos
  have hγ := γ0_pos
  set c0 := γ0 ^ 2 / (8192 * hB)
  have hc0 : 0 < c0 := by positivity
  -- constants in the error bound
  set Δ := hB - hA
  have hΔ0 : 0 < Δ := by have := hA_lt_hB; simp only [Δ]; linarith
  set a : ℝ := (4 / L) * ((36 + lamPD * Δ) * Real.sqrt hB + (6 * dPsi + 8 * (18 + lamPD * hB)) * Real.sqrt Δ)
  set b : ℝ := (4 / L) * (6 * dPsi * (8 / 3) * Real.sqrt Δ)
  have hdp := dPsi_pos; have hlam := lamPD_nonneg
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  obtain ⟨N1, hN1⟩ := pow_eventually (8 / γ0 * a) (8 / γ0 * b * 2) (by positivity)
  obtain ⟨N2, hN2⟩ := pow_eventually (4 * (max (max R0 1) (max L (2 * hB))) + 256000 / c0 + 4) 0 le_rfl
  set N := max (max N1 N2) 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have h1 := hN1 N (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 := hN2 N (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [zero_mul, add_zero] at h2
  set t : ℝ := (2 : ℝ) ^ (N - 2)
  have ht : (2 : ℝ) ^ N = 4 * t := by
    simp only [t]; rw [show N = (N - 2) + 2 by omega, pow_add]; norm_num; ring
  set R : ℝ := t ^ 2
  set K := 2 * N
  have hKe : K % 2 = 0 := by omega
  have hK2 : 2 ≤ K := by omega
  have hmax : max (max R0 1) (max L (2 * hB)) ≤ t := by
    rw [ht] at h2
    have : 0 ≤ 256000 / c0 := by positivity
    linarith
  have ht1 : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have htR0 : R0 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have htL : L ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
  have ht2B : 2 * hB ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
  have hRt : t ≤ R := by simp only [R]; nlinarith
  have hR1 : 1 ≤ R := le_trans ht1 hRt
  have hsqrtR : Real.sqrt R = t := Real.sqrt_sq (by linarith)
  have hPK : (2 : ℝ) ^ K = 16 * R := by
    simp only [K, R]; rw [show 2 * N = N * 2 by ring, pow_mul, ht]; ring
  have hhh : (hhPD K : ℝ) = 8 * R - 1 := by
    unfold hhPD
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]; push_cast
    have : (2 : ℝ) ^ (K - 1) = (2 : ℝ) ^ K / 2 := by
      have e : (2 : ℝ) ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      rw [e]; ring
    rw [this, hPK]; ring
  have hcov : 3 * R + 2 * hA ≤ 2 * (hhPD K : ℝ) * hA := by
    rw [hhh]; have := hA_gt; nlinarith
  -- the error estimate
  have hsq1 : Real.sqrt (2 * (R + hB) * hB) ≤ 2 * t * Real.sqrt hB := by
    rw [show 2 * t * Real.sqrt hB = Real.sqrt ((2 * t) ^ 2 * hB) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt; simp only [R]; nlinarith
  have hsq2 : Real.sqrt (2 * (R + Δ) * Δ) ≤ 2 * t * Real.sqrt Δ := by
    rw [show 2 * t * Real.sqrt Δ = Real.sqrt ((2 * t) ^ 2 * Δ) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    have : Δ ≤ hB := by simp only [Δ]; linarith
    apply Real.sqrt_le_sqrt; simp only [R]; nlinarith
  have hErr : ErrPD K R ≤ γ0 * R / 2 := by
    unfold ErrPD
    have hK' : (K : ℝ) = 2 * N := by simp only [K]; push_cast; ring
    rw [hK']
    have e1 : 2 / L * Real.sqrt (2 * (R + hB) * hB) ≤ 2 / L * (2 * t * Real.sqrt hB) :=
      mul_le_mul_of_nonneg_left hsq1 (by positivity)
    have e2 : 2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA)) ≤ 2 / L * (2 * t * Real.sqrt Δ) :=
      mul_le_mul_of_nonneg_left hsq2 (by positivity)
    have hbound : 36 * (2 / L * Real.sqrt (2 * (R + hB) * hB)) +
        lamPD * (hB - hA) * (2 / L * Real.sqrt (2 * (R + hB) * hB)) +
        6 * (dPsi * (4 / 3 * (2 * N) + 1)) * (2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) +
        8 * (18 + lamPD * hB) * (2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) ≤
        t * (a + b * N) := by
      have c1 : 0 ≤ 36 + lamPD * (hB - hA) := by positivity
      have c2 : 0 ≤ 6 * (dPsi * (4 / 3 * (2 * (N : ℝ)) + 1)) + 8 * (18 + lamPD * hB) := by positivity
      calc _ = (36 + lamPD * (hB - hA)) * (2 / L * Real.sqrt (2 * (R + hB) * hB)) +
            (6 * (dPsi * (4 / 3 * (2 * N) + 1)) + 8 * (18 + lamPD * hB)) *
              (2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) := by ring
        _ ≤ (36 + lamPD * (hB - hA)) * (2 / L * (2 * t * Real.sqrt hB)) +
            (6 * (dPsi * (4 / 3 * (2 * N) + 1)) + 8 * (18 + lamPD * hB)) *
              (2 / L * (2 * t * Real.sqrt Δ)) :=
            add_le_add (mul_le_mul_of_nonneg_left e1 c1) (mul_le_mul_of_nonneg_left e2 c2)
        _ = t * (a + b * N) := by simp only [a, b, Δ]; ring
    refine le_trans hbound ?_
    -- `a + b N ≤ γ₀ t / 2`
    have : a + b * N ≤ γ0 * t / 2 := by
      have hh1 : 8 / γ0 * a + 8 / γ0 * b * 2 * N ≤ 4 * t := by rw [← ht]; exact h1
      have hbN : 0 ≤ 8 / γ0 * b * N := by positivity
      have : 8 / γ0 * (a + b * N) ≤ 4 * t := by
        calc 8 / γ0 * (a + b * N) = 8 / γ0 * a + 8 / γ0 * b * N := by ring
          _ ≤ 8 / γ0 * a + 8 / γ0 * b * 2 * N := by linarith
          _ ≤ 4 * t := hh1
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at this
      linarith
    have ht0 : 0 ≤ t := by linarith
    calc t * (a + b * N) ≤ t * (γ0 * t / 2) := mul_le_mul_of_nonneg_left this ht0
      _ = γ0 * R / 2 := by simp only [R]; ring
  -- the variance bound and the contradiction
  refine ⟨R, le_trans htR0 hRt, fun μ => ?_⟩
  obtain ⟨M1, hM1⟩ := pd_var_lower K hK2 hKe R μ hR1 (le_trans htL hRt) (le_trans ht2B hRt) hcov hErr
    hPK.le (by rw [hPK]; nlinarith)
  refine ⟨M1, fun M hM => ?_⟩
  have hlow := hM1 M hM
  have hc0R : 32000 * (R * Real.sqrt R) ≤ c0 * R ^ 2 / 2 := by
    rw [hsqrtR]; simp only [R]
    have hm1 : 0 ≤ max (max R0 1) (max L (2 * hB)) :=
      le_trans zero_le_one (le_trans (le_max_right R0 1) (le_max_left _ _))
    have : 256000 / c0 ≤ 4 * t := by rw [← ht]; linarith
    rw [div_le_iff₀ hc0] at this
    have h64 : 64000 ≤ c0 * t := by linarith
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right h64 ht3
    calc 32000 * (t ^ 2 * t) = 64000 * t ^ 3 / 2 := by ring
      _ ≤ c0 * t * t ^ 3 / 2 := by linarith
      _ = c0 * (t ^ 2) ^ 2 / 2 := by ring
  have : γ0 ^ 2 * R ^ 2 / (8192 * hB) = c0 * R ^ 2 := by simp only [c0]; ring
  rw [this] at hlow
  linarith

/-- **The period-doubling Σ7 laminate is not hyperuniform.** -/
theorem periodDoubling_not_hyperuniform : ¬ IsHyperuniformDeterministic (Sigma7Packing ωPD) := by
  rintro ⟨μf, hHU⟩
  have hBp := hB_pos; have hAp := hA_pos; have hL := L_pos
  have hγ := γ0_pos
  set c0 := γ0 ^ 2 / (8192 * hB)
  have hc0 : 0 < c0 := by positivity
  obtain ⟨R0, hR0⟩ := hHU (c0 / 4) (by positivity)
  -- constants in the error bound
  set Δ := hB - hA
  have hΔ0 : 0 < Δ := by have := hA_lt_hB; simp only [Δ]; linarith
  set a : ℝ := (4 / L) * ((36 + lamPD * Δ) * Real.sqrt hB + (6 * dPsi + 8 * (18 + lamPD * hB)) * Real.sqrt Δ)
  set b : ℝ := (4 / L) * (6 * dPsi * (8 / 3) * Real.sqrt Δ)
  have hdp := dPsi_pos; have hlam := lamPD_nonneg
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  obtain ⟨N1, hN1⟩ := pow_eventually (8 / γ0 * a) (8 / γ0 * b * 2) (by positivity)
  obtain ⟨N2, hN2⟩ := pow_eventually (4 * (max (max R0 1) (max L (2 * hB))) + 256000 / c0 + 4) 0 le_rfl
  set N := max (max N1 N2) 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have h1 := hN1 N (le_trans (le_max_left _ _) (le_max_left _ _))
  have h2 := hN2 N (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [zero_mul, add_zero] at h2
  set t : ℝ := (2 : ℝ) ^ (N - 2)
  have ht : (2 : ℝ) ^ N = 4 * t := by
    simp only [t]; rw [show N = (N - 2) + 2 by omega, pow_add]; norm_num; ring
  set R : ℝ := t ^ 2
  set K := 2 * N
  have hKe : K % 2 = 0 := by omega
  have hK2 : 2 ≤ K := by omega
  have hmax : max (max R0 1) (max L (2 * hB)) ≤ t := by
    rw [ht] at h2
    have : 0 ≤ 256000 / c0 := by positivity
    linarith
  have ht1 : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
  have htR0 : R0 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
  have htL : L ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
  have ht2B : 2 * hB ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
  have hRt : t ≤ R := by simp only [R]; nlinarith
  have hR1 : 1 ≤ R := le_trans ht1 hRt
  have hsqrtR : Real.sqrt R = t := Real.sqrt_sq (by linarith)
  have hPK : (2 : ℝ) ^ K = 16 * R := by
    simp only [K, R]; rw [show 2 * N = N * 2 by ring, pow_mul, ht]; ring
  have hhh : (hhPD K : ℝ) = 8 * R - 1 := by
    unfold hhPD
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]; push_cast
    have : (2 : ℝ) ^ (K - 1) = (2 : ℝ) ^ K / 2 := by
      have e : (2 : ℝ) ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      rw [e]; ring
    rw [this, hPK]; ring
  have hcov : 3 * R + 2 * hA ≤ 2 * (hhPD K : ℝ) * hA := by
    rw [hhh]; have := hA_gt; nlinarith
  -- the error estimate
  have hsq1 : Real.sqrt (2 * (R + hB) * hB) ≤ 2 * t * Real.sqrt hB := by
    rw [show 2 * t * Real.sqrt hB = Real.sqrt ((2 * t) ^ 2 * hB) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt; simp only [R]; nlinarith
  have hsq2 : Real.sqrt (2 * (R + Δ) * Δ) ≤ 2 * t * Real.sqrt Δ := by
    rw [show 2 * t * Real.sqrt Δ = Real.sqrt ((2 * t) ^ 2 * Δ) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    have : Δ ≤ hB := by simp only [Δ]; linarith
    apply Real.sqrt_le_sqrt; simp only [R]; nlinarith
  have hErr : ErrPD K R ≤ γ0 * R / 2 := by
    unfold ErrPD
    have hK' : (K : ℝ) = 2 * N := by simp only [K]; push_cast; ring
    rw [hK']
    have e1 : 2 / L * Real.sqrt (2 * (R + hB) * hB) ≤ 2 / L * (2 * t * Real.sqrt hB) :=
      mul_le_mul_of_nonneg_left hsq1 (by positivity)
    have e2 : 2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA)) ≤ 2 / L * (2 * t * Real.sqrt Δ) :=
      mul_le_mul_of_nonneg_left hsq2 (by positivity)
    have hbound : 36 * (2 / L * Real.sqrt (2 * (R + hB) * hB)) +
        lamPD * (hB - hA) * (2 / L * Real.sqrt (2 * (R + hB) * hB)) +
        6 * (dPsi * (4 / 3 * (2 * N) + 1)) * (2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) +
        8 * (18 + lamPD * hB) * (2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) ≤
        t * (a + b * N) := by
      have c1 : 0 ≤ 36 + lamPD * (hB - hA) := by positivity
      have c2 : 0 ≤ 6 * (dPsi * (4 / 3 * (2 * (N : ℝ)) + 1)) + 8 * (18 + lamPD * hB) := by positivity
      calc _ = (36 + lamPD * (hB - hA)) * (2 / L * Real.sqrt (2 * (R + hB) * hB)) +
            (6 * (dPsi * (4 / 3 * (2 * N) + 1)) + 8 * (18 + lamPD * hB)) *
              (2 / L * Real.sqrt (2 * (R + (hB - hA)) * (hB - hA))) := by ring
        _ ≤ (36 + lamPD * (hB - hA)) * (2 / L * (2 * t * Real.sqrt hB)) +
            (6 * (dPsi * (4 / 3 * (2 * N) + 1)) + 8 * (18 + lamPD * hB)) *
              (2 / L * (2 * t * Real.sqrt Δ)) :=
            add_le_add (mul_le_mul_of_nonneg_left e1 c1) (mul_le_mul_of_nonneg_left e2 c2)
        _ = t * (a + b * N) := by simp only [a, b, Δ]; ring
    refine le_trans hbound ?_
    -- `a + b N ≤ γ₀ t / 2`
    have : a + b * N ≤ γ0 * t / 2 := by
      have hh1 : 8 / γ0 * a + 8 / γ0 * b * 2 * N ≤ 4 * t := by rw [← ht]; exact h1
      have hbN : 0 ≤ 8 / γ0 * b * N := by positivity
      have : 8 / γ0 * (a + b * N) ≤ 4 * t := by
        calc 8 / γ0 * (a + b * N) = 8 / γ0 * a + 8 / γ0 * b * N := by ring
          _ ≤ 8 / γ0 * a + 8 / γ0 * b * 2 * N := by linarith
          _ ≤ 4 * t := hh1
      rw [div_mul_eq_mul_div, div_le_iff₀ hγ] at this
      linarith
    have ht0 : 0 ≤ t := by linarith
    calc t * (a + b * N) ≤ t * (γ0 * t / 2) := mul_le_mul_of_nonneg_left this ht0
      _ = γ0 * R / 2 := by simp only [R]; ring
  -- the variance bound and the contradiction
  obtain ⟨M1, hM1⟩ := pd_var_lower K hK2 hKe R (μf R) hR1 (le_trans htL hRt) (le_trans ht2B hRt) hcov hErr
    hPK.le (by rw [hPK]; nlinarith)
  obtain ⟨M, hM, hvar⟩ := hR0 R (le_trans htR0 hRt) M1
  have hlow := hM1 M hM
  have hc0R : 32000 * (R * Real.sqrt R) ≤ c0 * R ^ 2 / 2 := by
    rw [hsqrtR]; simp only [R]
    have hm1 : 0 ≤ max (max R0 1) (max L (2 * hB)) :=
      le_trans zero_le_one (le_trans (le_max_right R0 1) (le_max_left _ _))
    have : 256000 / c0 ≤ 4 * t := by rw [← ht]; linarith
    rw [div_le_iff₀ hc0] at this
    have h64 : 64000 ≤ c0 * t := by linarith
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right h64 ht3
    calc 32000 * (t ^ 2 * t) = 64000 * t ^ 3 / 2 := by ring
      _ ≤ c0 * t * t ^ 3 / 2 := by linarith
      _ = c0 * (t ^ 2) ^ 2 / 2 := by ring
  have : γ0 ^ 2 * R ^ 2 / (8192 * hB) = c0 * R ^ 2 := by simp only [c0]; ring
  rw [this] at hlow
  have hR0' : 0 < R := by linarith
  have hpos : 0 < c0 * R ^ 2 := by positivity
  linarith
