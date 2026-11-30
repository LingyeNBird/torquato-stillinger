module

public import TorquatoStillinger.Pisot.PDSharp
public import TorquatoStillinger.Pisot.VarUpper
public import TorquatoStillinger.Pisot.Criterion
public import TorquatoStillinger.Pisot.PDMain

@[expose] public section


/-!
# Period doubling: the sharp upper bound `σ²(R) = O(R²)`

Summing the level estimates `|E_k| ≲ (1 + (K - k)) √(R 2^k)` over `k < K` (with `2^K h_B < R`)
gives `|Σ ψ G| ≤ C R` on every covering window, hence `σ²(R) ≤ C R²` by `var_upper_main`.
Together with `pd_var_lower` this pins the critical laminate at the exact order `R²`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-! ### Geometric sums in `√2` -/

lemma sqrt2_gt : (7 : ℝ) / 5 < Real.sqrt 2 := by
  rw [show (7 : ℝ) / 5 = Real.sqrt ((7 / 5) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma geom_sqrt2 (K : ℕ) : ∑ k ∈ range K, Real.sqrt 2 ^ k ≤ 3 * Real.sqrt 2 ^ K := by
  have hu := sqrt2_gt
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ Real.sqrt 2 ^ K := by positivity
    nlinarith

lemma geom_sqrt2_lin (K : ℕ) : ∑ k ∈ range K, ((K : ℝ) - k) * Real.sqrt 2 ^ k ≤ 11 * Real.sqrt 2 ^ K := by
  have hu := sqrt2_gt
  induction K with
  | zero => simp
  | succ K ih =>
    have e : ∑ k ∈ range (K + 1), (((K + 1 : ℕ) : ℝ) - k) * Real.sqrt 2 ^ k =
        ∑ k ∈ range K, ((K : ℝ) - k) * Real.sqrt 2 ^ k + ∑ k ∈ range K, Real.sqrt 2 ^ k + Real.sqrt 2 ^ K := by
      rw [sum_range_succ, ← sum_add_distrib]
      push_cast
      congr 1
      · apply sum_congr rfl; intro k _; ring
      · ring
    rw [e, pow_succ]
    have := geom_sqrt2 K
    have : 0 ≤ Real.sqrt 2 ^ K := by positivity
    nlinarith

lemma sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k := by
  rw [show (2 : ℝ) ^ k = (Real.sqrt 2 ^ k) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)], Real.sqrt_sq (by positivity)]

/-! ### The main sum on a covering window -/

def Cpd : ℝ := 678 * dPsi * (2 / L)

lemma exists_level (R : ℝ) (hR : hB < R) : ∃ K : ℕ, (2 : ℝ) ^ K * hB < R ∧ R ≤ (2 : ℝ) ^ (K + 1) * hB := by
  have hBp := hB_pos
  classical
  have hex : ∃ k : ℕ, R ≤ (2 : ℝ) ^ (k + 1) * hB := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / hB) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hBp] at hn
    have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa using hR
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push_neg at this
    rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this

lemma chord_far_zero (R y : ℝ) (hR : 0 ≤ R) (n : ℤ)
    (h : blockBaseY ωPD n ≤ y - R ∨ y + R ≤ blockBaseY ωPD n) :
    psiL lamPD (ωPD n) * chordLen R (blockBaseY ωPD n - y) = 0 := by
  rw [chordLen_eq_zero_of_abs_ge hR, mul_zero]
  rcases h with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

set_option maxHeartbeats 4000000 in
theorem pd_main_bound (R : ℝ) (hR : hB < R) (y : ℝ) (a : ℤ) (Kc : ℕ)
    (ha1 : blockBaseY ωPD a ≤ y - R) (ha2 : y - R < blockBaseY ωPD (a + 1))
    (hcov : y + R ≤ blockBaseY ωPD (a + Kc)) :
    |∑ i ∈ range Kc, psiL lamPD (ωPD (a + i)) * chordLen R (blockBaseY ωPD (a + i) - y)| ≤ Cpd * R := by
  have hL := L_pos; have hAp := hA_pos; have hBp := hB_pos; have h23 := two_hB_lt_three_hA
  have hdp := dPsi_pos
  have hR0 : 0 < R := by linarith
  obtain ⟨K, hK1, hK2⟩ := exists_level R hR
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  -- the level-`K` supertile containing `a`
  have hpowZ : (0 : ℤ) < 2 ^ K := by positivity
  set m0 := a / 2 ^ K with hm0
  have hdiv := Int.emod_def a (2 ^ K)
  have hmod0 := Int.emod_nonneg a (ne_of_gt hpowZ)
  have hmod1 := Int.emod_lt_of_pos a hpowZ
  have hlo : 2 ^ K * m0 ≤ a := by rw [hm0]; linarith
  have hhi : a + 1 ≤ 2 ^ K * (m0 + 1) := by rw [hm0]; linarith
  have hY := blockBaseY_mono ωPD
  have hP0 : Pk K m0 ≤ y - R := le_trans (hY hlo) ha1
  have hP7 : y + R ≤ Pk K (m0 + 7) := by
    have h1 : y - R < Pk K (m0 + 1) := lt_of_lt_of_le ha2 (hY hhi)
    have h2 := blockBaseY_add_nat_ge ωPD (2 ^ K * (m0 + 1)) (6 * 2 ^ K)
    rw [show (2 : ℤ) ^ K * (m0 + 1) + ((6 * 2 ^ K : ℕ) : ℤ) = 2 ^ K * (m0 + 7) by push_cast; ring] at h2
    push_cast at h2
    unfold Pk at h1 ⊢
    have : 2 * R ≤ 6 * 2 ^ K * hA := by
      have : R ≤ 2 * 2 ^ K * hB := by rw [pow_succ] at hK2; linarith
      nlinarith
    linarith
  -- identify the window sum with the aligned sum `FF 0`
  set f : ℤ → ℝ := fun n => psiL lamPD (ωPD n) * chordLen R (blockBaseY ωPD n - y) with hf
  have hfar : ∀ n, (blockBaseY ωPD n ≤ y - R ∨ y + R ≤ blockBaseY ωPD n) → f n = 0 :=
    fun n h => chord_far_zero R y hR0.le n h
  set hi := max (a + Kc) (2 ^ K * (m0 + 7)) with hhi_def
  have eW : ∑ i ∈ range Kc, f (a + i) = ∑ n ∈ Ico (2 ^ K * m0) hi, f n := by
    rw [← sum_Ico_int_eq_range']
    apply sum_subset
    · intro n hn; simp only [mem_Ico] at hn ⊢; constructor <;> omega
    · intro n hn hnot
      simp only [mem_Ico, not_and_or, not_le, not_lt] at hnot
      apply hfar
      rcases hnot with h | h
      · left; exact le_trans (hY (show n ≤ a by omega)) ha1
      · right; exact le_trans hcov (hY h)
  have eF : FF R y K m0 7 0 = ∑ n ∈ Ico (2 ^ K * m0) hi, f n := by
    rw [FF_zero]
    have : ∑ j ∈ range (2 ^ K * 7), psiL lamPD (ωPD (2 ^ K * m0 + j)) *
        chordLen R (blockBaseY ωPD (2 ^ K * m0 + j) - y) = ∑ j ∈ range (2 ^ K * 7), f (2 ^ K * m0 + j) := rfl
    rw [this, ← sum_Ico_int_eq_range']
    apply sum_subset
    · intro n hn; simp only [mem_Ico] at hn ⊢
      constructor
      · exact hn.1
      · have : (2 : ℤ) ^ K * m0 + ((2 ^ K * 7 : ℕ) : ℤ) = 2 ^ K * (m0 + 7) := by push_cast; ring
        rw [this] at hn; exact lt_of_lt_of_le hn.2 (le_max_right _ _)
    · intro n hn hnot
      simp only [mem_Ico, not_and_or, not_le, not_lt] at hnot hn
      apply hfar; right
      have : (2 : ℤ) ^ K * m0 + ((2 ^ K * 7 : ℕ) : ℤ) = 2 ^ K * (m0 + 7) := by push_cast; ring
      rcases hnot with h | h
      · omega
      · rw [this] at h; exact le_trans hP7 (hY h)
  have eMain : ∑ i ∈ range Kc, psiL lamPD (ωPD (a + i)) * chordLen R (blockBaseY ωPD (a + i) - y) =
      FF R y K m0 7 0 := by rw [eF, ← eW]
  rw [eMain, FF_telescope]
  -- top level
  have hTop : |FF R y K m0 7 K| ≤ 28 / 3 * dPsi * (2 * R / L) := by
    unfold FF JJ
    simp only [Nat.sub_self, pow_zero, one_mul]
    calc _ ≤ ∑ j ∈ range 7, |Psk K (m0 + j) * chordLen R (Pk K (m0 + j) - y)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range 7, 4 / 3 * dPsi * (2 * R / L) := by
          apply sum_le_sum; intro j _
          rw [abs_mul, abs_of_nonneg (chordLen_nonneg _ _)]
          exact mul_le_mul (Psk_bound _ _) (chordLen_le_max R _ hR0.le) (chordLen_nonneg _ _) (by positivity)
      _ = _ := by simp; ring
  -- each level
  set u := Real.sqrt 2
  have hu0 : 0 ≤ u := Real.sqrt_nonneg 2
  set S := Real.sqrt (4 * R * hB)
  have hLev : ∀ k ∈ range K, |EE R y k (2 ^ (K - (k + 1)) * m0) (2 ^ (K - (k + 1)) * 7)| ≤
      dPsi * (2 / L) * S * ((71 + 11 * ((K : ℝ) - k)) * u ^ k) := by
    intro k hk
    rw [mem_range] at hk
    have hkK : k + 1 ≤ K := hk
    have hpow : (2 : ℤ) ^ (k + 1) * 2 ^ (K - (k + 1)) = 2 ^ K := by
      rw [← pow_add, Nat.add_sub_cancel' hkK]
    have hN : 2 ^ (K - (k + 1)) * 7 ≤ 2 ^ (K - k + 3) := by
      calc 2 ^ (K - (k + 1)) * 7 ≤ 2 ^ (K - (k + 1)) * 2 ^ 3 := by norm_num
        _ = 2 ^ (K - (k + 1) + 3) := by rw [pow_add]
        _ ≤ 2 ^ (K - k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hΔR : Hk k < R := by
      have := (Hk_bounds k).2
      have : (2 : ℝ) ^ k * hB ≤ 2 ^ K * hB :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hBp.le
      linarith
    have ht0 : Pk (k + 1) (2 ^ (K - (k + 1)) * m0) - y ≤ -R := by
      have : Pk (k + 1) (2 ^ (K - (k + 1)) * m0) = Pk K m0 := by
        unfold Pk; congr 1; rw [← mul_assoc, hpow]
      rw [this]; linarith
    have htN : R ≤ Pk (k + 1) (2 ^ (K - (k + 1)) * m0 + ((2 ^ (K - (k + 1)) * 7 : ℕ) : ℤ)) - y := by
      have : Pk (k + 1) (2 ^ (K - (k + 1)) * m0 + ((2 ^ (K - (k + 1)) * 7 : ℕ) : ℤ)) = Pk K (m0 + 7) := by
        unfold Pk; congr 1; push_cast
        rw [show (2 : ℤ) ^ (k + 1) * (2 ^ (K - (k + 1)) * m0 + 2 ^ (K - (k + 1)) * 7) =
          2 ^ (k + 1) * 2 ^ (K - (k + 1)) * (m0 + 7) by ring, hpow]
      rw [this]; linarith
    have hE := EE_bound R y hR0 K k (by omega) _ _ hN hΔR ht0 htN
    refine le_trans hE ?_
    have hsq : Real.sqrt (4 * R * Hk k) ≤ S * u ^ k := by
      rw [← sqrt_two_pow, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      have := (Hk_bounds k).2
      nlinarith
    have hc : 0 ≤ 71 + 11 * ((K : ℝ) - k) := by
      have : (k : ℝ) ≤ K := by exact_mod_cast hk.le
      linarith
    calc (71 + 11 * ((K : ℝ) - k)) * dPsi * ((2 / L) * Real.sqrt (4 * R * Hk k)) ≤
        (71 + 11 * ((K : ℝ) - k)) * dPsi * ((2 / L) * (S * u ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      _ = _ := by ring
  have hSum : ∑ k ∈ range K, |EE R y k (2 ^ (K - (k + 1)) * m0) (2 ^ (K - (k + 1)) * 7)| ≤
      dPsi * (2 / L) * S * (334 * u ^ K) := by
    refine le_trans (sum_le_sum hLev) ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e : ∑ k ∈ range K, (71 + 11 * ((K : ℝ) - k)) * u ^ k =
        71 * ∑ k ∈ range K, u ^ k + 11 * ∑ k ∈ range K, ((K : ℝ) - k) * u ^ k := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
    rw [e]
    have := geom_sqrt2 K; have := geom_sqrt2_lin K
    nlinarith
  -- `S u^K ≤ 2R`
  have hSu : S * u ^ K ≤ 2 * R := by
    rw [← sqrt_two_pow, ← Real.sqrt_mul (by positivity)]
    rw [show 2 * R = Real.sqrt ((2 * R) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have : 4 * R * hB * 2 ^ K ≤ 4 * R * R := by
      have := mul_le_mul_of_nonneg_left hK1.le (show (0 : ℝ) ≤ 4 * R by positivity)
      nlinarith
    nlinarith
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  calc |FF R y K m0 7 K - ∑ k ∈ range K, EE R y k (2 ^ (K - (k + 1)) * m0) (2 ^ (K - (k + 1)) * 7)| ≤
      |FF R y K m0 7 K| + ∑ k ∈ range K, |EE R y k (2 ^ (K - (k + 1)) * m0) (2 ^ (K - (k + 1)) * 7)| :=
        le_trans (abs_sub _ _) (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ 28 / 3 * dPsi * (2 * R / L) + dPsi * (2 / L) * S * (334 * u ^ K) := add_le_add hTop hSum
    _ ≤ 28 / 3 * dPsi * (2 * R / L) + dPsi * (2 / L) * (334 * (2 * R)) := by
        have : S * (334 * u ^ K) ≤ 334 * (2 * R) := by nlinarith
        have h0 : 0 ≤ dPsi * (2 / L) := by positivity
        nlinarith
    _ ≤ Cpd * R := by
        unfold Cpd
        have : 0 ≤ dPsi * (2 / L) * R := by positivity
        rw [show 2 * R / L = (2 / L) * R by ring]
        nlinarith

/-! ### The sharp variance bound -/

/-- **Period doubling: `σ²(R) ≤ C R²`.** -/
theorem periodDoubling_variance_sharp :
    ∃ C > 0, ∀ R : ℝ, 2 * hB ≤ R → 1 ≤ R → ∃ M1 : ℝ, ∀ M ≥ M1,
      boxSpatialVar (Sigma7Packing ωPD) M R (lamPD * ∫ t in (-R)..R, chordLen R t) ≤ C * R ^ 2 := by
  have hL := L_pos; have hBp := hB_pos; have hdp := dPsi_pos
  have hlam := lamPD_nonneg
  set C0 := (18 + lamPD * hB) * (8 * (2 / L)) + Cpd
  have hCpd : 0 < Cpd := by unfold Cpd; positivity
  have hC0 : 0 < C0 := by
    have : 0 < (18 + lamPD * hB) * (8 * (2 / L)) := mul_pos (by nlinarith) (by positivity)
    simp only [C0]; linarith
  refine ⟨2 * C0 ^ 2 + 64000, by positivity, fun R hR hR1 => ?_⟩
  have hRB : hB < R := by linarith
  obtain ⟨M1, hM1⟩ := var_upper_main ωPD lamPD hlam R hR1 (Cpd * R)
    (fun y a ha1 ha2 hcov => pd_main_bound R hRB y a (Kcov R) ha1 ha2 hcov)
  refine ⟨M1, fun M hM => le_trans (hM1 M hM) ?_⟩
  have e : (18 + lamPD * hB) * (8 * (2 * R / L)) + Cpd * R = C0 * R := by
    simp only [C0]; ring
  rw [e]
  have hsq : R * Real.sqrt R ≤ R ^ 2 := by
    have : Real.sqrt R ≤ R := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith
  nlinarith

/-- **Exact order of the critical case.** The period-doubling Σ7 laminate (`|λ₂| = 1`) has
`σ²(R) ≤ C R²` for all large `R`, and `σ²(R) ≥ c R²` along arbitrarily large `R` for every
choice of the mean `μ`: the variance grows exactly like `R²` (no logarithm). -/
theorem periodDoubling_variance_order :
    ∃ c > 0, ∃ C > 0,
      (∀ R : ℝ, 2 * hB ≤ R → 1 ≤ R → ∃ M1 : ℝ, ∀ M ≥ M1,
        boxSpatialVar (Sigma7Packing ωPD) M R (lamPD * ∫ t in (-R)..R, chordLen R t) ≤ C * R ^ 2) ∧
      (∀ R0 : ℝ, ∃ R ≥ R0, ∀ μ : ℝ, ∃ M1 : ℝ, ∀ M ≥ M1,
        c * R ^ 2 ≤ boxSpatialVar (Sigma7Packing ωPD) M R μ) := by
  obtain ⟨c, hc, hlow⟩ := pd_variance_lower_seq
  obtain ⟨C, hC, hup⟩ := periodDoubling_variance_sharp
  exact ⟨c, hc, C, hC, hup, hlow⟩

end

end TorquatoStillinger
