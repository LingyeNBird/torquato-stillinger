module

public import TorquatoStillinger.Pisot.PisotRate
public import TorquatoStillinger.Pisot.FibRate

@[expose] public section


/-!
# Rates with logarithmic second-order discrepancy (Fibonacci)

If the `W`-windows grow at most like `C (1 + log ℓ)`, the vertical part is `O(R^{3/4} log R)` and
`σ²(R) = O(R^{3/2} log² R)`. For Fibonacci the hypothesis follows from `SF_window_log` through the
exact identity of `Reduction` (`W - W̄` = `-h₀(S - S̄)` + telescoping terms).
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-! ### `(1 + log x)/x` is decreasing on `[1, ∞)` -/

lemma one_add_log_le (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    1 + Real.log b ≤ (1 + Real.log a) * (b / a) := by
  have ha0 : 0 < a := by linarith
  have ht : 1 ≤ b / a := by rw [le_div_iff₀ ha0]; linarith
  have h1 : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div (by linarith) ha0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  nlinarith

/-! ### Vertical part with a logarithmic loss -/

set_option maxHeartbeats 4000000 in
theorem vertical_rate_log (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (H : VertHyp ω lam)
    (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hWl : ∀ (n0 : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
      |∑ i ∈ range ℓ, (mL lam (ω (n0 + i)) - H.S (n0 + i + 1) * blockHeight (ω (n0 + i)) - H.Wbar)| ≤
        Cw * (1 + Real.log ℓ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ R ≥ R0, ∀ (y : ℝ) (a : ℤ) (K : ℕ),
      blockBaseY ω a ≤ y - R → y + R ≤ blockBaseY ω (a + K) →
      |∑ i ∈ range K, epsBlk ω lam R y (a + i)| ≤ C * Real.sqrt (Real.sqrt R) ^ 3 * (2 + Real.log R) := by
  have hL := L_pos; have hAp := hA_pos; have hBp := hB_pos
  have hBs : 0 ≤ H.Bs := le_trans (abs_nonneg _) (H.hSb 0)
  have hB1 : 0 ≤ H.B1 := le_trans (abs_nonneg _) (H.hB1 0 0)
  have hhb := H.hbar_pos
  set g := 2 / L with hg
  have hg0 : 0 < g := by positivity
  set X1 := (18 + lam * hB) + H.Bs
  set X2 := (18 * hB + lam * hB ^ 2) + H.Bs * hB
  set CW := 18 * hB + lam * hB ^ 2 + H.Bs * hB + |H.Wbar|
  have hX1 : 0 ≤ X1 := by positivity
  have hX2 : 0 ≤ X2 := by positivity
  have hCW : 0 ≤ CW := by positivity
  set C := X1 * (2 * g) + X2 * (4 * g) + 6 * g * (2 * Cw / hA + 2 * CW) +
    |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, max 1 (max (16 * hB ^ 2) (4 * hB)), le_max_left _ _, ?_⟩
  intro R hR y a K ha hK
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR16 : 16 * hB ^ 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR4 : 4 * hB ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hR0 : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  set Λ := 2 + Real.log R with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  set q := Real.sqrt (Real.sqrt R) with hq
  have hsR : Real.sqrt R = q ^ 2 := by rw [hq, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hRq : R = q ^ 4 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, ← hsR, Real.sq_sqrt hR0.le]
  have hq1 : 1 ≤ q := by
    rw [hq, Real.one_le_sqrt, Real.one_le_sqrt]; exact hR1
  have hq0 : 0 < q := by linarith
  have hq3 : q ≤ q ^ 3 := by nlinarith
  have hq2 : 4 * hB ≤ q ^ 2 := by
    rw [← hsR]
    rw [show 4 * hB = Real.sqrt ((4 * hB) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hq2R : q ^ 2 ≤ R := by rw [← hsR]; rw [Real.sqrt_le_left]; nlinarith; linarith
  set τ := 1 / (2 * q) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hD : hB ≤ τ ^ 2 * R := by
    rw [hτ, hRq]
    have : (1 / (2 * q)) ^ 2 * q ^ 4 = q ^ 2 / 4 := by field_simp; ring
    rw [this]; linarith
  set ℓ0 := ⌈q ^ 2⌉₊
  have hℓ0q1 : q ^ 2 ≤ (ℓ0 : ℝ) := Nat.le_ceil _
  have hℓ01 : (1 : ℝ) ≤ ℓ0 := le_trans (by nlinarith) hℓ0q1
  have hℓ0q : (ℓ0 : ℝ) ≤ 2 * q ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ q ^ 2 by positivity)
    nlinarith
  set Λ0 := 1 + Real.log ℓ0
  have hΛ0 : Λ0 ≤ Λ := by
    have h1 : Real.log ℓ0 ≤ Real.log (2 * R) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (by norm_num) hR0.ne'] at h1
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    simp only [Λ0, hΛ]; linarith
  have hΛ00 : 0 ≤ Λ0 := by have := Real.log_nonneg hℓ01; simp only [Λ0]; linarith
  set ε := Cw * Λ0 / ℓ0
  have hε : 0 ≤ ε := by positivity
  have hℓ0 : ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ →
      |∑ i ∈ range ℓ, (mL lam (ω (n0 + i)) - H.S (n0 + i + 1) * blockHeight (ω (n0 + i)) - H.Wbar)| ≤
        ε * ℓ := by
    intro n0 ℓ hℓ
    have hℓr : (ℓ0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hℓ1 : 1 ≤ ℓ := by exact_mod_cast le_trans hℓ01 hℓr
    refine le_trans (hWl n0 ℓ hℓ1) ?_
    have := one_add_log_le ℓ0 ℓ hℓ01 hℓr
    have e : ε * ℓ = Cw * (Λ0 * (ℓ / ℓ0)) := by simp only [ε]; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left this hCw
  refine le_trans (vertical_packing ω lam hlam H ε hε ℓ0 hℓ0 τ R hτ0 hτ1 hR0 hD hR4 y a K ha hK) ?_
  have hexp : X1 * (2 * (2 * g * τ * R)) + X2 * (2 * (g / τ)) +
      3 * (g / τ) * (ε * (2 * R / hA) + ℓ0 * CW) +
      |H.Wbar| * (2 * (2 * g * τ * R) + 2 * hB * (g / τ) + 3 * H.B1 * (g / τ)) / H.hbar =
      X1 * (2 * g) * q ^ 3 + X2 * (4 * g) * q + 6 * g * q * (2 * (ε * q ^ 4) / hA + ℓ0 * CW) +
      |H.Wbar| * (2 * g * q ^ 3 + 4 * hB * g * q + 6 * H.B1 * g * q) / H.hbar := by
    rw [hτ, hRq]; field_simp; ring
  have e0 : (18 + lam * hB + H.Bs) * (2 * (2 * (2 / L) * τ * R)) +
      (18 * hB + lam * hB ^ 2 + H.Bs * hB) * (2 * (2 / L / τ)) +
      3 * (2 / L / τ) * (ε * (2 * R / hA) + ↑ℓ0 * (18 * hB + lam * hB ^ 2 + H.Bs * hB + |H.Wbar|)) +
      |H.Wbar| * (2 * (2 * (2 / L) * τ * R) + 2 * hB * (2 / L / τ) + 3 * H.B1 * (2 / L / τ)) / H.hbar =
      X1 * (2 * (2 * g * τ * R)) + X2 * (2 * (g / τ)) +
      3 * (g / τ) * (ε * (2 * R / hA) + ℓ0 * CW) +
      |H.Wbar| * (2 * (2 * g * τ * R) + 2 * hB * (g / τ) + 3 * H.B1 * (g / τ)) / H.hbar := rfl
  rw [e0, hexp]
  have hεq : ε * q ^ 4 ≤ Cw * Λ * q ^ 2 := by
    have h1 : ε * q ^ 4 = Cw * Λ0 * (q ^ 4 / ℓ0) := by simp only [ε]; ring
    have h2 : q ^ 4 / ℓ0 ≤ q ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [h1]
    calc Cw * Λ0 * (q ^ 4 / ℓ0) ≤ Cw * Λ0 * q ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ Cw * Λ * q ^ 2 := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ0 hCw) (by positivity)
  have q3 : 0 ≤ q ^ 3 := by positivity
  have a1 : X1 * (2 * g) * q ^ 3 ≤ X1 * (2 * g) * q ^ 3 * Λ := by nlinarith [mul_nonneg (mul_nonneg hX1 hg0.le) q3]
  have a2 : X2 * (4 * g) * q ≤ X2 * (4 * g) * q ^ 3 * Λ := by
    have : X2 * (4 * g) * q ≤ X2 * (4 * g) * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
    nlinarith [mul_nonneg (mul_nonneg hX2 hg0.le) q3]
  have a3 : 6 * g * q * (2 * (ε * q ^ 4) / hA + ℓ0 * CW) ≤ 6 * g * (2 * Cw / hA + 2 * CW) * q ^ 3 * Λ := by
    have h1 : 2 * (ε * q ^ 4) / hA ≤ 2 * (Cw * Λ * q ^ 2) / hA :=
      div_le_div_of_nonneg_right (by linarith) hAp.le
    have h2 : (ℓ0 : ℝ) * CW ≤ 2 * q ^ 2 * CW := mul_le_mul_of_nonneg_right hℓ0q hCW
    have h3 : 2 * q ^ 2 * CW ≤ 2 * q ^ 2 * CW * Λ := by nlinarith [mul_nonneg (sq_nonneg q) hCW]
    have h6 : 0 ≤ 6 * g * q := by positivity
    calc _ ≤ 6 * g * q * (2 * (Cw * Λ * q ^ 2) / hA + 2 * q ^ 2 * CW * Λ) :=
          mul_le_mul_of_nonneg_left (by linarith) h6
      _ = _ := by field_simp
  have a4 : |H.Wbar| * (2 * g * q ^ 3 + 4 * hB * g * q + 6 * H.B1 * g * q) / H.hbar ≤
      |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar * q ^ 3 * Λ := by
    have b : |H.Wbar| * (2 * g * q ^ 3 + 4 * hB * g * q + 6 * H.B1 * g * q) / H.hbar ≤
        |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar * q ^ 3 := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hhb.le
      have h1 : 4 * hB * g * q ≤ 4 * hB * g * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
      have h2 : 6 * H.B1 * g * q ≤ 6 * H.B1 * g * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
      have := abs_nonneg H.Wbar
      nlinarith
    have : 0 ≤ |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar * q ^ 3 := by positivity
    nlinarith
  have : C * q ^ 3 * Λ = X1 * (2 * g) * q ^ 3 * Λ + X2 * (4 * g) * q ^ 3 * Λ +
      6 * g * (2 * Cw / hA + 2 * CW) * q ^ 3 * Λ +
      |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar * q ^ 3 * Λ := by simp only [C]; ring
  rw [this]; linarith

/-- **Variance with logarithmic loss.** -/
theorem var_rate_log (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (H : VertHyp ω lam)
    (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hWl : ∀ (n0 : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
      |∑ i ∈ range ℓ, (mL lam (ω (n0 + i)) - H.S (n0 + i + 1) * blockHeight (ω (n0 + i)) - H.Wbar)| ≤
        Cw * (1 + Real.log ℓ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, ∀ R ≥ R0, ∃ M1 : ℝ, ∀ M ≥ M1,
      boxSpatialVar (Sigma7Packing ω) M R (lam * ∫ t in (-R)..R, chordLen R t) ≤
        C * (R * Real.sqrt R) * (2 + Real.log R) ^ 2 := by
  obtain ⟨C, hC, R0, hR01, hv⟩ := vertical_rate_log ω lam hlam H Cw hCw hWl
  refine ⟨2 * C ^ 2 + 16000, by positivity, R0, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans hR01 hR
  obtain ⟨M1, hM1⟩ := var_upper_eps ω lam R hR1 (C * Real.sqrt (Real.sqrt R) ^ 3 * (2 + Real.log R))
    (fun y a ha1 _ hcov => hv R hR y a (Kcov R) ha1 hcov)
  refine ⟨M1, fun M hM => le_trans (hM1 M hM) ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have h6 : Real.sqrt (Real.sqrt R) ^ 6 = R * Real.sqrt R := by
    rw [show Real.sqrt (Real.sqrt R) ^ 6 = (Real.sqrt (Real.sqrt R) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), show Real.sqrt R ^ 3 = Real.sqrt R ^ 2 * Real.sqrt R by ring,
      Real.sq_sqrt hR0]
  have hl : 2 ≤ 2 + Real.log R := by have := Real.log_nonneg hR1; linarith
  have hRR : 0 ≤ R * Real.sqrt R := by positivity
  rw [show 2 * (C * Real.sqrt (Real.sqrt R) ^ 3 * (2 + Real.log R)) ^ 2 =
    2 * C ^ 2 * Real.sqrt (Real.sqrt R) ^ 6 * (2 + Real.log R) ^ 2 by ring, h6]
  have : 64000 * (R * Real.sqrt R) ≤ 16000 * (R * Real.sqrt R) * (2 + Real.log R) ^ 2 := by
    have : (4 : ℝ) ≤ (2 + Real.log R) ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-! ### Quantitative reduction `S`-windows ⇒ `W`-windows -/

section reduction
variable (ω : ℤ → Bool) (lam : ℝ) (S : ℤ → ℝ) (hS : ∀ n, S (n + 1) = S n + psiL lam (ω n)) (B : ℝ)
  (hSb : ∀ n, |S n| ≤ B) (hne : psiL lam false ≠ psiL lam true) (Sbar : ℝ)
  (hU : ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ → |∑ i ∈ range ℓ, (S (n0 + i) - Sbar)| ≤ ε * ℓ)

lemma vhb_S : (vertHyp_of_bounded_uniform ω lam S hS B hSb hne Sbar hU).S = S := rfl

lemma vhb_Wbar : (vertHyp_of_bounded_uniform ω lam S hS B hSb hne Sbar hU).Wbar =
    coef0 (psiL lam) (mL lam) - coef1 (psiL lam) blockHeight * coef0 (psiL lam) (fun x => psiL lam x ^ 2) / 2 -
      coef0 (psiL lam) blockHeight * Sbar := rfl

include hS hSb hne in
/-- `W`-windows are controlled by `S`-windows plus a constant. -/
lemma W_window_of_S (f : ℕ → ℝ) (hf : ∀ (n0 : ℤ) (ℓ : ℕ), |∑ i ∈ range ℓ, (S (n0 + i) - Sbar)| ≤ f ℓ) :
    ∀ (n0 : ℤ) (ℓ : ℕ), |∑ i ∈ range ℓ, (mL lam (ω (n0 + i)) - S (n0 + i + 1) * blockHeight (ω (n0 + i)) -
      (coef0 (psiL lam) (mL lam) - coef1 (psiL lam) blockHeight * coef0 (psiL lam) (fun x => psiL lam x ^ 2) / 2 -
        coef0 (psiL lam) blockHeight * Sbar))| ≤
      |coef0 (psiL lam) blockHeight| * f ℓ +
        (2 * |coef1 (psiL lam) (mL lam) - coef1 (psiL lam) blockHeight * coef1 (psiL lam) (fun x => psiL lam x ^ 2) / 2| * B +
          |coef1 (psiL lam) blockHeight| * B ^ 2) := by
  set ψ := psiL lam
  set h0 := coef0 ψ blockHeight; set h1 := coef1 ψ blockHeight
  set m0 := coef0 ψ (mL lam); set m1 := coef1 ψ (mL lam)
  set p0 := coef0 ψ (fun x => ψ x ^ 2); set p1 := coef1 ψ (fun x => ψ x ^ 2)
  have hh : ∀ x, blockHeight x = h0 + h1 * ψ x := letter_decomp ψ _ hne
  have hm : ∀ x, mL lam x = m0 + m1 * ψ x := letter_decomp ψ _ hne
  have hp : ∀ x, ψ x ^ 2 = p0 + p1 * ψ x := letter_decomp ψ (fun x => ψ x ^ 2) hne
  have hψn : ∀ n, ψ (ω n) = S (n + 1) - S n := fun n => by rw [hS]; ring
  set c1 := m1 - h1 * p1 / 2
  set Wbar := m0 - h1 * p0 / 2 - h0 * Sbar
  have hWid : ∀ n : ℤ, mL lam (ω n) - S (n + 1) * blockHeight (ω n) - Wbar =
      -h0 * (S (n + 1) - Sbar) + c1 * (S (n + 1) - S n) - h1 / 2 * (S (n + 1) ^ 2 - S n ^ 2) := by
    intro n
    have e1 := hm (ω n); have e2 := hh (ω n); have e3 := hp (ω n)
    have e4 : ψ (ω n) = S (n + 1) - S n := hψn n
    simp only [c1, Wbar]
    linear_combination e1 - S (n + 1) * e2 - (h1 / 2) * e3 +
      (m1 - h1 * p1 / 2 - S (n + 1) * h1 + (h1 / 2) * (ψ (ω n) + (S (n + 1) - S n))) * e4
  intro n0 ℓ
  simp_rw [hWid]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have t1 : ∑ i ∈ range ℓ, (S (n0 + ↑i + 1) - Sbar) = ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar) := by
    apply sum_congr rfl; intro i _; congr 2; ring
  have t2 : ∑ i ∈ range ℓ, (S (n0 + ↑i + 1) - S (n0 + ↑i)) = S (n0 + ℓ) - S n0 :=
    window_eq_prim (fun n => S (n + 1) - S n) S (fun n => by ring) n0 ℓ
  have t3 : ∑ i ∈ range ℓ, (S (n0 + ↑i + 1) ^ 2 - S (n0 + ↑i) ^ 2) = S (n0 + ℓ) ^ 2 - S n0 ^ 2 :=
    window_eq_prim (fun n => S (n + 1) ^ 2 - S n ^ 2) (fun n => S n ^ 2) (fun n => by ring) n0 ℓ
  rw [t1, t2, t3]
  have u1 : |-h0 * ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar)| ≤ |h0| * f ℓ := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left (hf _ _) (abs_nonneg _)
  have u2 : |c1 * (S (n0 + ℓ) - S n0)| ≤ 2 * |c1| * B := by
    rw [abs_mul]; have := abs_sub (S (n0 + ℓ)) (S n0)
    have := hSb (n0 + ℓ); have := hSb n0; nlinarith [abs_nonneg c1]
  have u3 : |h1 / 2 * (S (n0 + ℓ) ^ 2 - S n0 ^ 2)| ≤ |h1| * B ^ 2 := by
    rw [abs_mul, abs_div, abs_two]
    have a1 : S (n0 + ℓ) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb _) 2
    have a2 : S n0 ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb _) 2
    have : |S (n0 + ℓ) ^ 2 - S n0 ^ 2| ≤ 2 * B ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (S (n0 + ℓ)), sq_nonneg (S n0)]
    have := abs_nonneg h1
    nlinarith
  have := abs_add_le (-h0 * ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar) + c1 * (S (n0 + ℓ) - S n0))
    (-(h1 / 2 * (S (n0 + ℓ) ^ 2 - S n0 ^ 2)))
  have := abs_add_le (-h0 * ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar)) (c1 * (S (n0 + ℓ) - S n0))
  rw [abs_neg] at *
  rw [sub_eq_add_neg]; linarith

end reduction

/-! ### Fibonacci -/

/-- **Fibonacci laminate: `σ²(R) = O(R^{3/2} log² R)`.** -/
theorem fibonacci_variance_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, ∀ R ≥ R0, ∃ M1 : ℝ, ∀ M ≥ M1,
      boxSpatialVar (Sigma7Packing omegaF) M R (lamF * ∫ t in (-R)..R, chordLen R t) ≤
        C * (R * Real.sqrt R) * (2 + Real.log R) ^ 2 := by
  obtain ⟨Sbar, A, hA, hlog⟩ := SF_window_log
  -- all windows (including `ℓ = 0`)
  have hf : ∀ (n0 : ℤ) (ℓ : ℕ), |∑ i ∈ range ℓ, (SF (n0 + i) - Sbar)| ≤ A * (1 + Real.log ℓ) := by
    intro n0 ℓ
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; simp; positivity
    · exact hlog n0 ℓ h
  -- qualitative uniform means
  have hU : ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ →
      |∑ i ∈ range ℓ, (SF (n0 + i) - Sbar)| ≤ ε * ℓ := by
    intro ε hε
    refine ⟨⌈(3 * A / ε) ^ 2⌉₊ + 1, fun n0 ℓ hℓ => le_trans (hf n0 ℓ) ?_⟩
    have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
    have hℓbig : (3 * A / ε) ^ 2 ≤ (ℓ : ℝ) := by
      have := Nat.le_ceil ((3 * A / ε) ^ 2)
      have : ((⌈(3 * A / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      push_cast at this; linarith
    set s := Real.sqrt ℓ
    have hs : s ^ 2 = ℓ := Real.sq_sqrt (by linarith)
    have hs1 : 1 ≤ s := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hℓ1
    have hlogs : Real.log ℓ ≤ 2 * s := by
      have h1 : Real.log ℓ = 2 * Real.log s := by
        rw [← hs, Real.log_pow]; push_cast; ring
      have := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
      linarith
    have h3A : 3 * A ≤ ε * s := by
      have : 3 * A / ε ≤ s := by
        rw [show 3 * A / ε = Real.sqrt ((3 * A / ε) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt hℓbig
      rw [div_le_iff₀ hε] at this; linarith
    calc A * (1 + Real.log ℓ) ≤ A * (3 * s) := mul_le_mul_of_nonneg_left (by linarith) hA
      _ = (3 * A) * s := by ring
      _ ≤ (ε * s) * s := mul_le_mul_of_nonneg_right h3A (by linarith)
      _ = ε * ℓ := by rw [← hs]; ring
  set H := vertHyp_of_bounded_uniform omegaF lamF SF SF_succ (2 * PF + BpreF) SF_bounded psF_ne Sbar hU
  have hW := W_window_of_S omegaF lamF SF SF_succ (2 * PF + BpreF) SF_bounded psF_ne Sbar
    (fun ℓ => A * (1 + Real.log ℓ)) hf
  set D := 2 * |coef1 (psiL lamF) (mL lamF) - coef1 (psiL lamF) blockHeight *
    coef1 (psiL lamF) (fun x => psiL lamF x ^ 2) / 2| * (2 * PF + BpreF) +
      |coef1 (psiL lamF) blockHeight| * (2 * PF + BpreF) ^ 2
  have hD : 0 ≤ D := by have := PF_nonneg; have := BpreF_nonneg; positivity
  set Cw := |coef0 (psiL lamF) blockHeight| * A + D
  have hCw : 0 ≤ Cw := by positivity
  have hWl : ∀ (n0 : ℤ) (ℓ : ℕ), 1 ≤ ℓ →
      |∑ i ∈ range ℓ, (mL lamF (omegaF (n0 + i)) - H.S (n0 + i + 1) * blockHeight (omegaF (n0 + i)) - H.Wbar)| ≤
        Cw * (1 + Real.log ℓ) := by
    intro n0 ℓ hℓ
    refine le_trans (hW n0 ℓ) ?_
    have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ)
    simp only [Cw]
    nlinarith [abs_nonneg (coef0 (psiL lamF) blockHeight)]
  exact var_rate_log omegaF lamF lamF_nonneg H Cw hCw hWl

end

end TorquatoStillinger
