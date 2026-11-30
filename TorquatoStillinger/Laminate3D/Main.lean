module

public import TorquatoStillinger.Laminate3D.Model

@[expose] public section


/-!
# A Pisot laminate that is not hyperuniform in three dimensions

The 3D layered point set `lam3D` stacks copies of the periodic Σ7 laminate at the heights of the
fixed point of the **Pisot** substitution `a ↦ aaaaab, b ↦ ab` (`λ₂ = 3 - √5 ≈ 0.76`, pure point
spectrum). It is **not** hyperuniform: along `R = λ₁^K R₀`,

  `σ²(R) ≳ λ₁^{4K} λ₂^{2K} = R^{4 + 2β}`, `4 + 2β ≈ 3.67 > 3`,

while the in-plane errors contribute only `O(R^{7/2})`. In two dimensions every Pisot laminate is
hyperuniform, so the threshold depends on the dimension (`|λ₂| < λ₁^{1 - d/2}`).
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- `q = √λ₁ λ₂² > 1` (equivalently `λ₁ λ₂⁴ = 4 λ₂³ > 1`). -/
lemma q_gt_one : 1 < Real.sqrt lamA * lamB ^ 2 := by
  have hs := s5_bounds; have h5 := s5_sq
  have hB0 := lamB_pos
  have hprod : lamA * lamB = 4 := by unfold lamA lamB; nlinarith
  have hcube : 1 < lamA * lamB ^ 4 := by
    have : lamA * lamB ^ 4 = 4 * lamB ^ 3 := by rw [show lamB ^ 4 = lamB * lamB ^ 3 by ring, ← mul_assoc, hprod]
    rw [this]; unfold lamB
    have : (76 : ℝ) / 100 < 3 - s5 := by linarith [hs.2]
    nlinarith [pow_lt_pow_left₀ this (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)]
  have hsq : (Real.sqrt lamA * lamB ^ 2) ^ 2 = lamA * lamB ^ 4 := by
    rw [mul_pow, Real.sq_sqrt lamA_pos.le]; ring
  have hx0 : 0 ≤ Real.sqrt lamA * lamB ^ 2 := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  by_contra h
  push_neg at h
  have : (Real.sqrt lamA * lamB ^ 2) ^ 2 ≤ 1 := by nlinarith [mul_le_mul h h hx0 zero_le_one]
  linarith

lemma sqrt_lamA_pow (K : ℕ) : Real.sqrt (lamA ^ K) = Real.sqrt lamA ^ K := by
  rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg lamA_pos.le K) (pow_nonneg (Real.sqrt_nonneg _) K),
    ← mul_pow, Real.mul_self_sqrt lamA_pos.le]

set_option maxHeartbeats 8000000 in
/-- **The 3D Pisot laminate is not hyperuniform.** -/
theorem lam3D_not_hyperuniform : ¬ IsHyperuniform3 lam3D := by
  rintro ⟨μ, hHU⟩
  obtain ⟨C, hC, Rp0, hRp01, C', hC', hplane⟩ := plane_bound
  obtain ⟨R0, hR0⟩ := hHU 1 one_pos
  have hL := L_pos; have hla := laP_pos; have hR0P := R0P_pos; have hk := kap2_pos
  have hA5 := lamA_gt; have hB0 := lamB_pos
  have hs := s5_bounds
  -- constants
  set c1 : ℝ := kap2 ^ 2 * (57 + 25 * s5) ^ 2 / (16 * lamA ^ 3 * laP ^ 2) with hc1
  have hc1p : 0 < c1 := by
    have h57 : 0 < 57 + 25 * s5 := by linarith [hs.1]
    exact div_pos (mul_pos (pow_pos hk 2) (pow_pos h57 2))
      (mul_pos (mul_pos (by norm_num) (pow_pos lamA_pos 3)) (pow_pos hla 2))
  set K1 : ℝ := 9 * (C + C') * (R0P ^ 3 * Real.sqrt R0P) + R0P ^ 3 with hK1
  -- choose the level
  obtain ⟨Ka, hKa⟩ := pow_unbounded_of_one_lt (K1 / c1) q_gt_one
  obtain ⟨Kb, hKb⟩ := pow_unbounded_of_one_lt (max (max R0 Rp0) 1 / R0P) (show (1 : ℝ) < lamA by linarith)
  set K := max Ka Kb
  set X := lamA ^ K with hXd
  set Y := lamB ^ K with hYd
  set R := X * R0P with hRd
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := pow_pos hB0 K
  have hRbig : max (max R0 Rp0) 1 ≤ R := by
    have : lamA ^ Kb ≤ X := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hR0P] at hKb
    rw [hRd]; nlinarith
  have hRR0 : R0 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hRbig
  have hRRp : Rp0 ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hRbig
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hRbig
  have hq : K1 / c1 < (Real.sqrt lamA * lamB ^ 2) ^ K := by
    have hq1 := q_gt_one
    exact lt_of_lt_of_le hKa (pow_le_pow_right₀ hq1.le (le_max_left _ _))
  -- the box
  set P := lamA ^ (K + 3)
  set M0 := max (R + L) (4 * (P * laP))
  obtain ⟨M, hM, hvar⟩ := hR0 R hRR0 M0
  have hM1 : R + L ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : 4 * (P * laP) ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : 0 < M := by linarith
  set B := ⌈M + X * (26 * laP + 6) + R⌉₊
  have hB : M + X * (26 * laP + 6) + R ≤ B := Nat.le_ceil _
  have hB1 : M + R ≤ B := by nlinarith
  have hB2 : M + lamA ^ K * (26 * laP + 6) ≤ B := by rw [← hXd]; nlinarith
  -- in-plane errors
  set Bh := C * (R * Real.sqrt R) + C'
  have hpl : ∀ ρ, 0 ≤ ρ → ρ ≤ R → boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤ Bh :=
    fun ρ h1 h2 => hplane R hRRp ρ h1 h2 M hM1
  have hlow := boxVar3_lower M R (μ R) Bh hMpos (by linarith) B hB1 hpl
  -- vertical part
  have hvert := vert_box_lower K kap2 (μ R) M B hM2 hB2
  rw [← hXd, ← hYd] at hvert
  set D := Y * X ^ 2 * ((57 + 25 * s5) * X + (1 + s5)) with hDd
  have h57 : 0 < 57 + 25 * s5 := by linarith [hs.1]
  have h15 : 0 < 1 + s5 := by linarith [hs.1]
  have hD : (57 + 25 * s5) * X ^ 3 * Y ≤ D := by
    rw [hDd]; have : 0 ≤ Y * X ^ 2 * (1 + s5) := mul_nonneg (mul_nonneg hY0.le (sq_nonneg X)) h15.le
    nlinarith
  have hD0 : 0 ≤ (57 + 25 * s5) * X ^ 3 * Y := mul_nonneg (mul_nonneg h57.le (pow_nonneg hX0.le 3)) hY0.le
  have hPX : lamA ^ (K + 3) = X * lamA ^ 3 := by rw [hXd, pow_add]
  have hvert2 : c1 * X ^ 4 * Y ^ 2 * 2 ≤ 1 / (2 * M) * ∫ y in (-M)..M, (kap2 * Svert R B y - μ R) ^ 2 := by
    refine le_trans ?_ hvert
    rw [hPX, hc1]
    have hl3 : 0 < lamA ^ 3 := pow_pos lamA_pos 3
    have hD2 : ((57 + 25 * s5) * X ^ 3 * Y) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hD0 hD 2
    have e : kap2 ^ 2 * (57 + 25 * s5) ^ 2 / (16 * lamA ^ 3 * laP ^ 2) * X ^ 4 * Y ^ 2 * 2 =
        kap2 ^ 2 * ((57 + 25 * s5) * X ^ 3 * Y) ^ 2 / (8 * (X * lamA ^ 3 * laP) * (X * laP)) := by
      field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hD2 (by positivity)
  -- in-plane error is `O(R^{7/2})`
  have hsR : 1 ≤ Real.sqrt R := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hR1
  have hBh : (2 * R + 1) ^ 2 * Bh ≤ 9 * (C + C') * (R ^ 3 * Real.sqrt R) := by
    have h1 : (2 * R + 1) ^ 2 ≤ 9 * R ^ 2 := by nlinarith
    have h2 : Bh ≤ (C + C') * (R * Real.sqrt R) := by
      simp only [Bh]; have : 1 ≤ R * Real.sqrt R := by nlinarith
      nlinarith
    have h3 : 0 ≤ Bh := by simp only [Bh]; positivity
    calc (2 * R + 1) ^ 2 * Bh ≤ 9 * R ^ 2 * ((C + C') * (R * Real.sqrt R)) :=
          mul_le_mul h1 h2 h3 (by positivity)
      _ = 9 * (C + C') * (R ^ 3 * Real.sqrt R) := by ring
  -- compare with `R³`
  have hsqrt : Real.sqrt R = Real.sqrt R0P * Real.sqrt lamA ^ K := by
    rw [hRd, mul_comm, Real.sqrt_mul hR0P.le, sqrt_lamA_pow]
  have hkey : 9 * (C + C') * (R ^ 3 * Real.sqrt R) + R ^ 3 < c1 * X ^ 4 * Y ^ 2 := by
    have hqK : (Real.sqrt lamA * lamB ^ 2) ^ K = Real.sqrt lamA ^ K * Y ^ 2 := by
      rw [mul_pow, hYd, ← pow_mul, ← pow_mul, mul_comm 2 K]
    rw [hqK, div_lt_iff₀ hc1p] at hq
    have hsl : 1 ≤ Real.sqrt lamA ^ K := one_le_pow₀ (by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith))
    -- `R³ √R = R0P³ √R0P X³ √λ₁^K` and `R³ = R0P³ X³`
    have eR3 : R ^ 3 * Real.sqrt R = X ^ 3 * Real.sqrt lamA ^ K * (R0P ^ 3 * Real.sqrt R0P) := by
      rw [hsqrt, hRd]; ring
    have eR : R ^ 3 = X ^ 3 * (R0P ^ 3) := by rw [hRd]; ring
    rw [eR3, eR]
    have hX4 : c1 * X ^ 4 * Y ^ 2 = X ^ 3 * (Real.sqrt lamA ^ K * Y ^ 2 * c1 * (X / Real.sqrt lamA ^ K)) := by
      field_simp
    -- `X ≥ √λ₁^K` since `X = (√λ₁^K)²`
    have hXs : X = (Real.sqrt lamA ^ K) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt lamA_pos.le, hXd]
    have hXge : Real.sqrt lamA ^ K ≤ X := by rw [hXs]; nlinarith
    have hX3 : 0 < X ^ 3 := by positivity
    have hT : K1 < Real.sqrt lamA ^ K * Y ^ 2 * c1 := hq
    have hsK : 0 < Real.sqrt lamA ^ K := by linarith
    -- `X³ (9(C+C') √λ₁^K R0P³√R0P + R0P³) ≤ X³ √λ₁^K K1 < X³ √λ₁^K · (√λ₁^K Y² c1) ≤ c1 X⁴ Y²`
    have hC0 : 0 ≤ 9 * (C + C') * (R0P ^ 3 * Real.sqrt R0P) := by positivity
    have h1 : X ^ 3 * Real.sqrt lamA ^ K * (R0P ^ 3 * Real.sqrt R0P) * (9 * (C + C')) + X ^ 3 * R0P ^ 3 ≤
        X ^ 3 * Real.sqrt lamA ^ K * K1 := by
      rw [hK1]
      have : X ^ 3 * R0P ^ 3 ≤ X ^ 3 * Real.sqrt lamA ^ K * R0P ^ 3 := by
        have := mul_le_mul_of_nonneg_left hsl (by positivity : (0 : ℝ) ≤ X ^ 3 * R0P ^ 3)
        nlinarith
      nlinarith
    have h2 : X ^ 3 * Real.sqrt lamA ^ K * K1 < X ^ 3 * Real.sqrt lamA ^ K * (Real.sqrt lamA ^ K * Y ^ 2 * c1) :=
      mul_lt_mul_of_pos_left hT (by positivity)
    have h3 : X ^ 3 * Real.sqrt lamA ^ K * (Real.sqrt lamA ^ K * Y ^ 2 * c1) ≤ c1 * X ^ 4 * Y ^ 2 := by
      have : Real.sqrt lamA ^ K * Real.sqrt lamA ^ K = X := by rw [hXs]; ring
      have e : X ^ 3 * Real.sqrt lamA ^ K * (Real.sqrt lamA ^ K * Y ^ 2 * c1) =
          X ^ 3 * (Real.sqrt lamA ^ K * Real.sqrt lamA ^ K) * Y ^ 2 * c1 := by ring
      rw [e, this]; nlinarith
    nlinarith
  -- conclude
  have : R ^ 3 < boxVar3 lam3D M R (μ R) := by
    have := hlow
    nlinarith
  linarith

end

end TorquatoStillinger
