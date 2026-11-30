module

public import TorquatoStillinger.Laminate3DQ2.Model

@[expose] public section


/-!
# The Pisot laminate `a ↦ aaab, b ↦ ab` is not hyperuniform in three dimensions

`λ₁ = 2 + √2`, `λ₂ = 2 - √2 ≈ 0.586`, just above the conjectured threshold
`λ₁^{-1/2} ≈ 0.541`. Along `R = λ₁^K R₀` the vertical part of the variance is
`≳ λ₁^{4K} λ₂^{2K} = R^{4 + 2β}` with `4 + 2β ≈ 3.13 > 3`. Unlike the `a⁵b/ab` case, the
`R^{7/2}` in-plane bound is not enough here; the in-plane errors are controlled by **Kendall's
bound** for the periodic Σ7 plane (`plane_bound_lin`, `O(ρ)` per plane), giving `O(R³)`.
The ratio grows like `(λ₁ λ₂²)^K = (4 - 2√2)^K`.
-/

namespace TorquatoStillinger.Q2

noncomputable section

open Finset

/-- `q = λ₁ λ₂² = 4 - 2√2 > 1`. -/
lemma q_gt_one : 1 < lamA * lamB ^ 2 := by
  have hs := s2_bounds; have h2 := s2_sq
  have : lamA * lamB ^ 2 = 4 - 2 * s2 := by
    unfold lamA lamB
    have h3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, h2]
    nlinarith
  rw [this]; linarith [hs.2]

set_option maxHeartbeats 8000000 in
/-- **The 3D laminate stacked by `a ↦ aaab, b ↦ ab` is not hyperuniform.** -/
theorem lam3D_not_hyperuniform : ¬ IsHyperuniform3 lam3D := by
  rintro ⟨μ, hHU⟩
  obtain ⟨C, hC, C', hC', hplane⟩ := plane_bound_lin
  obtain ⟨R0, hR0⟩ := hHU 1 one_pos
  have hL := L_pos; have hla := laP_pos; have hR0P := R0P_pos; have hk := kap2_pos
  have hA3 := lamA_gt; have hB0 := lamB_pos; have hT7 := T7_pos
  have hs := s2_bounds
  -- constants
  have h42 : 0 < 4 + 2 * s2 := by linarith [hs.1]
  set c1 : ℝ := kap2 ^ 2 * (4 + 2 * s2) ^ 2 / (16 * lamA ^ 3 * laP ^ 2) with hc1
  have hc1p : 0 < c1 :=
    div_pos (mul_pos (pow_pos hk 2) (pow_pos h42 2))
      (mul_pos (mul_pos (by norm_num) (pow_pos lamA_pos 3)) (pow_pos hla 2))
  set K1 : ℝ := (9 * (C + C') + 1) * R0P ^ 3 with hK1
  -- choose the level
  obtain ⟨Ka, hKa⟩ := pow_unbounded_of_one_lt (K1 / c1) q_gt_one
  obtain ⟨Kb, hKb⟩ := pow_unbounded_of_one_lt (max R0 1 / R0P) (show (1 : ℝ) < lamA by linarith)
  set K := max Ka Kb
  set X := lamA ^ K with hXd
  set Y := lamB ^ K with hYd
  set R := X * R0P with hRd
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith)
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := pow_pos hB0 K
  have hRbig : max R0 1 ≤ R := by
    have : lamA ^ Kb ≤ X := pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hR0P] at hKb
    rw [hRd]; nlinarith
  have hRR0 : R0 ≤ R := le_trans (le_max_left _ _) hRbig
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) hRbig
  have hq : K1 / c1 < X * Y ^ 2 := by
    have : (lamA * lamB ^ 2) ^ K = X * Y ^ 2 := by rw [mul_pow, hXd, hYd, ← pow_mul, ← pow_mul, mul_comm 2 K]
    rw [← this]
    exact lt_of_lt_of_le hKa (pow_le_pow_right₀ q_gt_one.le (le_max_left _ _))
  -- the box
  set P := lamA ^ (K + 3)
  set M0 := max (max L T7) (4 * (P * laP))
  obtain ⟨M, hM, hvar⟩ := hR0 R hRR0 M0
  have hML : L ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMT : T7 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2 : 4 * (P * laP) ≤ M := le_trans (le_max_right _ _) hM
  have hMpos : 0 < M := by linarith
  set B := ⌈M + X * (10 * laP + 4) + R⌉₊
  have hB : M + X * (10 * laP + 4) + R ≤ B := Nat.le_ceil _
  have hB1 : M + R ≤ B := by nlinarith
  have hB2 : M + lamA ^ K * (10 * laP + 4) ≤ B := by rw [← hXd]; nlinarith
  -- in-plane errors (Kendall)
  set Bh := C * R + C'
  have hpl : ∀ ρ, 0 ≤ ρ → ρ ≤ R → boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤ Bh := by
    intro ρ h1 h2
    have := hplane ρ h1 M hML hMT
    have : C * ρ ≤ C * R := mul_le_mul_of_nonneg_left h2 hC.le
    simp only [Bh]; linarith
  have hlow := boxVar3_lower M R (μ R) Bh hMpos (by linarith) B hB1 hpl
  -- vertical part
  have hvert := vert_box_lower K kap2 (μ R) M B hM2 hB2
  rw [← hXd, ← hYd] at hvert
  set D := Y * X ^ 2 * ((4 + 2 * s2) * X + s2) with hDd
  have hD : (4 + 2 * s2) * X ^ 3 * Y ≤ D := by
    rw [hDd]; have : 0 ≤ Y * X ^ 2 * s2 := mul_nonneg (mul_nonneg hY0.le (sq_nonneg X)) s2_pos.le
    nlinarith
  have hD0 : 0 ≤ (4 + 2 * s2) * X ^ 3 * Y := mul_nonneg (mul_nonneg h42.le (pow_nonneg hX0.le 3)) hY0.le
  have hPX : lamA ^ (K + 3) = X * lamA ^ 3 := by rw [hXd, pow_add]
  have hvert2 : c1 * X ^ 4 * Y ^ 2 * 2 ≤ 1 / (2 * M) * ∫ y in (-M)..M, (kap2 * Svert R B y - μ R) ^ 2 := by
    refine le_trans ?_ hvert
    rw [hPX, hc1]
    have hl3 : 0 < lamA ^ 3 := pow_pos lamA_pos 3
    have hD2 : ((4 + 2 * s2) * X ^ 3 * Y) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hD0 hD 2
    have e : kap2 ^ 2 * (4 + 2 * s2) ^ 2 / (16 * lamA ^ 3 * laP ^ 2) * X ^ 4 * Y ^ 2 * 2 =
        kap2 ^ 2 * ((4 + 2 * s2) * X ^ 3 * Y) ^ 2 / (8 * (X * lamA ^ 3 * laP) * (X * laP)) := by
      field_simp; ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hD2 (by positivity)
  -- in-plane error is `O(R³)`
  have hBh : (2 * R + 1) ^ 2 * Bh ≤ 9 * (C + C') * R ^ 3 := by
    have h1 : (2 * R + 1) ^ 2 ≤ 9 * R ^ 2 := by nlinarith
    have h2 : Bh ≤ (C + C') * R := by simp only [Bh]; nlinarith
    have h3 : 0 ≤ Bh := by simp only [Bh]; positivity
    calc (2 * R + 1) ^ 2 * Bh ≤ 9 * R ^ 2 * ((C + C') * R) := mul_le_mul h1 h2 h3 (by positivity)
      _ = 9 * (C + C') * R ^ 3 := by ring
  -- compare with `R³`
  have hkey : 9 * (C + C') * R ^ 3 + R ^ 3 < c1 * X ^ 4 * Y ^ 2 := by
    rw [div_lt_iff₀ hc1p] at hq
    have eR : R ^ 3 = X ^ 3 * R0P ^ 3 := by rw [hRd]; ring
    have hX3 : 0 < X ^ 3 := by positivity
    have : X ^ 3 * K1 < X ^ 3 * (X * Y ^ 2 * c1) := mul_lt_mul_of_pos_left hq hX3
    rw [eR]
    have e1 : 9 * (C + C') * (X ^ 3 * R0P ^ 3) + X ^ 3 * R0P ^ 3 = X ^ 3 * K1 := by rw [hK1]; ring
    have e2 : X ^ 3 * (X * Y ^ 2 * c1) = c1 * X ^ 4 * Y ^ 2 := by ring
    linarith
  -- conclude
  have : R ^ 3 < boxVar3 lam3D M R (μ R) := by nlinarith
  linarith

end

end TorquatoStillinger.Q2
