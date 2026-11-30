module

public import TorquatoStillinger.Laminate3DGen.VertGen
public import TorquatoStillinger.Pisot.FibRate
public import TorquatoStillinger.NonPisot.BlockReduce

@[expose] public section


/-!
# The 3D Fibonacci laminate is hyperuniform

Planes at `Y n = blockBaseY omegaF n` (Fibonacci order of block heights `h_A, h_B`). Since there are
two letters, `h(x) = α + β ψ_F(x)`, so `Y n = α n + β S_F(n)` with the bounded first-order
discrepancy `S_F` (`SF_bounded`) whose windows grow logarithmically (`SF_window_log`). Then
`vert_gen` bounds the vertical part by `O(R log R) = o(R^{3/2})`, and the general criterion gives
hyperuniformity. Here `λ₂ = -1/φ ≈ -0.618`, inside the conjectured 3D threshold `λ₁^{-1/2} ≈ 0.786`.
-/

namespace TorquatoStillinger.Gen3

noncomputable section

open Finset

/-! ### A logarithmic estimate -/

lemma log_le_four_qrt {R : ℝ} (hR : 0 < R) : Real.log R ≤ 4 * Real.sqrt (Real.sqrt R) := by
  have h1 : Real.log R = 4 * Real.log (Real.sqrt (Real.sqrt R)) := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hR.le]; ring
  rw [h1]
  have hu : 0 < Real.sqrt (Real.sqrt R) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hR)
  have := Real.log_le_sub_one_of_pos hu
  linarith

lemma log_small (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R ≥ R₀, 1 + Real.log (K * R) ≤ c * Real.sqrt R := by
  set u₀ := (1 + |Real.log K| + 4) / c + 1
  have hu₀ : 1 ≤ u₀ := by
    have : 0 ≤ (1 + |Real.log K| + 4) / c := by positivity
    simp only [u₀]; linarith
  refine ⟨u₀ ^ 4, by nlinarith [one_le_pow₀ hu₀ (n := 4)], fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  set u := Real.sqrt (Real.sqrt R)
  have hsq : u ^ 2 = Real.sqrt R := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = R := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hsq, Real.sq_sqrt hR0.le]
  have huu : u₀ ≤ u := by
    by_contra h; push Not at h
    have : u ^ 4 < u₀ ^ 4 := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by norm_num)
    linarith
  rw [Real.log_mul hK.ne' hR0.ne', ← hsq]
  have hlog := log_le_four_qrt hR0
  have hlogK := le_abs_self (Real.log K)
  have hcu : (1 + |Real.log K| + 4) ≤ c * (u - 1) := by
    have : (1 + |Real.log K| + 4) / c ≤ u - 1 := by simp only [u₀] at huu; linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hu1 : 1 ≤ u := le_trans hu₀ huu
  have h1 : c * (u - 1) * u ≤ c * u ^ 2 := by nlinarith
  have h2 : (1 + |Real.log K| + 4) * u ≤ c * (u - 1) * u := mul_le_mul_of_nonneg_right hcu (by linarith)
  have h3 : 1 + |Real.log K| + 4 * u ≤ (1 + |Real.log K| + 4) * u := by
    have := abs_nonneg (Real.log K); nlinarith
  linarith

/-! ### Stability of `Svert` in the truncation -/

lemma Svert_stable (S : Stack) {R y : ℝ} (hR : 0 ≤ R) {B B' : ℕ} (hB : |y| + R < B) (hBB : B ≤ B') :
    Svert S R B y = Svert S R B' y := by
  unfold Svert
  refine Finset.sum_subset (fun n hn => by
    simp only [Finset.mem_Icc] at hn ⊢; constructor <;> omega) (fun n _ hn => ?_)
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  have hnB : (B : ℝ) < |(n : ℝ)| := by
    rcases hn with h | h
    · have : (n : ℝ) < -(B : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) B])]; linarith
    · have : (B : ℝ) < n := by exact_mod_cast h
      rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) B])]; exact this
  have h1 := S.abs_ge n
  have : R < |S.Y3 n - y| := by have := abs_sub_abs_le_abs_sub (S.Y3 n) y; linarith
  unfold Gz; rw [max_eq_right]
  have : R ^ 2 < (S.Y3 n - y) ^ 2 := by rw [← sq_abs (S.Y3 n - y)]; nlinarith
  linarith

/-! ### The Fibonacci stacking -/

lemma hB_lt_65' : hB < 65 / 10 := by
  rw [hB_eq, div_lt_iff₀ s7_pos]
  nlinarith only [s2_bounds.2, s3_bounds.1, s3_bounds.2, s7_bounds.1]

lemma psF_diff_neg : psF false - psF true < 0 := by
  rw [psF_true, psF_false]
  have hhA := hA_gt; have hhB := hB_gt; have hB2 := hB_lt_65'
  have hr := rF_bounds
  have hden : 0 < hA - lF * hB := den_F_pos
  have hlam : lamF * (hA - lF * hB) = 12 - 18 * lF := by unfold lamF; field_simp
  rw [lF_eq] at hlam hden
  -- `lamF (hB - hA) < 6`
  have key : (12 + 18 * rF) * (hB - hA) < 6 * (hA + rF * hB) := by nlinarith
  have hl : lamF * (hB - hA) < 6 := by
    have hden' : 0 < hA + rF * hB := by linarith
    have e : lamF = (12 + 18 * rF) / (hA + rF * hB) := by
      rw [eq_div_iff hden'.ne']; linarith
    rw [e, div_mul_eq_mul_div, div_lt_iff₀ hden']; linarith
  linarith

def betaF : ℝ := (hA - hB) / (psF false - psF true)
def alphaF : ℝ := hA - betaF * psF false

lemma height_rep (x : Bool) : blockHeight x = alphaF + betaF * psF x := by
  have hne : psF false - psF true ≠ 0 := psF_diff_neg.ne
  cases x
  · show hA = _; unfold alphaF; ring
  · show hB = _; unfold alphaF betaF; field_simp; ring

def YF (n : ℤ) : ℝ := blockBaseY omegaF n

lemma YF_rep (n : ℤ) : YF n = alphaF * n + betaF * SF n := by
  induction n using Int.induction_on with
  | zero => simp [YF, SF, primZ_zero]
  | succ k ih =>
    unfold YF at ih ⊢
    rw [blockBaseY_succ, ih, SF_succ, height_rep]
    show _ = _ + betaF * (SF k + psF (omegaF k)); push_cast; ring
  | pred k ih =>
    unfold YF at ih ⊢
    have h1 := blockBaseY_succ omegaF (-(k : ℤ) - 1)
    have h2 := SF_succ (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at h1 h2
    rw [height_rep] at h1
    have h2' : SF (-(k : ℤ)) = SF (-(k : ℤ) - 1) + psF (omegaF (-(k : ℤ) - 1)) := h2
    have h3 : betaF * SF (-(k : ℤ)) = betaF * SF (-(k : ℤ) - 1) + betaF * psF (omegaF (-(k : ℤ) - 1)) := by
      rw [h2']; ring
    push_cast at ih ⊢
    linarith

lemma blockHeight_ge_one' (b : Bool) : 1 ≤ blockHeight b := by
  cases b
  · show 1 ≤ hA; linarith [hA_gt]
  · show 1 ≤ hB; linarith [hB_gt]

lemma YF_succ_ge (n : ℤ) : YF n + 1 ≤ YF (n + 1) := by
  unfold YF; rw [blockBaseY_succ]; linarith [blockHeight_ge_one' (omegaF n)]

def EF : ℝ := 2 * PF + BpreF

lemma alphaF_ge_one : 1 ≤ alphaF := by
  by_contra h; push Not at h
  have hb : ∀ n : ℤ, |SF n| ≤ EF := SF_bounded
  have hE : 0 ≤ EF := le_trans (abs_nonneg _) (hb 0)
  -- `n ≤ Y n` for `n ≥ 0`
  have hY : ∀ k : ℕ, (k : ℝ) ≤ YF k := by
    intro k; induction k with
    | zero => simp [YF]
    | succ k ih => have := YF_succ_ge k; push_cast at this ⊢; linarith
  set k : ℕ := ⌈(|betaF| * EF + 1) / (1 - alphaF)⌉₊
  have hk : (|betaF| * EF + 1) / (1 - alphaF) ≤ k := Nat.le_ceil _
  have h1 := hY k
  rw [YF_rep] at h1
  have h2 : betaF * SF k ≤ |betaF| * EF := by
    calc betaF * SF k ≤ |betaF * SF k| := le_abs_self _
      _ = |betaF| * |SF k| := abs_mul _ _
      _ ≤ |betaF| * EF := mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
  rw [div_le_iff₀ (by linarith)] at hk
  push_cast at h1
  nlinarith

/-- The Fibonacci stacking. -/
def stackF : Stack where
  Y3 := YF
  zero := by simp [YF]
  succ_ge := YF_succ_ge
  G := hB
  step_le := fun n => by unfold YF; rw [blockBaseY_succ]; linarith [blockHeight_le_hB (omegaF n)]

set_option maxHeartbeats 4000000 in
/-- **The 3D Fibonacci laminate is hyperuniform.** -/
theorem fib3D_hyperuniform : IsHyperuniform3 (lam3D stackF) := by
  obtain ⟨Sbar, A, hA0, hwin⟩ := SF_window_log
  set α := alphaF
  have hα1 : 1 ≤ α := alphaF_ge_one
  have hα : 0 < α := by linarith
  set E := |betaF| * (EF + |Sbar|)
  set A' := |betaF| * A
  have hEF : 0 ≤ EF := le_trans (abs_nonneg _) (SF_bounded 0)
  have hE : 0 ≤ E := by positivity
  have hA' : 0 ≤ A' := by positivity
  have he : ∀ n, |betaF * SF n - betaF * Sbar| ≤ E := by
    intro n
    rw [← mul_sub, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |SF n - Sbar| ≤ |SF n| + |Sbar| := abs_sub _ _
      _ ≤ EF + |Sbar| := by have hb : |SF n| ≤ EF := SF_bounded n; linarith
  have hW : ∀ (n0 : ℤ) (ℓ : ℕ), |∑ i ∈ range ℓ, (betaF * SF (n0 + i) - betaF * Sbar)| ≤
      A' * (1 + Real.log (ℓ + 1)) := by
    intro n0 ℓ
    have hlog : 0 ≤ Real.log ((ℓ : ℝ) + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) ℓ; linarith)
    rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
    · subst h0; simp; positivity
    · rw [show (∑ i ∈ range ℓ, (betaF * SF (n0 + i) - betaF * Sbar)) =
          betaF * ∑ i ∈ range ℓ, (SF (n0 + i) - Sbar) by rw [Finset.mul_sum]; congr 1; funext i; ring,
        abs_mul]
      have h := hwin n0 ℓ hpos
      have hl : Real.log ℓ ≤ Real.log ((ℓ : ℝ) + 1) :=
        Real.log_le_log (by exact_mod_cast hpos) (by linarith)
      calc |betaF| * |∑ i ∈ range ℓ, (SF (n0 + i) - Sbar)| ≤ |betaF| * (A * (1 + Real.log ℓ)) :=
            mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ ≤ |betaF| * (A * (1 + Real.log (ℓ + 1))) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (by linarith) hA0
        _ = A' * (1 + Real.log (ℓ + 1)) := by ring
  refine isHyperuniform3_of_vertical stackF (fun R => kap2 * (4 * R ^ 3 / (3 * α))) (fun ε hε => ?_)
  have hk := kap2_pos
  set K := 2 / α + 2
  have hK : 0 < K := by positivity
  set K₁ := 9 * α + (2 / α + 1) * E ^ 2 + 2 * (2 * E / α + 1) * (2 * E)
  set K₂ := 2 * (3 + α) * A'
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  obtain ⟨R₁, hR₁1, hR₁⟩ := log_small K (ε / (2 * kap2 * (K₂ + 1))) hK (by positivity)
  refine ⟨max R₁ ((2 * kap2 * K₁ / ε) ^ 2 + 1), fun R hR y B hB => ?_⟩
  have hR1 : 1 ≤ R := le_trans hR₁1 (le_trans (le_max_left _ _) hR)
  have hR0 : 0 < R := by linarith
  have hlogR := hR₁ R (le_trans (le_max_left _ _) hR)
  have hsqR : 2 * kap2 * K₁ / ε ≤ Real.sqrt R := by
    rw [show 2 * kap2 * K₁ / ε = Real.sqrt ((2 * kap2 * K₁ / ε) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by linarith [le_max_right R₁ ((2 * kap2 * K₁ / ε) ^ 2 + 1)])
  -- enlarge the truncation
  set B' : ℕ := max B ⌈(R + |betaF * Sbar - y| + E + α) / α⌉₊
  have hB' : R + |betaF * Sbar - y| + E + α ≤ (B' : ℝ) * α := by
    have := Nat.le_ceil ((R + |betaF * Sbar - y| + E + α) / α)
    have h2 : (⌈(R + |betaF * Sbar - y| + E + α) / α⌉₊ : ℝ) ≤ B' := by exact_mod_cast le_max_right _ _
    rw [div_le_iff₀ hα] at this; nlinarith
  rw [Svert_stable stackF hR0.le hB (le_max_left _ _)]
  have hv := vert_gen hα hR1 hE hA' stackF.Y3 (fun n => betaF * SF n) (fun n => YF_rep n) he hW B' hB'
  -- the bound
  have hVbd : Vbd α E A' R ≤ R * K₁ + R * K₂ * (1 + Real.log (K * R)) := by
    unfold Vbd
    have hlog2 : Real.log (2 * R / α + 2) ≤ Real.log (K * R) := by
      apply Real.log_le_log (by positivity)
      simp only [K]; rw [add_mul, div_mul_eq_mul_div]; nlinarith
    have hlogpos : 0 ≤ 1 + Real.log (2 * R / α + 2) := by
      have h0 : 0 ≤ 2 * R / α := by positivity
      have : 0 ≤ Real.log (2 * R / α + 2) := Real.log_nonneg (by linarith)
      linarith
    have t1 : 2 * ((3 * R + α) * (A' * (1 + Real.log (2 * R / α + 2)))) ≤ R * K₂ * (1 + Real.log (K * R)) := by
      simp only [K₂]
      have : (3 * R + α) ≤ (3 + α) * R := by nlinarith
      have : (3 * R + α) * (A' * (1 + Real.log (2 * R / α + 2))) ≤ (3 + α) * R * (A' * (1 + Real.log (K * R))) := by
        apply mul_le_mul this (mul_le_mul_of_nonneg_left (by linarith) hA') (by positivity) (by positivity)
      nlinarith
    have t2 : (2 * R / α + 1) * E ^ 2 ≤ R * ((2 / α + 1) * E ^ 2) := by
      have : 2 * R / α + 1 ≤ R * (2 / α + 1) := by
        have e : 2 * R / α = R * (2 / α) := by ring
        rw [e, mul_add, mul_one]; linarith
      nlinarith [sq_nonneg E]
    have t3 : 2 * (2 * E / α + 1) * (2 * R * E) = R * (2 * (2 * E / α + 1) * (2 * E)) := by ring
    simp only [K₁]; nlinarith
  have hlogK : 0 ≤ 1 + Real.log (K * R) := by
    have h2a : 0 ≤ 2 / α := by positivity
    have : 0 ≤ Real.log (K * R) := Real.log_nonneg (by simp only [K]; nlinarith)
    linarith
  have hfin : kap2 * Vbd α E A' R ≤ ε * (R * Real.sqrt R) := by
    have h1 : kap2 * (R * K₁) ≤ ε / 2 * (R * Real.sqrt R) := by
      have : kap2 * K₁ ≤ ε / 2 * Real.sqrt R := by
        rw [div_le_iff₀ hε] at hsqR; linarith
      nlinarith
    have h2 : kap2 * (R * K₂ * (1 + Real.log (K * R))) ≤ ε / 2 * (R * Real.sqrt R) := by
      have hc : K₂ * (1 + Real.log (K * R)) ≤ K₂ * (ε / (2 * kap2 * (K₂ + 1)) * Real.sqrt R) :=
        mul_le_mul_of_nonneg_left hlogR hK₂
      have hc2 : K₂ * (ε / (2 * kap2 * (K₂ + 1)) * Real.sqrt R) ≤ ε / (2 * kap2) * Real.sqrt R := by
        rw [show K₂ * (ε / (2 * kap2 * (K₂ + 1)) * Real.sqrt R) =
          (K₂ / (K₂ + 1)) * (ε / (2 * kap2) * Real.sqrt R) by field_simp]
        have : K₂ / (K₂ + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have : 0 ≤ ε / (2 * kap2) * Real.sqrt R := by positivity
        nlinarith
      have : kap2 * (K₂ * (1 + Real.log (K * R))) ≤ ε / 2 * Real.sqrt R := by
        have := mul_le_mul_of_nonneg_left (hc.trans hc2) hk.le
        rw [show kap2 * (ε / (2 * kap2) * Real.sqrt R) = ε / 2 * Real.sqrt R by field_simp] at this
        exact this
      nlinarith
    have := mul_le_mul_of_nonneg_left hVbd hk.le
    nlinarith
  have hS : Svert stackF R B' y = ∑ n ∈ Finset.Icc (-(B' : ℤ)) B', Gz R (stackF.Y3 n - y) := rfl
  rw [hS, show kap2 * ∑ n ∈ Finset.Icc (-(B' : ℤ)) B', Gz R (stackF.Y3 n - y) - kap2 * (4 * R ^ 3 / (3 * α)) =
    kap2 * (∑ n ∈ Finset.Icc (-(B' : ℤ)) B', Gz R (stackF.Y3 n - y) - 4 * R ^ 3 / (3 * α)) by ring,
    abs_mul, abs_of_pos hk]
  exact le_trans (mul_le_mul_of_nonneg_left hv hk.le) hfin

end

end TorquatoStillinger.Gen3
