module

public import TorquatoStillinger.Pisot.ChordCalc

@[expose] public section


/-!
# Discrete Abel summation tools
-/

namespace TorquatoStillinger

open Finset

/-- Summation by parts with a primitive `S` (`S (i+1) - S i = u i`). -/
lemma abel_S (S g : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ range K, (S (i + 1) - S i) * g i =
      S K * g K - S 0 * g 0 - ∑ i ∈ range K, S (i + 1) * (g (i + 1) - g i) := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- Telescoping of absolute increments of a monotone sequence. -/
lemma sum_abs_diff_mono (g : ℕ → ℝ) (K : ℕ) (h : ∀ i < K, g i ≤ g (i + 1)) :
    ∑ i ∈ range K, |g (i + 1) - g i| = g K - g 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih (fun i hi => h i (by omega)), abs_of_nonneg (by linarith [h K (by omega)])]
    ring

lemma sum_abs_diff_anti (g : ℕ → ℝ) (K : ℕ) (h : ∀ i < K, g (i + 1) ≤ g i) :
    ∑ i ∈ range K, |g (i + 1) - g i| = g 0 - g K := by
  have := sum_abs_diff_mono (fun i => -g i) K (fun i hi => by linarith [h i hi])
  simp only [show ∀ i, -g (i + 1) - -g i = -(g (i + 1) - g i) by intro i; ring, abs_neg] at this
  linarith

/-- **Abel bound for monotone weights.** If all partial sums of `u` up to `K` are bounded by `T`
and `g` is monotone or antitone on `[0, K]`, then `|Σ u g| ≤ T (|g K| + |g K - g 0|)`. -/
lemma abel_bound (u g : ℕ → ℝ) (K : ℕ) (T : ℝ)
    (hU : ∀ k ≤ K, |∑ j ∈ range k, u j| ≤ T)
    (hg : (∀ i < K, g i ≤ g (i + 1)) ∨ (∀ i < K, g (i + 1) ≤ g i)) :
    |∑ i ∈ range K, u i * g i| ≤ T * (|g K| + |g K - g 0|) := by
  set S : ℕ → ℝ := fun k => ∑ j ∈ range k, u j
  have hS : ∀ i, S (i + 1) - S i = u i := fun i => by simp [S, sum_range_succ]
  have e := abel_S S g K
  simp only [hS] at e
  have hS0 : S 0 = 0 := by simp [S]
  rw [e, hS0, zero_mul, sub_zero]
  have hT : 0 ≤ T := le_trans (abs_nonneg _) (hU 0 (Nat.zero_le _))
  have htel : ∑ i ∈ range K, |g (i + 1) - g i| = |g K - g 0| := by
    rcases hg with h | h
    · rw [sum_abs_diff_mono g K h, abs_of_nonneg]
      have := sum_abs_diff_mono g K h
      have : 0 ≤ ∑ i ∈ range K, |g (i + 1) - g i| := sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    · rw [sum_abs_diff_anti g K h, abs_of_nonpos]
      · ring
      · have := sum_abs_diff_anti g K h
        have : 0 ≤ ∑ i ∈ range K, |g (i + 1) - g i| := sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
  have h1 : |S K * g K| ≤ T * |g K| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hU K le_rfl) (abs_nonneg _)
  have h2 : |∑ i ∈ range K, S (i + 1) * (g (i + 1) - g i)| ≤ T * |g K - g 0| := by
    rw [← htel, mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hU (i + 1) (by rw [mem_range] at hi; omega)) (abs_nonneg _)
  calc _ ≤ |S K * g K| + |∑ i ∈ range K, S (i + 1) * (g (i + 1) - g i)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- Partial sums of a sequence with uniform Cesàro control: if every window of length `ℓ ≥ ℓ₀`
has sum at most `ε ℓ` and every term is at most `C`, then every partial sum up to `m` is at most
`ε m + ℓ₀ C`. -/
lemma partial_sum_bound (u : ℕ → ℝ) (m ℓ0 : ℕ) (ε C : ℝ) (hε : 0 ≤ ε) (hC : ∀ j, |u j| ≤ C)
    (hwin : ∀ ℓ, ℓ0 ≤ ℓ → |∑ j ∈ range ℓ, u j| ≤ ε * ℓ) :
    ∀ k ≤ m, |∑ j ∈ range k, u j| ≤ ε * m + ℓ0 * C := by
  intro k hk
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  rcases le_or_gt ℓ0 k with h | h
  · have := hwin k h
    have : ε * k ≤ ε * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hε
    have : (0 : ℝ) ≤ ℓ0 * C := by positivity
    linarith
  · have hb : |∑ j ∈ range k, u j| ≤ k * C := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      calc ∑ j ∈ range k, |u j| ≤ ∑ _j ∈ range k, C := sum_le_sum (fun j _ => hC j)
        _ = k * C := by simp
    have : (k : ℝ) * C ≤ ℓ0 * C := mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hC0
    have : 0 ≤ ε * m := by positivity
    linarith

end TorquatoStillinger
