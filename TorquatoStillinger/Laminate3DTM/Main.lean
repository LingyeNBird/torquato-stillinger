import TorquatoStillinger.Laminate3DTM.Bridge

/-!
# The 3D Thue–Morse laminate is hyperuniform

Copies of the periodic Σ7 laminate stacked at the Thue–Morse heights `blockBaseY omegaTM n`.
The box variance splits into

* a vertical part `≤ 2 κ₂² (C R)²` (`vert_TM`: the parabolic kernel sums to its mean up to `O(R)`), and
* a horizontal part `O(R²)` (`horiz3_torus`: Fourier in the planes, large sieve in the heights,
  3D ball decay).

So `σ²(R) = O(R²) = o(R³)`: **hyperuniform**, on the side `|λ₂| < λ₁^{-1/2}` of the conjectured
three-dimensional threshold (here `λ₂ = 0`).
-/

namespace TorquatoStillinger.TM3

noncomputable section

open MeasureTheory Set Finset Function

/-! ### Vertical part -/

lemma Y3_step_le (n : ℤ) : Y3 (n + 1) - Y3 n ≤ hB := by
  unfold Y3 Y; rw [blockBaseY_succ]; linarith [blockHeight_le_hB (omegaTM n)]

lemma Y3_abs_le (n : ℤ) : |Y3 n| ≤ |(n : ℝ)| * hB := by
  have hB0 := hB_pos
  have key : ∀ k : ℕ, ∀ a : ℤ, |Y3 (a + k) - Y3 a| ≤ k * hB := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have h1 := Y3_step_le (a + k)
      have h2 := Y3_succ_ge (a + k)
      have h3 := ih a
      rw [show a + ((k + 1 : ℕ) : ℤ) = (a + k) + 1 by push_cast; ring]
      rw [abs_le] at h3 ⊢; push_cast
      constructor <;> linarith
  rcases le_total 0 n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    have := key k 0
    rw [zero_add, Y3_zero, sub_zero] at this
    simpa [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)] using this
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
    have := key k (-k)
    rw [show -(k : ℤ) + k = 0 by ring, Y3_zero, zero_sub, abs_neg] at this
    push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]; exact this

lemma lamTM_ge_one : 1 ≤ lamTM := by unfold lamTM; linarith [hA_gt, hB_gt]

/-- The vertical kernel sum over `Icc` is the one of `vert_TM`. -/
lemma Svert_eq {R y M : ℝ} (hR : 0 ≤ R) (hy : |y| ≤ M) (B : ℕ) (hB : M + R < B) :
    Svert R B y = ∑ n ∈ Finset.Ico (-(4 * B : ℤ)) (4 * B), Gz R (Y n - y) := by
  have hB1 : 1 ≤ B := by
    have h0 : (0 : ℝ) < B := by linarith [abs_nonneg y]
    exact_mod_cast h0
  unfold Svert
  refine Finset.sum_subset (fun n hn => by
    simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_Ico]; constructor <;> omega) (fun n _ hn => ?_)
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  have hnB : (B : ℝ) < |(n : ℝ)| := by
    rcases hn with h | h
    · have : (n : ℝ) < -(B : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) B])]; linarith
    · have : (B : ℝ) < n := by exact_mod_cast h
      rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) B])]; exact this
  have h1 := abs_Y3_ge n
  have : R < |Y3 n - y| := by
    have := abs_sub_abs_le_abs_sub (Y3 n) y
    linarith
  unfold Gz; rw [max_eq_right]
  have : R ^ 2 < (Y3 n - y) ^ 2 := by rw [← sq_abs (Y3 n - y)]; nlinarith
  show R ^ 2 - (Y n - y) ^ 2 ≤ 0
  have : Y n = Y3 n := rfl
  rw [this]; linarith

/-- The vertical constant. -/
def Cv : ℝ := 18 * lamTM + 10 * |dTM| + |dTM| * lamTM

lemma vert_bound {R y M : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ M) (B : ℕ) (hB : M + R < B) (hB2 : 2 ≤ B) :
    |Svert R B y - 8 * R ^ 3 / (3 * lamTM)| ≤ Cv * R := by
  rw [Svert_eq (by linarith) hy B hB]
  have hl := lamTM_ge_one
  have hJ : R + |y| + 2 * lamTM ≤ 2 * (B : ℕ) * lamTM := by
    have hB' : (M + R : ℝ) < B := hB
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB2
    nlinarith [abs_nonneg y]
  have h := vert_TM R y (by linarith) B hJ
  refine h.trans ?_
  unfold Cv
  have hd := abs_nonneg dTM
  have h1 : |dTM| * lamTM ≤ |dTM| * lamTM * R := by
    have : 0 ≤ |dTM| * lamTM := mul_nonneg hd (by linarith)
    nlinarith
  nlinarith

end

end TorquatoStillinger.TM3
