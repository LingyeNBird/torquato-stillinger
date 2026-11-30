module

public import TorquatoStillinger.Pisot.PeriodDoubling

@[expose] public section


/-!
# Tools for general row profiles

* `abs_sqrt_sub_le`, `chordLen_diff_le`: `|G(s) - G(t)| ≤ (2/L) √|t² - s²|`;
* `rowSum`, `epsF`: row sums and block errors for an arbitrary profile `Φ`;
* `epsF_crude`: `|epsF - ψ Φ(z)| ≤ (18 + λ h_B) · C` if `Φ` stays within `C` of `Φ(z)` on the block;
* `Hsh_mono`: the shifted difference `H(t) = G(t) - G(t + Δ)` (`Δ > 0`) is monotone on
  `[-R, R - Δ]` and antitone on `[R - Δ, ∞)`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

lemma abs_sqrt_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ a - b), abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]
  have h1 := Real.sqrt_nonneg b; have h2 := Real.sqrt_nonneg (a - b)
  have e1 := Real.sq_sqrt ha; have e2 := Real.sq_sqrt hb; have e3 := Real.sq_sqrt (by linarith : 0 ≤ a - b)
  have : Real.sqrt a ≤ Real.sqrt b + Real.sqrt (a - b) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg h1 h2]
  linarith

lemma chordLen_diff_le (R s t : ℝ) :
    |chordLen R s - chordLen R t| ≤ (2 / L) * Real.sqrt |t ^ 2 - s ^ 2| := by
  unfold chordLen
  rw [← mul_sub, abs_mul, abs_of_pos (by have := L_pos; positivity)]
  apply mul_le_mul_of_nonneg_left _ (by have := L_pos; positivity)
  refine le_trans (abs_sqrt_sub_le _ _ (le_max_right _ _) (le_max_right _ _)) (Real.sqrt_le_sqrt ?_)
  have := abs_max_sub_max_le_abs (R ^ 2 - s ^ 2) (R ^ 2 - t ^ 2) 0
  rw [show R ^ 2 - s ^ 2 - (R ^ 2 - t ^ 2) = t ^ 2 - s ^ 2 by ring] at this
  exact this

/-- Clean bound: for `|s|, |t| ≤ Q` and `|t - s| ≤ d`, `|G(s) - G(t)| ≤ (2/L) √(2 Q d)`. -/
lemma chordLen_diff_le' (R s t Q d : ℝ) (hs : |s| ≤ Q) (ht : |t| ≤ Q) (hd : |t - s| ≤ d) :
    |chordLen R s - chordLen R t| ≤ (2 / L) * Real.sqrt (2 * Q * d) := by
  refine le_trans (chordLen_diff_le R s t) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (by have := L_pos; positivity))
  rw [show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring, abs_mul]
  have h1 : |t + s| ≤ 2 * Q := le_trans (abs_add_le _ _) (by linarith)
  have hQ : 0 ≤ Q := le_trans (abs_nonneg _) hs
  nlinarith [abs_nonneg (t - s), abs_nonneg (t + s)]

/-! ### Row sums for a general profile -/

def rowSum (ω : ℤ → Bool) (Φ : ℝ → ℝ) (y : ℝ) (n : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (blockH (ω n)), (Φ (rowY ω n false k - y) + Φ (rowY ω n true k - y))

def epsF (ω : ℤ → Bool) (lam : ℝ) (Φ : ℝ → ℝ) (y : ℝ) (n : ℤ) : ℝ :=
  rowSum ω Φ y n - lam * ∫ t in (blockBaseY ω n)..(blockBaseY ω (n + 1)), Φ (t - y)

lemma rowSum_chord (ω : ℤ → Bool) (R y : ℝ) (n : ℤ) : rowSum ω (chordLen R) y n = rowChord ω R y n := rfl

/-- **Crude block estimate** for a continuous profile. -/
theorem epsF_crude (ω : ℤ → Bool) (lam : ℝ) (Φ : ℝ → ℝ) (hΦ : Continuous Φ) (y : ℝ) (n : ℤ)
    (hlam : 0 ≤ lam) (C : ℝ)
    (hC : ∀ u ∈ Icc (blockBaseY ω n - y) (blockBaseY ω (n + 1) - y), |Φ u - Φ (blockBaseY ω n - y)| ≤ C) :
    |epsF ω lam Φ y n - psiL lam (ω n) * Φ (blockBaseY ω n - y)| ≤ (18 + lam * hB) * C := by
  set z := blockBaseY ω n - y
  set z' := blockBaseY ω (n + 1) - y
  have hh := blockHeight_eq_diff ω y n
  have hhB := blockHeight_le_hB (ω n)
  have hh0 := blockHeight_pos (ω n)
  have hzz : z ≤ z' := by linarith
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC z ⟨le_rfl, hzz⟩)
  have hrows : |rowSum ω Φ y n - blockRows (ω n) * Φ z| ≤ 18 * C := by
    unfold rowSum
    rw [blockRows_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k ∈ Finset.range (blockH (ω n)), 2 * C := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
          rw [Finset.mem_range] at hk
          have b1 := rowOff_mem ω n false k hk; have b2 := rowOff_mem ω n true k hk
          have e1 : rowY ω n false k - y = z + rowOff (ω n) false k := by rw [rowY_eq]; ring
          have e2 : rowY ω n true k - y = z + rowOff (ω n) true k := by rw [rowY_eq]; ring
          have hz' : z' = z + blockHeight (ω n) := by linarith
          have a1 := hC (z + rowOff (ω n) false k) ⟨by linarith [b1.1], by linarith [b1.2]⟩
          have a2 := hC (z + rowOff (ω n) true k) ⟨by linarith [b2.1], by linarith [b2.2]⟩
          rw [e1, e2, show Φ (z + rowOff (ω n) false k) + Φ (z + rowOff (ω n) true k) - 2 * Φ z =
              (Φ (z + rowOff (ω n) false k) - Φ z) + (Φ (z + rowOff (ω n) true k) - Φ z) by ring]
          exact le_trans (abs_add_le _ _) (by linarith)
      _ = (blockH (ω n) : ℝ) * (2 * C) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 18 * C := by have := blockH_le_nine_real (ω n); nlinarith
  have hint : |(∫ u in z..z', Φ u) - blockHeight (ω n) * Φ z| ≤ hB * C := by
    rw [show (∫ u in z..z', Φ u) - blockHeight (ω n) * Φ z = ∫ u in z..z', (Φ u - Φ z) by
      rw [intervalIntegral.integral_sub (hΦ.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, hh]]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := z') (C := C)
      (f := fun u => Φ u - Φ z) (by
        intro u hu; rw [uIoc_of_le hzz] at hu
        rw [Real.norm_eq_abs]; exact hC u ⟨hu.1.le, hu.2⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ z' - z), ← hh] at hb
    nlinarith
  unfold epsF
  rw [show (∫ t in (blockBaseY ω n)..(blockBaseY ω (n + 1)), Φ (t - y)) = ∫ u in z..z', Φ u from
    intervalIntegral.integral_comp_sub_right (fun u => Φ u) y]
  rw [show rowSum ω Φ y n - lam * (∫ u in z..z', Φ u) - psiL lam (ω n) * Φ z =
      (rowSum ω Φ y n - blockRows (ω n) * Φ z) -
        lam * ((∫ u in z..z', Φ u) - blockHeight (ω n) * Φ z) by unfold psiL; ring]
  calc _ ≤ 18 * C + lam * (hB * C) := by
        refine le_trans (abs_sub _ _) ?_
        rw [abs_mul, abs_of_nonneg hlam]
        have := mul_le_mul_of_nonneg_left hint hlam
        linarith
    _ = _ := by ring

/-! ### The shifted difference profile -/

/-- `H(t) = G(t) - G(t + Δ)`. -/
def Hsh (R Δ t : ℝ) : ℝ := chordLen R t - chordLen R (t + Δ)

lemma Hsh_continuous (R Δ : ℝ) : Continuous (Hsh R Δ) := by
  unfold Hsh; exact (continuous_chordLen R).sub ((continuous_chordLen R).comp (by fun_prop))

lemma Hsh_mono {R Δ : ℝ} (hR : 0 < R) (hΔ : 0 < Δ) (hΔR : Δ < R) :
    MonotoneOn (Hsh R Δ) (Icc (-R) (R - Δ)) := by
  have hint : interior (Icc (-R) (R - Δ)) = Ioo (-R) (R - Δ) := interior_Icc
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun t => Gd R t - Gd R (t + Δ))
  · exact (Hsh_continuous R Δ).continuousOn
  · rw [hint]; intro t ht
    have h1 : |t| < R := abs_lt.mpr ⟨ht.1, by linarith [ht.2]⟩
    have h2 : |t + Δ| < R := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := (hasDerivAt_chordLen h1).sub ((hasDerivAt_chordLen h2).comp t ((hasDerivAt_id t).add_const Δ))
    simp only [id, mul_one] at this
    exact this.hasDerivWithinAt
  · rw [hint]; intro t ht
    have := Gd_antitone hR (show t ∈ Ioo (-R) R from ⟨ht.1, by linarith [ht.2]⟩)
      (show t + Δ ∈ Ioo (-R) R from ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith)
    linarith

lemma Hsh_anti {R Δ : ℝ} (hR : 0 < R) (hΔ : 0 < Δ) (hΔR : Δ ≤ R) :
    AntitoneOn (Hsh R Δ) (Ici (R - Δ)) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  have e : ∀ u, R - Δ ≤ u → Hsh R Δ u = chordLen R u := by
    intro u hu; unfold Hsh
    rw [chordLen_eq_zero_of_abs_ge (y := u + Δ) hR.le
      (by rw [abs_of_nonneg (show (0 : ℝ) ≤ u + Δ by linarith)]; linarith), sub_zero]
  rw [e s hs, e t ht]
  exact chordLen_anti_pos R (by linarith) hst

lemma abs_Hsh_le (R Δ t : ℝ) (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) :
    |Hsh R Δ t| ≤ (2 / L) * Real.sqrt (2 * (R + Δ) * Δ) := by
  have hL := L_pos
  by_cases hb : |t| ≤ R + Δ ∧ |t + Δ| ≤ R + Δ
  · exact chordLen_diff_le' R t (t + Δ) (R + Δ) Δ hb.1 hb.2
      (by rw [show t + Δ - t = Δ by ring, abs_of_nonneg hΔ])
  · have h1 : R ≤ |t| ∧ R ≤ |t + Δ| := by
      have a1 := abs_sub_abs_le_abs_sub (t + Δ) t
      have a2 := abs_sub_abs_le_abs_sub t (t + Δ)
      rw [show t + Δ - t = Δ by ring, abs_of_nonneg hΔ] at a1
      rw [show t - (t + Δ) = -Δ by ring, abs_neg, abs_of_nonneg hΔ] at a2
      rw [not_and_or] at hb
      rcases hb with h | h <;> push_neg at h <;> constructor <;> linarith
    unfold Hsh
    rw [chordLen_eq_zero_of_abs_ge hR h1.1, chordLen_eq_zero_of_abs_ge hR h1.2, sub_zero, abs_zero]
    positivity

end

end TorquatoStillinger
