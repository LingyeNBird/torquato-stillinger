module

public import TorquatoStillinger.Laminate3D.Window

@[expose] public section


/-!
# The kernel is the window integral of the cross-section profile

`G(z) = (R² - z²)_+` is the (normalised) area of the slice of a ball of radius `R` at height
offset `z`. Its antiderivative is `Fz R (clamp z)` with `clamp z = max (-R) (min z R)`, hence
`∫_lo^hi G(y - t) dy = Hpw R lo hi t` (`integral_G_eq_Hpw`).
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set

def Gz (R z : ℝ) : ℝ := max (R ^ 2 - z ^ 2) 0

def clampR (R z : ℝ) : ℝ := max (-R) (min z R)

lemma Gz_continuous (R : ℝ) : Continuous (Gz R) := by unfold Gz; fun_prop

lemma clampR_continuous (R : ℝ) : Continuous (clampR R) := by unfold clampR; fun_prop

/-- Right derivative of the clamped antiderivative. -/
lemma hasDerivWithinAt_Fz_clamp {R : ℝ} (hR : 0 < R) (z : ℝ) :
    HasDerivWithinAt (fun w => Fz R (clampR R w)) (Gz R z) (Ioi z) z := by
  have hFz : ∀ w, HasDerivAt (Fz R) (R ^ 2 - w ^ 2) w := by
    intro w
    have := ((hasDerivAt_id w).const_mul (R ^ 2)).sub ((hasDerivAt_pow 3 w).div_const 3)
    have e : (fun y => R ^ 2 * id y - y ^ 3 / 3) = Fz R := by funext y; simp [Fz]
    have e2 : R ^ 2 * 1 - ((3 : ℕ) : ℝ) * w ^ (3 - 1) / 3 = R ^ 2 - w ^ 2 := by norm_num
    rw [← e, ← e2]; exact this
  rcases lt_or_ge z (-R) with h1 | h1
  · -- constant on `[z, -R)`
    have hG : Gz R z = 0 := by unfold Gz; rw [max_eq_right]; nlinarith
    rw [hG]
    apply (hasDerivWithinAt_const z _ (Fz R (-R))).congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT h1] with w hw
      unfold clampR; rw [min_eq_left (by linarith [hw.2]), max_eq_left hw.2.le]
    · unfold clampR; rw [min_eq_left (by linarith), max_eq_left h1.le]
  rcases lt_or_ge z R with h2 | h2
  · -- polynomial on `[z, R)`
    have hG : Gz R z = R ^ 2 - z ^ 2 := by unfold Gz; rw [max_eq_left]; nlinarith
    rw [hG]
    apply (hFz z).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT h2] with w hw
      unfold clampR; rw [min_eq_left hw.2.le, max_eq_right (by linarith [hw.1])]
    · unfold clampR; rw [min_eq_left h2.le, max_eq_right h1]
  · -- constant on `[z, ∞)`
    have hG : Gz R z = 0 := by unfold Gz; rw [max_eq_right]; nlinarith
    rw [hG]
    apply (hasDerivWithinAt_const z _ (Fz R R)).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : z < w := hw
      unfold clampR; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · unfold clampR; rw [min_eq_right h2, max_eq_right (by linarith)]

theorem integral_Gz {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b) :
    ∫ z in a..b, Gz R z = Fz R (clampR R b) - Fz R (clampR R a) := by
  apply integral_eq_sub_of_hasDeriv_right_of_le hab
  · exact (by unfold Fz; fun_prop : Continuous (fun w => Fz R w)).comp (clampR_continuous R)
      |>.continuousOn
  · intro z _; exact hasDerivWithinAt_Fz_clamp hR z
  · exact (Gz_continuous R).intervalIntegrable _ _

lemma Gz_symm (R z : ℝ) : Gz R (-z) = Gz R z := by unfold Gz; ring_nf

/-- **The kernel is the window integral of the slice profile.** -/
theorem integral_G_eq_Hpw {R lo hi : ℝ} (hR : 0 < R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R) (t : ℝ) :
    ∫ y in lo..hi, Gz R (t - y) = Hpw R lo hi t := by
  have e1 : ∫ y in lo..hi, Gz R (t - y) = ∫ y in lo..hi, Gz R (y - t) := by
    apply integral_congr; intro y _; simp only; rw [← Gz_symm]; ring_nf
  rw [e1, intervalIntegral.integral_comp_sub_right (fun z => Gz R z), integral_Gz hR (by linarith)]
  have hR0 := hR.le
  unfold clampR
  rcases le_total t (lo - R) with h | h
  · rw [Hpw_left hR0 hlh h2R h, min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  rcases le_total t (hi - R) with h' | h'
  · rw [Hpw_P1 hR0 hlh h2R h h', min_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_right (show -R ≤ R by linarith), max_eq_right (by linarith)]
  rcases le_total t (lo + R) with h'' | h''
  · rw [Hpw_P2 hR0 hlh h2R h' h'', min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
  rcases le_total t (hi + R) with h3 | h3
  · rw [Hpw_P3 hR0 hlh h2R h'' h3, min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_left (by linarith)]
  · rw [Hpw_right hR0 hlh h2R h3, min_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]; ring

end

end TorquatoStillinger
