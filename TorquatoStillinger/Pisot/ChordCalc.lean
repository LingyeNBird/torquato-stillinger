module

public import TorquatoStillinger.Pisot.Rows

@[expose] public section


/-!
# Calculus of the chord profile `G = chordLen R`

* `G'(t) = Gd R t = -(2/L) φ(t)` on `(-R, R)`, `Gd` antitone;
* bulk bound `|Gd R t| ≤ (2/L)/τ` for `|t| ≤ R - τ² R`;
* edge bound `G(t) ≤ (2/L) √(2 R D)` for `|t| ≥ R - D`;
* first-order Taylor with remainder controlled by the oscillation of `Gd` on a block.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set

/-- Derivative of the chord profile. -/
def Gd (R t : ℝ) : ℝ := -(2 / L) * phiR R t

lemma chordLen_eq_sqc0 (R t : ℝ) : chordLen R t = (2 / L) * sqc R 0 t := by
  have := chordLen_eq_sqc R t 0
  rw [sub_zero] at this
  rw [this]; unfold rowW sqc; rw [show (t - 0) ^ 2 = (0 - t) ^ 2 by ring]; ring

lemma hasDerivAt_chordLen {R t : ℝ} (h : |t| < R) : HasDerivAt (chordLen R) (Gd R t) t := by
  have h' : |0 - t| < R := by rwa [zero_sub, abs_neg]
  have := (hasDerivAt_sqc h').const_mul (2 / L)
  have e : (fun x => chordLen R x) = fun x => (2 / L) * sqc R 0 x := funext (chordLen_eq_sqc0 R)
  rw [show chordLen R = fun x => chordLen R x from rfl, e]
  convert this using 1
  unfold Gd; rw [zero_sub, phiR_neg]; ring

lemma phiR_monotone {R : ℝ} (hR : 0 < R) : MonotoneOn (phiR R) (Ioo (-R) R) := by
  intro s hs t ht hst
  have := phiR_sub_monotone hR hs ht hst
  simp only at this
  have : s / R ≤ t / R := div_le_div_of_nonneg_right hst hR.le
  linarith

lemma Gd_antitone {R : ℝ} (hR : 0 < R) : AntitoneOn (Gd R) (Ioo (-R) R) := by
  intro s hs t ht hst
  unfold Gd
  have := phiR_monotone hR hs ht hst
  have hL := L_pos
  have : 0 ≤ 2 / L := by positivity
  nlinarith

/-- Bulk bound on `Gd`. -/
lemma abs_Gd_le {R τ t : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (ht : |t| ≤ R - τ ^ 2 * R) :
    |Gd R t| ≤ (2 / L) / τ := by
  have hL := L_pos
  unfold Gd phiR
  have hD : 0 < τ ^ 2 * R := by positivity
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
  have hin : τ ^ 2 * R ^ 2 ≤ R ^ 2 - t ^ 2 := by
    have h0 : 0 ≤ R - τ ^ 2 * R := le_trans (abs_nonneg t) ht
    have : t ^ 2 ≤ (R - τ ^ 2 * R) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    nlinarith
  have hs : τ * R ≤ Real.sqrt (R ^ 2 - t ^ 2) := by
    rw [show τ * R = Real.sqrt ((τ * R) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsp : 0 < Real.sqrt (R ^ 2 - t ^ 2) := lt_of_lt_of_le (by positivity) hs
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / L), abs_div, abs_of_pos hsp]
  rw [div_eq_mul_one_div (2 / L) τ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ hsp hτ]
  have : |t| ≤ R := le_trans ht (by nlinarith)
  nlinarith

/-- Edge bound on `G`. -/
lemma chordLen_edge_le {R D t : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hDR : D ≤ R) (ht : R - D ≤ |t|) :
    chordLen R t ≤ (2 / L) * Real.sqrt (2 * R * D) := by
  rw [chordLen_eq_sqc0]
  apply mul_le_mul_of_nonneg_left _ (by have := L_pos; positivity)
  unfold sqc
  apply Real.sqrt_le_sqrt
  have h0 : 0 ≤ R - D := by linarith
  have : (R - D) ^ 2 ≤ t ^ 2 := by
    have := pow_le_pow_left₀ h0 ht 2; rwa [sq_abs] at this
  nlinarith

/-- First-order Taylor bound on a block `[s, s']` inside `(-R, R)`, for any `u ∈ [s, s']`. -/
lemma taylor_block {R s s' u : ℝ} (hR : 0 < R) (hs : -R < s) (hs' : s' < R) (hsu : s ≤ u) (hus : u ≤ s') :
    |chordLen R u - chordLen R s - (u - s) * Gd R s| ≤ (u - s) * |Gd R s' - Gd R s| := by
  rcases eq_or_lt_of_le hsu with heq | hlt
  · subst heq; simp
  have hin : ∀ x ∈ Icc s u, |x| < R := fun x hx => abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (chordLen R) (Gd R) hlt
    ((continuous_chordLen R).continuousOn)
    (fun x hx => hasDerivAt_chordLen (hin x ⟨hx.1.le, hx.2.le⟩))
  have hdiff : chordLen R u - chordLen R s = (u - s) * Gd R c := by
    rw [hslope]; field_simp
  rw [hdiff, ← mul_sub, abs_mul, abs_of_pos (by linarith : 0 < u - s)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  -- `Gd` antitone: `Gd s' ≤ Gd c ≤ Gd s`
  have hmem : ∀ x, s ≤ x → x ≤ s' → x ∈ Ioo (-R) R := fun x h1 h2 => ⟨by linarith, by linarith⟩
  have h1 := Gd_antitone hR (hmem s le_rfl (le_trans hsu hus)) (hmem c hc.1.le (by linarith [hc.2])) hc.1.le
  have h2 := Gd_antitone hR (hmem c hc.1.le (by linarith [hc.2])) (hmem s' (le_trans hsu hus) le_rfl)
    (by linarith [hc.2])
  rw [abs_le]
  constructor <;> cases abs_cases (Gd R s' - Gd R s) <;> linarith

/-- Integral version of the Taylor bound on a block. -/
lemma taylor_block_integral {R s s' : ℝ} (hR : 0 < R) (hs : -R < s) (hs' : s' < R) (hss : s ≤ s') :
    |(∫ u in s..s', chordLen R u) - (s' - s) * chordLen R s - (s' - s) ^ 2 / 2 * Gd R s| ≤
      (s' - s) ^ 2 * |Gd R s' - Gd R s| := by
  have hc : Continuous (chordLen R) := continuous_chordLen R
  have hlin : ∫ u in s..s', (chordLen R s + (u - s) * Gd R s) =
      (s' - s) * chordLen R s + (s' - s) ^ 2 / 2 * Gd R s := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (by
        apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hint1 : IntervalIntegrable (chordLen R) volume s s' := hc.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u => chordLen R s + (u - s) * Gd R s) volume s s' := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [show (∫ u in s..s', chordLen R u) - (s' - s) * chordLen R s - (s' - s) ^ 2 / 2 * Gd R s =
      ∫ u in s..s', (chordLen R u - (chordLen R s + (u - s) * Gd R s)) by
    rw [intervalIntegral.integral_sub hint1 hint2, hlin]; ring]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := s')
    (C := (s' - s) * |Gd R s' - Gd R s|)
    (f := fun u => chordLen R u - (chordLen R s + (u - s) * Gd R s)) (by
      intro u hu
      rw [uIoc_of_le hss] at hu
      rw [Real.norm_eq_abs, show chordLen R u - (chordLen R s + (u - s) * Gd R s) =
        chordLen R u - chordLen R s - (u - s) * Gd R s by ring]
      refine le_trans (taylor_block hR hs hs' hu.1.le hu.2) ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hu.2]) (abs_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ s' - s)] at hb
  calc _ ≤ (s' - s) * |Gd R s' - Gd R s| * (s' - s) := hb
    _ = _ := by ring

/-- `G` is monotone on `(-∞, 0]` and antitone on `[0, ∞)`. -/
lemma chordLen_mono_neg (R : ℝ) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) : chordLen R s ≤ chordLen R t := by
  have := F1_mono R 0 hst
  unfold F1 at this
  rwa [min_eq_left (by linarith), min_eq_left ht, sub_zero, sub_zero] at this

lemma chordLen_anti_pos (R : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : chordLen R t ≤ chordLen R s := by
  have := F2_anti R 0 hst
  unfold F2 at this
  rw [max_eq_left hs, max_eq_left (by linarith), sub_zero, sub_zero] at this
  linarith

end

end TorquatoStillinger
