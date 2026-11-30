module

public import TorquatoStillinger.Pisot.VdC
public import TorquatoStillinger.Geometry
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section


/-!
# Chord calculus for pairs of rows

For a row at height `y` and window centre height `x`, `sq R y x = √(R² - (y - x)²)` is the
half-chord. With `φ(t) = t / √(R² - t²)`:

* `∂ₓ sq = φ(y - x)`, `∂ₓ φ(y - x) = -R² / sq³`;
* `φ(t₁) - φ(t₂) ≥ (t₁ - t₂)/R` for `t₂ ≤ t₁`, and `|φ(t₁) + φ(t₂)| ≥ |t₁ + t₂|/R`;
* **difference pairs**: `|∫ κ((s₁ - s₂)/L + c)| ≤ R L / (8 |y₁ - y₂|)`;
* **sum pairs**: `|∫ κ((s₁ + s₂)/L + c)| ≤ √(R L) / 4`;

on any interval `[a, b]` on which both rows meet the disk.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set

/-- Half-chord `√(R² - (y - x)²)`. -/
def sqc (R y x : ℝ) : ℝ := Real.sqrt (R ^ 2 - (y - x) ^ 2)

/-- Slope `φ(t) = t / √(R² - t²)`. -/
def phiR (R t : ℝ) : ℝ := t / Real.sqrt (R ^ 2 - t ^ 2)

lemma sqc_continuous (R y : ℝ) : Continuous (sqc R y) := by unfold sqc; fun_prop

lemma inner_pos {R t : ℝ} (h : |t| < R) : 0 < R ^ 2 - t ^ 2 := by
  have h0 : 0 ≤ |t| := abs_nonneg t
  nlinarith [sq_abs t]

lemma sqc_pos {R y x : ℝ} (h : |y - x| < R) : 0 < sqc R y x := Real.sqrt_pos.mpr (inner_pos h)

lemma sqc_sq {R y x : ℝ} (h : |y - x| < R) : sqc R y x ^ 2 = R ^ 2 - (y - x) ^ 2 :=
  Real.sq_sqrt (inner_pos h).le

lemma sqc_le {R y x : ℝ} (hR : 0 < R) : sqc R y x ≤ R := by
  unfold sqc
  calc Real.sqrt (R ^ 2 - (y - x) ^ 2) ≤ Real.sqrt (R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y - x)])
    _ = R := Real.sqrt_sq hR.le

lemma hasDerivAt_sqc {R y x : ℝ} (h : |y - x| < R) :
    HasDerivAt (sqc R y) (phiR R (y - x)) x := by
  have hd : HasDerivAt (fun x : ℝ => y - x) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub y
  have hd2 : HasDerivAt (fun x : ℝ => (y - x) ^ 2) (2 * (y - x) * (-1)) x := by
    convert hd.pow 2 using 1; ring
  have h1 : HasDerivAt (fun x => R ^ 2 - (y - x) ^ 2) (2 * (y - x)) x := by
    convert (hasDerivAt_const x (R ^ 2)).sub hd2 using 1; ring
  have h2 := h1.sqrt (ne_of_gt (inner_pos h))
  unfold sqc phiR
  convert h2 using 1
  have hs := Real.sqrt_pos.mpr (inner_pos h)
  field_simp

lemma phiR_sub (R y x : ℝ) : phiR R (y - x) = (y - x) / sqc R y x := rfl

lemma hasDerivAt_phiR_comp {R y x : ℝ} (h : |y - x| < R) :
    HasDerivAt (fun x => phiR R (y - x)) (-(R ^ 2) / sqc R y x ^ 3) x := by
  have hs := sqc_pos h
  have hs2 := sqc_sq h
  have h1 : HasDerivAt (fun x => y - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub y
  have h2 := h1.div (hasDerivAt_sqc h) (ne_of_gt hs)
  convert h2 using 1
  · funext x; rfl
  rw [phiR_sub]
  field_simp
  linear_combination hs2

/-- `φ` as a function of `t` has derivative `R²/(R² - t²)^{3/2} ≥ 1/R`. -/
lemma hasDerivAt_phiR {R t : ℝ} (h : |t| < R) :
    HasDerivAt (phiR R) (R ^ 2 / sqc R 0 t ^ 3) t := by
  have h' : |0 - t| < R := by rwa [zero_sub, abs_neg]
  convert (hasDerivAt_phiR_comp h').neg using 1
  · funext x; simp [phiR, neg_div]
  · ring

lemma phiR_neg (R t : ℝ) : phiR R (-t) = -phiR R t := by simp [phiR, neg_div]

/-- `t ↦ φ(t) - t/R` is monotone on `(-R, R)`. -/
lemma phiR_sub_monotone {R : ℝ} (hR : 0 < R) :
    MonotoneOn (fun t => phiR R t - t / R) (Ioo (-R) R) := by
  have hint : interior (Ioo (-R) R) = Ioo (-R) R := interior_Ioo
  have hd : ∀ t ∈ Ioo (-R) R, HasDerivAt (fun t => phiR R t - t / R)
      (R ^ 2 / sqc R 0 t ^ 3 - 1 / R) t := by
    intro t ht
    have h : |t| < R := abs_lt.mpr ⟨ht.1, ht.2⟩
    exact (hasDerivAt_phiR h).sub ((hasDerivAt_id' t).div_const R)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := fun t => R ^ 2 / sqc R 0 t ^ 3 - 1 / R)
  · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
  · rw [hint]; intro t ht; exact (hd t ht).hasDerivWithinAt
  · rw [hint]; intro t ht
    have h : |0 - t| < R := by rw [zero_sub, abs_neg]; exact abs_lt.mpr ⟨ht.1, ht.2⟩
    have hs := sqc_pos h
    have hsR : sqc R 0 t ≤ R := sqc_le hR
    have h3 : sqc R 0 t ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ hs.le hsR 3
    simp only [sub_nonneg]
    rw [div_le_div_iff₀ hR (pow_pos hs 3)]
    nlinarith [pow_pos hR 2]

lemma slope_diff_lower {R t1 t2 : ℝ} (hR : 0 < R) (h1 : |t1| < R) (h2 : |t2| < R) (h : t2 ≤ t1) :
    (t1 - t2) / R ≤ phiR R t1 - phiR R t2 := by
  have := phiR_sub_monotone hR ⟨(abs_lt.mp h2).1, (abs_lt.mp h2).2⟩
    ⟨(abs_lt.mp h1).1, (abs_lt.mp h1).2⟩ h
  simp only at this
  have e : (t1 - t2) / R = t1 / R - t2 / R := sub_div _ _ _
  linarith

lemma slope_sum_lower {R t1 t2 : ℝ} (hR : 0 < R) (h1 : |t1| < R) (h2 : |t2| < R) (h : 0 ≤ t1 + t2) :
    (t1 + t2) / R ≤ phiR R t1 + phiR R t2 := by
  have h2' : |-t2| < R := by rwa [abs_neg]
  have := slope_diff_lower hR h1 h2' (by linarith)
  rw [phiR_neg] at this
  have e : (t1 - -t2) / R = (t1 + t2) / R := by ring_nf
  linarith

lemma kap_trivial_bound {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) :
    |∫ x in c..d, kap (f x)| ≤ (d - c) / 12 := by
  have := norm_integral_le_of_norm_le_const (a := c) (b := d) (C := 1 / 12) (f := fun x => kap (f x))
    (fun x _ => by rw [Real.norm_eq_abs]; exact abs_kap_le _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ d - c)] at this
  linarith

lemma div_RL_le {R A B : ℝ} (_hR : 0 < R) (h : A / R ≤ B) : A / (R * L) ≤ B / L := by
  rw [← div_div]; exact div_le_div_of_nonneg_right h L_pos.le

/-! ### Pair estimates on the interior -/

section Pair

variable {R y1 y2 c : ℝ}

/-- Strict interior condition on `[a, b]`. -/
def InDisk (R y1 y2 a b : ℝ) : Prop := ∀ x ∈ Icc a b, |y1 - x| < R ∧ |y2 - x| < R

lemma sqc2_deriv {a b : ℝ} (hin : InDisk R y1 y2 a b) (σ : ℝ) :
    ∀ x ∈ Icc a b, HasDerivAt (fun x => (sqc R y1 x + σ * sqc R y2 x) / L + c)
      ((phiR R (y1 - x) + σ * phiR R (y2 - x)) / L) x := by
  intro x hx
  have := (((hasDerivAt_sqc (hin x hx).1).add ((hasDerivAt_sqc (hin x hx).2).const_mul σ)).div_const L).add_const c
  exact this

lemma sqc2_deriv2 {a b : ℝ} (hin : InDisk R y1 y2 a b) (σ : ℝ) :
    ∀ x ∈ Icc a b, HasDerivAt (fun x => (phiR R (y1 - x) + σ * phiR R (y2 - x)) / L)
      ((-(R ^ 2) / sqc R y1 x ^ 3 + σ * (-(R ^ 2) / sqc R y2 x ^ 3)) / L) x := by
  intro x hx
  exact ((hasDerivAt_phiR_comp (hin x hx).1).add
    ((hasDerivAt_phiR_comp (hin x hx).2).const_mul σ)).div_const L

lemma sqc2_deriv2_cont {a b : ℝ} (hin : InDisk R y1 y2 a b) (σ : ℝ) :
    ContinuousOn (fun x => (-(R ^ 2) / sqc R y1 x ^ 3 + σ * (-(R ^ 2) / sqc R y2 x ^ 3)) / L) (Icc a b) := by
  apply ContinuousOn.div_const
  apply ContinuousOn.add
  · exact (continuousOn_const).div ((sqc_continuous R y1).continuousOn.pow 3)
      (fun x hx => pow_ne_zero 3 (ne_of_gt (sqc_pos (hin x hx).1)))
  · exact continuousOn_const.mul ((continuousOn_const).div ((sqc_continuous R y2).continuousOn.pow 3)
      (fun x hx => pow_ne_zero 3 (ne_of_gt (sqc_pos (hin x hx).2))))

lemma InDisk.mono {a b a' b' : ℝ} (h : InDisk R y1 y2 a b) (h1 : a ≤ a') (h2 : b' ≤ b) :
    InDisk R y1 y2 a' b' := fun x hx => h x ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩

/-- Difference pairs on a strict-interior interval. -/
lemma pair_diff_interior {a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (hin : InDisk R y1 y2 a b)
    (hne : y1 ≠ y2) :
    |∫ x in a..b, kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + c)| ≤ R * L / (8 * |y1 - y2|) := by
  have hL := L_pos
  have hΔ : 0 < |y1 - y2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set lam := |y1 - y2| / (R * L) with hlam
  have hlam0 : 0 < lam := div_pos hΔ (mul_pos hR hL)
  have hbound : 1 / (16 * lam) = R * L / (16 * |y1 - y2|) := by
    rw [hlam]; field_simp
  have hpiece : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b →
      ((∀ x ∈ Icc a' b', (y1 + y2) / 2 ≤ x) ∨ (∀ x ∈ Icc a' b', x ≤ (y1 + y2) / 2)) →
      |∫ x in a'..b', kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + c)| ≤ R * L / (16 * |y1 - y2|) := by
    intro a' b' h1 h2 h3 hside
    have hin' := hin.mono h1 h3
    rw [← hbound]
    apply vdc1_abs h2 hlam0 (sqc2_deriv hin' (-1)) (sqc2_deriv2 hin' (-1)) (sqc2_deriv2_cont hin' (-1))
    · -- `|f'| ≥ λ`
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; intro x hx
        have hs := slope_diff_lower hR (hin' x hx).2 (hin' x hx).1 (by linarith : y1 - x ≤ y2 - x)
        have e : |y1 - y2| = (y2 - x) - (y1 - x) := by
          rw [abs_sub_comm, abs_of_pos (by linarith)]; ring
        have := div_RL_le hR hs
        rw [hlam, e]
        rw [show (phiR R (y1 - x) + -1 * phiR R (y2 - x)) / L =
          -((phiR R (y2 - x) - phiR R (y1 - x)) / L) by ring]
        linarith
      · left; intro x hx
        have hs := slope_diff_lower hR (hin' x hx).1 (hin' x hx).2 (by linarith : y2 - x ≤ y1 - x)
        have e : |y1 - y2| = (y1 - x) - (y2 - x) := by
          rw [abs_of_pos (by linarith)]; ring
        have := div_RL_le hR hs
        rw [hlam, e]
        rw [show (phiR R (y1 - x) + -1 * phiR R (y2 - x)) / L =
          (phiR R (y1 - x) - phiR R (y2 - x)) / L by ring]
        exact this
    · -- constant sign of `f''`
      have key : ∀ x ∈ Icc a' b', (y2 - y1) * (y1 + y2 - 2 * x) ≤ 0 →
          (-(R ^ 2) / sqc R y1 x ^ 3 + (-1) * (-(R ^ 2) / sqc R y2 x ^ 3)) / L ≤ 0 := by
        intro x hx hneg
        have s1 := sqc_pos (hin' x hx).1; have s2 := sqc_pos (hin' x hx).2
        have e1 := sqc_sq (hin' x hx).1; have e2 := sqc_sq (hin' x hx).2
        -- `s₁ ≤ s₂` since `(y1-x)² ≥ (y2-x)²`
        have hss : sqc R y1 x ≤ sqc R y2 x := by
          nlinarith [sq_nonneg (sqc R y1 x - sqc R y2 x)]
        have h3 : sqc R y1 x ^ 3 ≤ sqc R y2 x ^ 3 := pow_le_pow_left₀ s1.le hss 3
        apply div_nonpos_of_nonpos_of_nonneg _ hL.le
        rw [show -(R ^ 2) / sqc R y1 x ^ 3 + (-1) * (-(R ^ 2) / sqc R y2 x ^ 3) =
          R ^ 2 * (1 / sqc R y2 x ^ 3 - 1 / sqc R y1 x ^ 3) by ring]
        apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg R)
        rw [sub_nonpos]; exact one_div_le_one_div_of_le (pow_pos s1 3) h3
      have key' : ∀ x ∈ Icc a' b', 0 ≤ (y2 - y1) * (y1 + y2 - 2 * x) →
          0 ≤ (-(R ^ 2) / sqc R y1 x ^ 3 + (-1) * (-(R ^ 2) / sqc R y2 x ^ 3)) / L := by
        intro x hx hpos
        have s1 := sqc_pos (hin' x hx).1; have s2 := sqc_pos (hin' x hx).2
        have e1 := sqc_sq (hin' x hx).1; have e2 := sqc_sq (hin' x hx).2
        have hss : sqc R y2 x ≤ sqc R y1 x := by
          nlinarith [sq_nonneg (sqc R y1 x - sqc R y2 x)]
        have h3 : sqc R y2 x ^ 3 ≤ sqc R y1 x ^ 3 := pow_le_pow_left₀ s2.le hss 3
        apply div_nonneg _ hL.le
        rw [show -(R ^ 2) / sqc R y1 x ^ 3 + (-1) * (-(R ^ 2) / sqc R y2 x ^ 3) =
          R ^ 2 * (1 / sqc R y2 x ^ 3 - 1 / sqc R y1 x ^ 3) by ring]
        apply mul_nonneg (sq_nonneg R)
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (pow_pos s2 3) h3
      rcases le_total y1 y2 with hy | hy <;> rcases hside with hs | hs
      · right; intro x hx; apply key x hx; nlinarith [hs x hx]
      · left; intro x hx; apply key' x hx; nlinarith [hs x hx]
      · left; intro x hx; apply key' x hx; nlinarith [hs x hx]
      · right; intro x hx; apply key x hx; nlinarith [hs x hx]
  have hcont : ContinuousOn (fun x => (sqc R y1 x + (-1) * sqc R y2 x) / L + c) (Icc a b) := by
    exact (((sqc_continuous R y1).add (continuous_const.mul (sqc_continuous R y2))).div_const L
      |>.add continuous_const).continuousOn
  have h8 : R * L / (8 * |y1 - y2|) = R * L / (16 * |y1 - y2|) + R * L / (16 * |y1 - y2|) := by
    field_simp; ring
  rw [h8]
  apply split_at (c := (y1 + y2) / 2) hab (kap_comp_intervalIntegrable hab hcont)
    (by positivity) (by positivity)
  · intro b' hb' hbc
    exact hpiece a b' le_rfl hb'.1 hb'.2 (Or.inr fun x hx => le_trans hx.2 hbc)
  · intro a' ha' hca
    exact hpiece a' b ha'.1 ha'.2 le_rfl (Or.inl fun x hx => le_trans hca hx.1)

/-- Sum pairs on a strict-interior interval. -/
lemma pair_sum_interior {a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (hin : InDisk R y1 y2 a b) :
    |∫ x in a..b, kap ((sqc R y1 x + 1 * sqc R y2 x) / L + c)| ≤ Real.sqrt (R * L) / 4 := by
  have hL := L_pos
  set ρ := Real.sqrt (R * L) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (mul_pos hR hL)
  have hρ2 : ρ ^ 2 = R * L := Real.sq_sqrt (mul_pos hR hL).le
  set m := (y1 + y2) / 2
  set lam := 2 * ρ / (R * L) with hlam
  have hlam0 : 0 < lam := div_pos (by linarith) (mul_pos hR hL)
  have hb1 : 1 / (16 * lam) = ρ / 32 := by
    rw [hlam]; field_simp; rw [← hρ2]; ring
  have hcont : ContinuousOn (fun x => (sqc R y1 x + 1 * sqc R y2 x) / L + c) (Icc a b) :=
    (((sqc_continuous R y1).add (continuous_const.mul (sqc_continuous R y2))).div_const L
      |>.add continuous_const).continuousOn
  have hsign : ∀ a' b', a ≤ a' → b' ≤ b → ∀ x ∈ Icc a' b',
      (-(R ^ 2) / sqc R y1 x ^ 3 + 1 * (-(R ^ 2) / sqc R y2 x ^ 3)) / L ≤ 0 := by
    intro a' b' h1 h3 x hx
    have hin' := hin.mono h1 h3
    have s1 := sqc_pos (hin' x hx).1; have s2 := sqc_pos (hin' x hx).2
    apply div_nonpos_of_nonpos_of_nonneg _ hL.le
    have : 0 ≤ R ^ 2 / sqc R y1 x ^ 3 := by positivity
    have : 0 ≤ R ^ 2 / sqc R y2 x ^ 3 := by positivity
    rw [neg_div, neg_div]; linarith
  have hleft : ∀ b' ∈ Icc a b, b' ≤ m - ρ →
      |∫ x in a..b', kap ((sqc R y1 x + 1 * sqc R y2 x) / L + c)| ≤ ρ / 32 := by
    intro b' hb' hbc
    have hin' := hin.mono le_rfl hb'.2
    rw [← hb1]
    apply vdc1_abs hb'.1 hlam0 (sqc2_deriv hin' 1) (sqc2_deriv2 hin' 1) (sqc2_deriv2_cont hin' 1)
    · left; intro x hx
      have hx' : x ≤ m - ρ := le_trans hx.2 hbc
      simp only [m] at hx'
      have hs := slope_sum_lower hR (hin' x hx).1 (hin' x hx).2 (by linarith)
      have h2 : 2 * ρ / R ≤ phiR R (y1 - x) + phiR R (y2 - x) :=
        le_trans (div_le_div_of_nonneg_right (show 2 * ρ ≤ (y1 - x) + (y2 - x) by linarith) hR.le) hs
      have := div_RL_le hR h2
      rw [hlam, show (phiR R (y1 - x) + 1 * phiR R (y2 - x)) / L =
        (phiR R (y1 - x) + phiR R (y2 - x)) / L by ring]
      exact this
    · right; exact hsign a b' le_rfl hb'.2
  have hright : ∀ a' ∈ Icc a b, m + ρ ≤ a' →
      |∫ x in a'..b, kap ((sqc R y1 x + 1 * sqc R y2 x) / L + c)| ≤ ρ / 32 := by
    intro a' ha' hca
    have hin' := hin.mono ha'.1 le_rfl
    rw [← hb1]
    apply vdc1_abs ha'.2 hlam0 (sqc2_deriv hin' 1) (sqc2_deriv2 hin' 1) (sqc2_deriv2_cont hin' 1)
    · right; intro x hx
      have hx' : m + ρ ≤ x := le_trans hca hx.1
      simp only [m] at hx'
      have hn1 : |-(y1 - x)| < R := by rw [abs_neg]; exact (hin' x hx).1
      have hn2 : |-(y2 - x)| < R := by rw [abs_neg]; exact (hin' x hx).2
      have hs := slope_sum_lower hR hn1 hn2 (by linarith)
      rw [phiR_neg, phiR_neg] at hs
      have h2 : 2 * ρ / R ≤ -(phiR R (y1 - x) + phiR R (y2 - x)) :=
        le_trans (div_le_div_of_nonneg_right (show 2 * ρ ≤ -(y1 - x) + -(y2 - x) by linarith) hR.le)
          (by linarith)
      have := div_RL_le hR h2
      rw [hlam, show (phiR R (y1 - x) + 1 * phiR R (y2 - x)) / L =
        -(-(phiR R (y1 - x) + phiR R (y2 - x)) / L) by ring]
      linarith
    · right; exact hsign a' b ha'.1 le_rfl
  have htot : Real.sqrt (R * L) / 4 ≥ ρ / 32 + (2 * ρ / 12 + ρ / 32) := by
    rw [← hρ]; linarith
  refine le_trans ?_ htot
  apply split_at (c := m - ρ) hab (kap_comp_intervalIntegrable hab hcont) (by positivity) (by positivity)
    hleft
  intro a' ha' hca
  apply split_at (c := m + ρ) ha'.2
    (kap_comp_intervalIntegrable ha'.2 (hcont.mono (Icc_subset_Icc ha'.1 le_rfl)))
    (by positivity) (by positivity)
  · intro b' hb' hbc
    refine le_trans (kap_trivial_bound hb'.1) ?_
    linarith [hb'.1]
  · intro a'' ha'' hca'
    exact hright a'' ⟨le_trans ha'.1 ha''.1, ha''.2⟩ hca'

end Pair

/-! ### Closed intervals and the four-term pair correlation -/

/-- Both rows meet the disk (non-strictly) on all of `[a, b]`. -/
def InDiskC (R y1 y2 a b : ℝ) : Prop := ∀ x ∈ Icc a b, |y1 - x| ≤ R ∧ |y2 - x| ≤ R

lemma InDiskC.interior {R y1 y2 a b a' b' : ℝ} (h : InDiskC R y1 y2 a b) (hab : a ≤ b)
    (h1 : a < a') (h2 : b' < b) : InDisk R y1 y2 a' b' := by
  intro x hx
  have ha := h a ⟨le_rfl, hab⟩; have hb := h b ⟨hab, le_rfl⟩
  have hxa : a < x := lt_of_lt_of_le h1 hx.1
  have hxb : x < b := lt_of_le_of_lt hx.2 h2
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨a1, a2⟩ := abs_le.mp ha1; obtain ⟨a3, a4⟩ := abs_le.mp ha2
  obtain ⟨b1, b2⟩ := abs_le.mp hb1; obtain ⟨b3, b4⟩ := abs_le.mp hb2
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma kap_sqc_intervalIntegrable (R y1 y2 σ c a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun x => kap ((sqc R y1 x + σ * sqc R y2 x) / L + c)) volume a b :=
  kap_comp_intervalIntegrable hab
    (((sqc_continuous R y1).add (continuous_const.mul (sqc_continuous R y2))).div_const L
      |>.add continuous_const).continuousOn

lemma pair_diff_closed {R y1 y2 c a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (hin : InDiskC R y1 y2 a b)
    (hne : y1 ≠ y2) :
    |∫ x in a..b, kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + c)| ≤ R * L / (8 * |y1 - y2|) := by
  have hΔ : 0 < |y1 - y2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  apply bound_of_interior hab (by have := L_pos; positivity)
    (kap_sqc_intervalIntegrable R y1 y2 (-1) c a b hab) (fun x => abs_kap_le _)
  intro a' b' h1 h2 h3
  exact pair_diff_interior hR h2 (hin.interior hab h1 h3) hne

lemma pair_sum_closed {R y1 y2 c a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (hin : InDiskC R y1 y2 a b) :
    |∫ x in a..b, kap ((sqc R y1 x + 1 * sqc R y2 x) / L + c)| ≤ Real.sqrt (R * L) / 4 := by
  apply bound_of_interior hab (by positivity)
    (kap_sqc_intervalIntegrable R y1 y2 1 c a b hab) (fun x => abs_kap_le _)
  intro a' b' h1 h2 h3
  exact pair_sum_interior hR h2 (hin.interior hab h1 h3)

/-- The `x₁`-averaged product of the lattice errors of two rows (heights `y1, y2`, offsets
`α1 L, α2 L`), as a function of the window height `x`. -/
def pairCorr (R y1 y2 α1 α2 x : ℝ) : ℝ :=
  kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + -(α1 - α2)) +
  kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + (α1 - α2)) -
  kap ((sqc R y1 x + 1 * sqc R y2 x) / L + -(α1 - α2)) -
  kap ((sqc R y1 x + 1 * sqc R y2 x) / L + (α1 - α2))

lemma pairCorr_intervalIntegrable (R y1 y2 α1 α2 a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (pairCorr R y1 y2 α1 α2) volume a b := by
  unfold pairCorr
  exact (((kap_sqc_intervalIntegrable _ _ _ _ _ _ _ hab).add
    (kap_sqc_intervalIntegrable _ _ _ _ _ _ _ hab)).sub
    (kap_sqc_intervalIntegrable _ _ _ _ _ _ _ hab)).sub (kap_sqc_intervalIntegrable _ _ _ _ _ _ _ hab)

lemma abs_pairCorr_le (R y1 y2 α1 α2 x : ℝ) : |pairCorr R y1 y2 α1 α2 x| ≤ 1 / 3 := by
  unfold pairCorr
  have h1 := abs_kap_le ((sqc R y1 x + (-1) * sqc R y2 x) / L + -(α1 - α2))
  have h2 := abs_kap_le ((sqc R y1 x + (-1) * sqc R y2 x) / L + (α1 - α2))
  have h3 := abs_kap_le ((sqc R y1 x + 1 * sqc R y2 x) / L + -(α1 - α2))
  have h4 := abs_kap_le ((sqc R y1 x + 1 * sqc R y2 x) / L + (α1 - α2))
  rw [abs_le] at h1 h2 h3 h4 ⊢; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

lemma pairCorr_trivial {R y1 y2 α1 α2 a b : ℝ} (hab : a ≤ b) :
    |∫ x in a..b, pairCorr R y1 y2 α1 α2 x| ≤ (b - a) / 3 := by
  have := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1 / 3)
    (f := pairCorr R y1 y2 α1 α2) (fun x _ => by rw [Real.norm_eq_abs]; exact abs_pairCorr_le _ _ _ _ _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
  linarith

/-- **Pair bound.** For distinct heights, the integrated pair correlation is
`O(R L / |y₁ - y₂| + √(R L))`. -/
lemma pairCorr_bound {R y1 y2 α1 α2 a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (hin : InDiskC R y1 y2 a b)
    (hne : y1 ≠ y2) :
    |∫ x in a..b, pairCorr R y1 y2 α1 α2 x| ≤ R * L / (4 * |y1 - y2|) + Real.sqrt (R * L) / 2 := by
  have i1 := kap_sqc_intervalIntegrable R y1 y2 (-1) (-(α1 - α2)) a b hab
  have i2 := kap_sqc_intervalIntegrable R y1 y2 (-1) (α1 - α2) a b hab
  have i3 := kap_sqc_intervalIntegrable R y1 y2 1 (-(α1 - α2)) a b hab
  have i4 := kap_sqc_intervalIntegrable R y1 y2 1 (α1 - α2) a b hab
  have e : ∫ x in a..b, pairCorr R y1 y2 α1 α2 x =
      (∫ x in a..b, kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + -(α1 - α2))) +
      (∫ x in a..b, kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + (α1 - α2))) -
      (∫ x in a..b, kap ((sqc R y1 x + 1 * sqc R y2 x) / L + -(α1 - α2))) -
      (∫ x in a..b, kap ((sqc R y1 x + 1 * sqc R y2 x) / L + (α1 - α2))) := by
    unfold pairCorr
    rw [intervalIntegral.integral_sub ((i1.add i2).sub i3) i4, intervalIntegral.integral_sub (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2]
  rw [e]
  have b1 := pair_diff_closed (c := -(α1 - α2)) hR hab hin hne
  have b2 := pair_diff_closed (c := α1 - α2) hR hab hin hne
  have b3 := pair_sum_closed (c := -(α1 - α2)) hR hab hin
  have b4 := pair_sum_closed (c := α1 - α2) hR hab hin
  have hΔ : 0 < |y1 - y2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have e2 : R * L / (4 * |y1 - y2|) = R * L / (8 * |y1 - y2|) + R * L / (8 * |y1 - y2|) := by
    field_simp; ring
  rw [e2]
  set A1 := ∫ x in a..b, kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + -(α1 - α2))
  set A2 := ∫ x in a..b, kap ((sqc R y1 x + (-1) * sqc R y2 x) / L + (α1 - α2))
  set A3 := ∫ x in a..b, kap ((sqc R y1 x + 1 * sqc R y2 x) / L + -(α1 - α2))
  set A4 := ∫ x in a..b, kap ((sqc R y1 x + 1 * sqc R y2 x) / L + (α1 - α2))
  rw [abs_le] at b1 b2 b3 b4 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

end

end TorquatoStillinger
