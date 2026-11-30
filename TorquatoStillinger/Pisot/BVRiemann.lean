module

public import TorquatoStillinger.Pisot.ProfileTools
public import TorquatoStillinger.Pisot.Abel

@[expose] public section


/-!
# Riemann sums and Abel sums against the shifted chord difference `Hsh`

* `riemann_mono`: for monotone `u` and nodes `t₀ ≤ … ≤ t_N` with steps `≤ s`,
  `|Σ (t_{j+1} - t_j) u(t_j) - ∫_{t₀}^{t_N} u| ≤ s (u(t_N) - u(t₀))`;
* `Hsh R Δ = hU - hV` with `hU`, `hV` monotone on `ℝ`, valued in `[0, Vb]` (`0 < Δ < R`);
* `level_sum_bound`: if the coefficients and the steps are affine in the same `0/1` letter
  `β_j`, then `|Σ coef_j Hsh(t_j)|` is bounded by `|A|·(Riemann error) + |B|·(Abel error)`.

These are the analytic ingredients of the sharp `O(R)` bound for period doubling.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

/-! ### Riemann sums of monotone functions -/

theorem riemann_mono (u : ℝ → ℝ) (hu : Monotone u) (t : ℕ → ℝ) (N : ℕ) (s : ℝ)
    (ht : ∀ j < N, t j ≤ t (j + 1)) (hs : ∀ j < N, t (j + 1) - t j ≤ s) :
    |∑ j ∈ range N, (t (j + 1) - t j) * u (t j) - ∫ x in (t 0)..(t N), u x| ≤ s * (u (t N) - u (t 0)) := by
  have hint : ∀ j < N, IntervalIntegrable u volume (t j) (t (j + 1)) :=
    fun j _ => hu.intervalIntegrable
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint, ← sum_sub_distrib]
  have hterm : ∀ j < N, |(t (j + 1) - t j) * u (t j) - ∫ x in (t j)..(t (j + 1)), u x| ≤
      s * (u (t (j + 1)) - u (t j)) := by
    intro j hj
    have hab := ht j hj
    have hlo : (t (j + 1) - t j) * u (t j) ≤ ∫ x in (t j)..(t (j + 1)), u x := by
      have := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint j hj)
        (fun x hx => hu hx.1)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    have hhi : ∫ x in (t j)..(t (j + 1)), u x ≤ (t (j + 1) - t j) * u (t (j + 1)) := by
      have := intervalIntegral.integral_mono_on hab (hint j hj) intervalIntegrable_const
        (fun x hx => hu hx.2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    have hdu : 0 ≤ u (t (j + 1)) - u (t j) := by linarith [hu hab]
    rw [abs_le]; constructor
    · have : (t (j + 1) - t j) * (u (t (j + 1)) - u (t j)) ≤ s * (u (t (j + 1)) - u (t j)) :=
        mul_le_mul_of_nonneg_right (hs j hj) hdu
      nlinarith
    · have hs0 : 0 ≤ s := by linarith [hs j hj]
      nlinarith [mul_nonneg hs0 hdu]
  calc _ ≤ ∑ j ∈ range N, |(t (j + 1) - t j) * u (t j) - ∫ x in (t j)..(t (j + 1)), u x| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range N, s * (u (t (j + 1)) - u (t j)) :=
        sum_le_sum fun j hj => hterm j (mem_range.mp hj)
    _ = s * (u (t N) - u (t 0)) := by rw [← mul_sum, sum_range_sub (fun j => u (t j))]

/-! ### Monotone decomposition of `Hsh` -/

lemma Hsh_anti_left {R Δ : ℝ} (hR : 0 < R) (hΔR : Δ ≤ R) : AntitoneOn (Hsh R Δ) (Iic (-R)) := by
  intro s hs t ht hst
  simp only [Set.mem_Iic] at hs ht
  have e : ∀ u, u ≤ -R → Hsh R Δ u = -chordLen R (u + Δ) := by
    intro u hu; unfold Hsh
    rw [chordLen_eq_zero_of_abs_ge (y := u) hR.le (by rw [abs_of_neg (by linarith)]; linarith)]; ring
  rw [e s hs, e t ht]
  have := chordLen_mono_neg R (show s + Δ ≤ t + Δ by linarith) (by linarith)
  linarith

lemma Hsh_eq_zero_left {R Δ t : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (ht : t ≤ -R - Δ) : Hsh R Δ t = 0 := by
  unfold Hsh
  rw [chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonpos (by linarith)]; linarith),
    chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonpos (by linarith)]; linarith), sub_zero]

lemma Hsh_eq_zero_right {R Δ t : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (ht : R ≤ t) : Hsh R Δ t = 0 := by
  unfold Hsh
  rw [chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonneg (by linarith)]; linarith),
    chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonneg (by linarith)]; linarith), sub_zero]

/-- Increasing part. -/
def hU (R Δ t : ℝ) : ℝ := Hsh R Δ (max (-R) (min t (R - Δ))) - Hsh R Δ (-R)
/-- Decreasing part (with sign flipped, so it is increasing). -/
def hV (R Δ t : ℝ) : ℝ := -Hsh R Δ (min t (-R)) - Hsh R Δ (max t (R - Δ)) + Hsh R Δ (R - Δ)
/-- Common range bound. -/
def hVb (R Δ : ℝ) : ℝ := Hsh R Δ (R - Δ) - Hsh R Δ (-R)

section decomp
variable {R Δ : ℝ} (hR : 0 < R) (hΔ : 0 < Δ) (hΔR : Δ < R)
include hR hΔ hΔR

lemma Hsh_eq_hU_sub_hV (t : ℝ) : Hsh R Δ t = hU R Δ t - hV R Δ t := by
  unfold hU hV
  rcases le_total t (-R) with h1 | h1
  · rw [min_eq_left (show t ≤ R - Δ by linarith), max_eq_left h1, min_eq_left h1,
      max_eq_right (show t ≤ R - Δ by linarith)]; ring
  · rcases le_total t (R - Δ) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, min_eq_right h1, max_eq_right h2]; ring
    · rw [min_eq_right h2, max_eq_right (show -R ≤ R - Δ by linarith), min_eq_right (by linarith),
        max_eq_left h2]; ring

lemma hU_mono : Monotone (hU R Δ) := by
  intro s t hst
  unfold hU
  have hm := Hsh_mono hR hΔ hΔR
  have hc : ∀ x, max (-R) (min x (R - Δ)) ∈ Icc (-R) (R - Δ) := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have := hm (hc s) (hc t) (max_le_max le_rfl (min_le_min hst le_rfl))
  linarith

lemma hV_mono : Monotone (hV R Δ) := by
  intro s t hst
  unfold hV
  have h1 := Hsh_anti_left hR hΔR.le (Set.mem_Iic.mpr (min_le_right s (-R)))
    (Set.mem_Iic.mpr (min_le_right t (-R))) (min_le_min hst le_rfl)
  have h2 := Hsh_anti hR hΔ hΔR.le (Set.mem_Ici.mpr (le_max_right s (R - Δ)))
    (Set.mem_Ici.mpr (le_max_right t (R - Δ))) (max_le_max hst le_rfl)
  linarith

lemma hU_range (t : ℝ) : 0 ≤ hU R Δ t ∧ hU R Δ t ≤ hVb R Δ := by
  unfold hU hVb
  have hm := Hsh_mono hR hΔ hΔR
  have hc : max (-R) (min t (R - Δ)) ∈ Icc (-R) (R - Δ) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hl : (-R) ∈ Icc (-R) (R - Δ) := ⟨le_rfl, by linarith⟩
  have hr : (R - Δ) ∈ Icc (-R) (R - Δ) := ⟨by linarith, le_rfl⟩
  constructor
  · linarith [hm hl hc hc.1]
  · linarith [hm hc hr hc.2]

lemma hV_range (t : ℝ) : 0 ≤ hV R Δ t ∧ hV R Δ t ≤ hVb R Δ := by
  unfold hV hVb
  have ha := Hsh_anti_left hR hΔR.le
  have hb := Hsh_anti hR hΔ hΔR.le
  -- bounds on the left piece
  have l1 : Hsh R Δ (-R) ≤ Hsh R Δ (min t (-R)) :=
    ha (Set.mem_Iic.mpr (min_le_right t (-R))) (Set.mem_Iic.mpr le_rfl)
      (min_le_right _ _)
  have l2 : Hsh R Δ (min t (-R)) ≤ 0 := by
    have := ha (Set.mem_Iic.mpr (le_trans (min_le_left (min t (-R)) (-R - Δ)) (min_le_right t (-R))))
      (Set.mem_Iic.mpr (min_le_right t (-R))) (min_le_left (min t (-R)) (-R - Δ))
    rw [Hsh_eq_zero_left hR.le hΔ.le (min_le_right _ _)] at this; exact this
  -- bounds on the right piece
  have r1 : Hsh R Δ (max t (R - Δ)) ≤ Hsh R Δ (R - Δ) :=
    hb (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_max_right t (R - Δ)))
      (le_max_right _ _)
  have r2 : 0 ≤ Hsh R Δ (max t (R - Δ)) := by
    have := hb (Set.mem_Ici.mpr (le_max_right t (R - Δ)))
      (Set.mem_Ici.mpr (le_trans (le_max_right t (R - Δ)) (le_max_left _ R)))
      (le_max_left _ _)
    rw [Hsh_eq_zero_right hR.le hΔ.le (le_max_right _ _)] at this; exact this
  constructor <;> linarith

lemma hVb_le : hVb R Δ ≤ 2 * ((2 / L) * Real.sqrt (2 * (R + Δ) * Δ)) := by
  unfold hVb
  have h1 := abs_Hsh_le R Δ (R - Δ) hR.le hΔ.le
  have h2 := abs_Hsh_le R Δ (-R) hR.le hΔ.le
  rw [abs_le] at h1 h2
  linarith [h1.2, h2.1]

/-- Riemann sums of `Hsh` along monotone nodes. -/
theorem riemann_Hsh (t : ℕ → ℝ) (N : ℕ) (s : ℝ)
    (ht : ∀ j < N, t j ≤ t (j + 1)) (hs : ∀ j < N, t (j + 1) - t j ≤ s) (hs0 : 0 ≤ s) :
    |∑ j ∈ range N, (t (j + 1) - t j) * Hsh R Δ (t j) - ∫ x in (t 0)..(t N), Hsh R Δ x| ≤
      s * (2 * hVb R Δ) := by
  have e1 : ∑ j ∈ range N, (t (j + 1) - t j) * Hsh R Δ (t j) =
      ∑ j ∈ range N, (t (j + 1) - t j) * hU R Δ (t j) - ∑ j ∈ range N, (t (j + 1) - t j) * hV R Δ (t j) := by
    rw [← sum_sub_distrib]; congr 1; ext j; rw [Hsh_eq_hU_sub_hV hR hΔ hΔR]; ring
  have e2 : ∫ x in (t 0)..(t N), Hsh R Δ x = (∫ x in (t 0)..(t N), hU R Δ x) - ∫ x in (t 0)..(t N), hV R Δ x := by
    rw [← intervalIntegral.integral_sub (hU_mono hR hΔ hΔR).intervalIntegrable
      (hV_mono hR hΔ hΔR).intervalIntegrable]
    congr 1; ext x; exact Hsh_eq_hU_sub_hV hR hΔ hΔR x
  have hu := riemann_mono _ (hU_mono hR hΔ hΔR) t N s ht hs
  have hv := riemann_mono _ (hV_mono hR hΔ hΔR) t N s ht hs
  have ru0 := hU_range hR hΔ hΔR (t 0); have ruN := hU_range hR hΔ hΔR (t N)
  have rv0 := hV_range hR hΔ hΔR (t 0); have rvN := hV_range hR hΔ hΔR (t N)
  have b1 : s * (hU R Δ (t N) - hU R Δ (t 0)) ≤ s * hVb R Δ := mul_le_mul_of_nonneg_left (by linarith) hs0
  have b2 : s * (hV R Δ (t N) - hV R Δ (t 0)) ≤ s * hVb R Δ := mul_le_mul_of_nonneg_left (by linarith) hs0
  rw [e1, e2]
  have := abs_sub (∑ j ∈ range N, (t (j + 1) - t j) * hU R Δ (t j) - ∫ x in (t 0)..(t N), hU R Δ x)
    (∑ j ∈ range N, (t (j + 1) - t j) * hV R Δ (t j) - ∫ x in (t 0)..(t N), hV R Δ x)
  calc _ = |(∑ j ∈ range N, (t (j + 1) - t j) * hU R Δ (t j) - ∫ x in (t 0)..(t N), hU R Δ x) -
        (∑ j ∈ range N, (t (j + 1) - t j) * hV R Δ (t j) - ∫ x in (t 0)..(t N), hV R Δ x)| := by ring_nf
    _ ≤ _ := this
    _ ≤ _ := by linarith

/-- Total variation of `Hsh` along monotone nodes. -/
theorem tv_Hsh (t : ℕ → ℝ) (N : ℕ) (ht : ∀ j < N, t j ≤ t (j + 1)) :
    ∑ j ∈ range N, |Hsh R Δ (t (j + 1)) - Hsh R Δ (t j)| ≤ 2 * hVb R Δ := by
  have hu := sum_abs_diff_mono (fun j => hU R Δ (t j)) N (fun j hj => hU_mono hR hΔ hΔR (ht j hj))
  have hv := sum_abs_diff_mono (fun j => hV R Δ (t j)) N (fun j hj => hV_mono hR hΔ hΔR (ht j hj))
  have ru0 := hU_range hR hΔ hΔR (t 0); have ruN := hU_range hR hΔ hΔR (t N)
  have rv0 := hV_range hR hΔ hΔR (t 0); have rvN := hV_range hR hΔ hΔR (t N)
  calc _ ≤ ∑ j ∈ range N, (|hU R Δ (t (j + 1)) - hU R Δ (t j)| + |hV R Δ (t (j + 1)) - hV R Δ (t j)|) := by
        apply sum_le_sum; intro j _
        rw [Hsh_eq_hU_sub_hV hR hΔ hΔR, Hsh_eq_hU_sub_hV hR hΔ hΔR]
        have := abs_sub (hU R Δ (t (j + 1)) - hU R Δ (t j)) (hV R Δ (t (j + 1)) - hV R Δ (t j))
        calc _ = |(hU R Δ (t (j + 1)) - hU R Δ (t j)) - (hV R Δ (t (j + 1)) - hV R Δ (t j))| := by ring_nf
          _ ≤ _ := this
    _ = _ := by rw [sum_add_distrib, hu, hv]
    _ ≤ _ := by linarith

end decomp

/-! ### Abel summation with a bounded-variation weight -/

theorem abel_tv (c g : ℕ → ℝ) (N : ℕ) (T : ℝ) (hT : ∀ k ≤ N, |∑ j ∈ range k, c j| ≤ T) :
    |∑ j ∈ range N, c j * g j| ≤ T * (|g N| + ∑ j ∈ range N, |g (j + 1) - g j|) := by
  set S : ℕ → ℝ := fun k => ∑ j ∈ range k, c j
  have hS : ∀ i, S (i + 1) - S i = c i := fun i => by simp [S, sum_range_succ]
  have e := abel_S S g N
  simp only [hS] at e
  have hS0 : S 0 = 0 := by simp [S]
  rw [e, hS0, zero_mul, sub_zero]
  have hT0 : 0 ≤ T := le_trans (abs_nonneg _) (hT 0 (Nat.zero_le _))
  have h1 : |S N * g N| ≤ T * |g N| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hT N le_rfl) (abs_nonneg _)
  have h2 : |∑ i ∈ range N, S (i + 1) * (g (i + 1) - g i)| ≤ T * ∑ j ∈ range N, |g (j + 1) - g j| := by
    rw [mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hT (i + 1) (by have := mem_range.mp hi; omega)) (abs_nonneg _)
  calc _ ≤ |S N * g N| + |∑ i ∈ range N, S (i + 1) * (g (i + 1) - g i)| := abs_sub _ _
    _ ≤ _ := by rw [mul_add]; linarith

/-! ### Integral of `Hsh` over a window -/

lemma integral_Hsh_window {R Δ a b : ℝ} (hR : 0 ≤ R) (hΔ : 0 ≤ Δ) (hΔR : Δ ≤ R)
    (ha : a ≤ -R) (hb : R ≤ b) :
    |∫ x in a..b, Hsh R Δ x| ≤ Δ * ((2 / L) * Real.sqrt (2 * R * Δ)) := by
  have hL := L_pos
  have hc := continuous_chordLen R
  have e : ∫ x in a..b, Hsh R Δ x = (∫ x in a..(a + Δ), chordLen R x) - ∫ x in b..(b + Δ), chordLen R x := by
    unfold Hsh
    have hc2 : Continuous (fun x => chordLen R (x + Δ)) := hc.comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    rw [intervalIntegral.integral_comp_add_right (fun x => chordLen R x)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a (a + Δ))
      (hc.intervalIntegrable (a + Δ) b),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (a + Δ) b)
      (hc.intervalIntegrable b (b + Δ))]
    ring
  have hz : ∫ x in b..(b + Δ), chordLen R x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
  rw [e, hz, sub_zero]
  have hbd : ∀ x ∈ Icc a (a + Δ), ‖chordLen R x‖ ≤ (2 / L) * Real.sqrt (2 * R * Δ) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (chordLen_nonneg _ _)]
    unfold chordLen
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    apply max_le _ (by positivity)
    by_cases hx2 : x ≤ -R
    · nlinarith
    · push_neg at hx2
      have : x ≤ -R + Δ := by linarith [hx.2]
      nlinarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + Δ)
    (fun x hx => hbd x (by rw [uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩))
  rw [Real.norm_eq_abs, show |a + Δ - a| = Δ by rw [show a + Δ - a = Δ by ring, abs_of_nonneg hΔ]] at this
  linarith

/-! ### One level of the multiscale sum -/

set_option maxHeartbeats 1000000 in
/-- Coefficients and steps affine in the same `0/1` letter: Riemann part plus Abel part. -/
theorem level_sum_bound {R Δ : ℝ} (hR : 0 < R) (hΔ : 0 < Δ) (hΔR : Δ < R)
    (t β : ℕ → ℝ) (N : ℕ) (c e s d βb T : ℝ)
    (hβ : ∀ j, β j = 0 ∨ β j = 1) (hs : 0 < s) (hd : 0 ≤ d) (hβb0 : 0 ≤ βb) (hβb1 : βb ≤ 1)
    (hstep : ∀ j < N, t (j + 1) - t j = s + d * β j)
    (hT : ∀ k ≤ N, |∑ j ∈ range k, (β j - βb)| ≤ T)
    (ht0 : t 0 ≤ -R) (htN : R ≤ t N) :
    |∑ j ∈ range N, (c + e * β j) * Hsh R Δ (t j)| ≤
      |c + e * βb| / (s + d * βb) * (Δ * ((2 / L) * Real.sqrt (2 * R * Δ)) + (s + d) * (2 * hVb R Δ)) +
        (|e| + |c + e * βb| / (s + d * βb) * d) * (T * (2 * hVb R Δ)) := by
  have hsd : 0 < s + d * βb := by nlinarith
  set A := (c + e * βb) / (s + d * βb) with hA
  set B := e - A * d with hB
  have hAe : A * (s + d * βb) = c + e * βb := by rw [hA]; field_simp
  have hcoef : ∀ j, c + e * β j = A * (s + d * β j) + B * (β j - βb) := by
    intro j; rw [hB]; linear_combination -hAe
  have hβ01 : ∀ j, 0 ≤ β j ∧ β j ≤ 1 := fun j => by rcases hβ j with h | h <;> rw [h] <;> norm_num
  have ht : ∀ j < N, t j ≤ t (j + 1) := by
    intro j hj; have := hstep j hj; have := hβ01 j; nlinarith
  have hsm : ∀ j < N, t (j + 1) - t j ≤ s + d := by
    intro j hj; rw [hstep j hj]; have := hβ01 j; nlinarith
  have hsplit : ∑ j ∈ range N, (c + e * β j) * Hsh R Δ (t j) =
      A * ∑ j ∈ range N, (t (j + 1) - t j) * Hsh R Δ (t j) +
        B * ∑ j ∈ range N, (β j - βb) * Hsh R Δ (t j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j hj
    rw [hcoef j, hstep j (mem_range.mp hj)]; ring
  have hVb0 : 0 ≤ hVb R Δ := by have := hU_range hR hΔ hΔR 0; linarith
  -- Riemann part
  have hri := riemann_Hsh hR hΔ hΔR t N (s + d) ht hsm (by nlinarith)
  have hint := integral_Hsh_window hR.le hΔ.le hΔR.le ht0 htN
  have hR1 : |∑ j ∈ range N, (t (j + 1) - t j) * Hsh R Δ (t j)| ≤
      Δ * ((2 / L) * Real.sqrt (2 * R * Δ)) + (s + d) * (2 * hVb R Δ) := by
    have := abs_sub_abs_le_abs_sub (∑ j ∈ range N, (t (j + 1) - t j) * Hsh R Δ (t j))
      (∫ x in (t 0)..(t N), Hsh R Δ x)
    linarith
  -- Abel part
  have hab := abel_tv (fun j => β j - βb) (fun j => Hsh R Δ (t j)) N T hT
  rw [Hsh_eq_zero_right hR.le hΔ.le htN, abs_zero, zero_add] at hab
  have htv := tv_Hsh hR hΔ hΔR t N ht
  have hT0 : 0 ≤ T := le_trans (abs_nonneg _) (hT 0 (Nat.zero_le _))
  have hR2 : |∑ j ∈ range N, (β j - βb) * Hsh R Δ (t j)| ≤ T * (2 * hVb R Δ) :=
    le_trans hab (mul_le_mul_of_nonneg_left htv hT0)
  have hAabs : |A| = |c + e * βb| / (s + d * βb) := by rw [hA, abs_div, abs_of_pos hsd]
  have hBabs : |B| ≤ |e| + |c + e * βb| / (s + d * βb) * d := by
    rw [hB]; calc _ ≤ |e| + |A * d| := abs_sub _ _
      _ = _ := by rw [abs_mul, hAabs, abs_of_nonneg hd]
  rw [hsplit]
  calc _ ≤ |A * ∑ j ∈ range N, (t (j + 1) - t j) * Hsh R Δ (t j)| +
        |B * ∑ j ∈ range N, (β j - βb) * Hsh R Δ (t j)| := abs_add_le _ _
    _ = |A| * |∑ j ∈ range N, (t (j + 1) - t j) * Hsh R Δ (t j)| +
        |B| * |∑ j ∈ range N, (β j - βb) * Hsh R Δ (t j)| := by rw [abs_mul, abs_mul]
    _ ≤ _ := by
        rw [hAabs]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hR1 (by positivity)
        · exact mul_le_mul hBabs hR2 (abs_nonneg _) (by positivity)

end

end TorquatoStillinger
