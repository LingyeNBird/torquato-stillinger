module

public import TorquatoStillinger.NonPisot.RowCount
public import TorquatoStillinger.NonPisot.Substitution

@[expose] public section


/-!
# Block-level reduction

With `F(t) = chordLen R (t - y)` and block boundaries `Y_n = blockBaseY ω n`, for a block range
`[a, a + K)` covering `[y - R, y + R]`:

  `Σ_n rowChord ω R y n = λ̄ ∫_{-R}^{R} chordLen R + Σ_n ψ_{ω n} F(Y_{n+1}) + O(R)`.

The variation bookkeeping uses the monotone split `F = F₁ + F₂` with `F₁` nondecreasing and
`F₂` nonincreasing, so that `Σ_n V_n ≤ 2 F(y) = 4R/L` by telescoping.
-/

namespace TorquatoStillinger

open MeasureTheory

noncomputable section

lemma chordLen_neg (R s : ℝ) : chordLen R (-s) = chordLen R s := by
  unfold chordLen; rw [neg_sq]

lemma chordLen_zero (R : ℝ) (hR : 0 ≤ R) : chordLen R 0 = 2 * R / L := by
  unfold chordLen
  rw [show R ^ 2 - (0 : ℝ) ^ 2 = R ^ 2 by ring, max_eq_left (sq_nonneg R), Real.sqrt_sq hR]
  ring

lemma chordLen_le_zero_val (R s : ℝ) : chordLen R s ≤ chordLen R 0 := by
  rcases le_total 0 s with h | h
  · exact chordLen_antitoneOn R (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · rw [← chordLen_neg R s]
    exact chordLen_antitoneOn R (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)

lemma continuous_chordLen (R : ℝ) : Continuous (chordLen R) := by
  unfold chordLen; fun_prop

/-- Nondecreasing part `F₁(t) = chordLen R (min t y - y)`. -/
def F1 (R y t : ℝ) : ℝ := chordLen R (min t y - y)

/-- Nonincreasing part `F₂(t) = chordLen R (max t y - y) - chordLen R 0`. -/
def F2 (R y t : ℝ) : ℝ := chordLen R (max t y - y) - chordLen R 0

lemma F_split (R y t : ℝ) : chordLen R (t - y) = F1 R y t + F2 R y t := by
  unfold F1 F2
  rcases le_total t y with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self]; ring
  · rw [min_eq_right h, max_eq_left h, sub_self]; ring

lemma F1_mono (R y : ℝ) : Monotone (F1 R y) := by
  intro t t' htt
  unfold F1
  have h1 : min t y - y ≤ min t' y - y := by have := min_le_min_right y htt; linarith
  have h2 : min t' y - y ≤ 0 := by have := min_le_right t' y; linarith
  rw [← chordLen_neg R (min t y - y), ← chordLen_neg R (min t' y - y)]
  exact chordLen_antitoneOn R (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
    (by linarith)

lemma F2_anti (R y : ℝ) : Antitone (F2 R y) := by
  intro t t' htt
  unfold F2
  have h1 : max t y - y ≤ max t' y - y := by have := max_le_max_right y htt; linarith
  have h0 : 0 ≤ max t y - y := by have := le_max_right t y; linarith
  have := chordLen_antitoneOn R (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr (by linarith)) h1
  linarith

lemma F1_bounds (R y t : ℝ) : 0 ≤ F1 R y t ∧ F1 R y t ≤ chordLen R 0 :=
  ⟨chordLen_nonneg _ _, chordLen_le_zero_val _ _⟩

lemma F2_bounds (R y t : ℝ) : -chordLen R 0 ≤ F2 R y t ∧ F2 R y t ≤ 0 := by
  unfold F2
  exact ⟨by linarith [chordLen_nonneg R (max t y - y)], by linarith [chordLen_le_zero_val R (max t y - y)]⟩

/-- Variation of `F` over `[s, t]` (via the monotone split). -/
def Fvar (R y s t : ℝ) : ℝ := (F1 R y t - F1 R y s) + (F2 R y s - F2 R y t)

lemma Fvar_nonneg (R y s t : ℝ) (hst : s ≤ t) : 0 ≤ Fvar R y s t := by
  unfold Fvar
  have := F1_mono R y hst; have := F2_anti R y hst; linarith

lemma F_sub_le_Fvar (R y s t u : ℝ) (hsu : s ≤ u) (hut : u ≤ t) :
    |chordLen R (u - y) - chordLen R (t - y)| ≤ Fvar R y s t := by
  rw [F_split, F_split]; unfold Fvar
  have a1 := F1_mono R y hsu; have a2 := F1_mono R y hut
  have b1 := F2_anti R y hsu; have b2 := F2_anti R y hut
  rw [abs_le]; constructor <;> linarith

lemma F_sub_le_Fvar' (R y s t : ℝ) (hst : s ≤ t) :
    |chordLen R (s - y) - chordLen R (t - y)| ≤ Fvar R y s t :=
  F_sub_le_Fvar R y s t s le_rfl hst

/-- Telescoping: total variation over consecutive points is at most `2 F(y)`. -/
lemma sum_Fvar_le (R y : ℝ) (Y : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, Fvar R y (Y i) (Y (i + 1)) ≤ 2 * chordLen R 0 := by
  have htel : ∑ i ∈ Finset.range K, Fvar R y (Y i) (Y (i + 1)) =
      (F1 R y (Y K) - F1 R y (Y 0)) + (F2 R y (Y 0) - F2 R y (Y K)) := by
    unfold Fvar
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => F1 R y (Y i)),
      Finset.sum_range_sub' (fun i => F2 R y (Y i))]
  rw [htel]
  have := F1_bounds R y (Y K); have := F1_bounds R y (Y 0)
  have := F2_bounds R y (Y K); have := F2_bounds R y (Y 0)
  linarith

/-! ### Constants -/

lemma tt_lower : (65465 : ℝ) / 100000 < tt := by linarith [tt_tight.1]

lemma hA_gt : (447 : ℝ) / 100 < hA := by
  rw [hA_tt]
  have h := mul_lt_mul'' tt_tight.1 (by linarith [s2_tight.1] : (4 : ℝ) + 2 * (14142135623 / 10 ^ 10) < 4 + 2 * s2)
    (by norm_num) (by norm_num)
  linarith

lemma hB_gt : (643 : ℝ) / 100 < hB := by
  rw [hB_tt]
  have h := mul_lt_mul'' tt_tight.1 (by linarith [s2_tight.1] : (7 : ℝ) + 2 * (14142135623 / 10 ^ 10) < 7 + 2 * s2)
    (by norm_num) (by norm_num)
  linarith

lemma hB_lt7 : hB < 7 := by
  rw [hB_tt]
  have h := mul_lt_mul'' tt_tight.2 (by linarith [s2_tight.2] : 7 + 2 * s2 < (7 : ℝ) + 2 * (14142135624 / 10 ^ 10))
    (le_of_lt tt_pos) (by linarith [s2_pos])
  linarith

lemma lamBar_pos_lt : 0 < lamBar ∧ lamBar < 3 := by
  have h := lamBar_mul
  have hd := hA_sub_lam2_hB_pos
  have hl := lam2_bounds
  have ha := hA_gt; have hb := hB_gt
  constructor
  · unfold lamBar; apply div_pos (by linarith) hd
  · by_contra hc; push Not at hc
    have : 3 * (hA - lam2 * hB) ≤ lamBar * (hA - lam2 * hB) := mul_le_mul_of_nonneg_right hc (le_of_lt hd)
    nlinarith

lemma blockHeight_le_7 (b : Bool) : blockHeight b ≤ 7 := by
  have := blockHeight_le_hB b
  linarith [hB_lt7]

lemma blockRows_le (b : Bool) : blockRows b ≤ 18 := by
  cases b
  · rw [blockRows_false]; norm_num
  · rw [blockRows_true]

lemma blockRows_nonneg (b : Bool) : 0 ≤ blockRows b := by
  cases b
  · rw [blockRows_false]; norm_num
  · rw [blockRows_true]; norm_num

/-- The y-independent constant `C(R) = λ̄ ∫_{-R}^{R} chordLen R`. -/
def CR (R : ℝ) : ℝ := lamBar * ∫ t in (-R)..R, chordLen R t

/-! ### Per-block estimates -/

/-- Rows of block `n` versus `m_n F(Y_{n+1})`. -/
lemma rowChord_block (ω : ℤ → Bool) (R y : ℝ) (n : ℤ) :
    |rowChord ω R y n - blockRows (ω n) * chordLen R (blockBaseY ω (n + 1) - y)| ≤
      18 * Fvar R y (blockBaseY ω n) (blockBaseY ω (n + 1)) := by
  set V := Fvar R y (blockBaseY ω n) (blockBaseY ω (n + 1))
  set Fb := chordLen R (blockBaseY ω (n + 1) - y)
  have hrows : blockRows (ω n) = ∑ _k ∈ Finset.range (blockH (ω n)), (2 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; unfold blockRows; push_cast; ring
  have hV0 : 0 ≤ V := Fvar_nonneg _ _ _ _ (blockBaseY_mono ω (by omega))
  unfold rowChord
  rw [hrows, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range (blockH (ω n)),
          (chordLen R (rowY ω n false k - y) + chordLen R (rowY ω n true k - y) - 2 * Fb)|
      ≤ ∑ k ∈ Finset.range (blockH (ω n)),
          |chordLen R (rowY ω n false k - y) + chordLen R (rowY ω n true k - y) - 2 * Fb| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (blockH (ω n)), 2 * V := by
        apply Finset.sum_le_sum; intro k hk
        rw [Finset.mem_range] at hk
        have hU := rowY_in_block ω n false k hk
        have hD := rowY_in_block ω n true k hk
        have e1 := F_sub_le_Fvar R y (blockBaseY ω n) (blockBaseY ω (n + 1)) _ hU.1 (le_of_lt hU.2)
        have e2 := F_sub_le_Fvar R y (blockBaseY ω n) (blockBaseY ω (n + 1)) _ hD.1 (le_of_lt hD.2)
        have : chordLen R (rowY ω n false k - y) + chordLen R (rowY ω n true k - y) - 2 * Fb =
            (chordLen R (rowY ω n false k - y) - Fb) + (chordLen R (rowY ω n true k - y) - Fb) := by ring
        rw [this]; exact le_trans (abs_add_le _ _) (by linarith)
    _ = (blockH (ω n) : ℝ) * (2 * V) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 18 * V := by
        have : (blockH (ω n) : ℝ) ≤ 9 := by exact_mod_cast blockH_le_nine (ω n)
        nlinarith

/-- Integral over block `n` versus `h_n F(Y_{n+1})`. -/
lemma integral_block (ω : ℤ → Bool) (R y : ℝ) (n : ℤ) :
    |(∫ t in (blockBaseY ω n)..(blockBaseY ω (n + 1)), chordLen R (t - y)) -
        blockHeight (ω n) * chordLen R (blockBaseY ω (n + 1) - y)| ≤
      7 * Fvar R y (blockBaseY ω n) (blockBaseY ω (n + 1)) := by
  set a := blockBaseY ω n
  set b := blockBaseY ω (n + 1)
  have hab : a ≤ b := blockBaseY_mono ω (by omega)
  have hh : b - a = blockHeight (ω n) := by simp only [a, b, blockBaseY_succ]; ring
  have hcont : Continuous (fun t => chordLen R (t - y)) := (continuous_chordLen R).comp (by fun_prop)
  have hint : IntervalIntegrable (fun t => chordLen R (t - y)) volume a b := hcont.intervalIntegrable _ _
  have heq : (∫ t in a..b, chordLen R (t - y)) - blockHeight (ω n) * chordLen R (b - y) =
      ∫ t in a..b, (chordLen R (t - y) - chordLen R (b - y)) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, hh]
  rw [heq]
  have hV0 : 0 ≤ Fvar R y a b := Fvar_nonneg _ _ _ _ hab
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := Fvar R y a b) (f := fun t => chordLen R (t - y) - chordLen R (b - y))
    (fun t ht => by
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      exact F_sub_le_Fvar R y a b t (le_of_lt ht.1) ht.2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a), hh] at hbound
  have h7 := blockHeight_le_7 (ω n)
  calc _ ≤ Fvar R y a b * blockHeight (ω n) := hbound
    _ ≤ 7 * Fvar R y a b := by nlinarith

/-! ### Sum over a covering block range -/

/-- The integral over a covering range equals the y-independent integral. -/
lemma integral_cover (R y A B : ℝ) (hR : 0 ≤ R) (hA : A ≤ y - R) (hB : y + R ≤ B) :
    (∫ t in A..B, chordLen R (t - y)) = ∫ t in (-R)..R, chordLen R t := by
  have hcont : Continuous (fun t => chordLen R (t - y)) := (continuous_chordLen R).comp (by fun_prop)
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun t => chordLen R (t - y)) volume u v :=
    fun u v => hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi A (y - R)) (hi (y - R) B),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (y - R) (y + R)) (hi (y + R) B)]
  have hz1 : (∫ t in A..(y - R), chordLen R (t - y)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have hz2 : (∫ t in (y + R)..B, chordLen R (t - y)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact chordLen_eq_zero_of_abs_ge hR (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
  rw [hz1, hz2, intervalIntegral.integral_comp_sub_right (fun t => chordLen R t) y]
  ring_nf

/-- **Block reduction.** For a block range `[a, a+K)` whose boundaries cover `[y-R, y+R]`:
`|Σ rowChord - C(R) - Σ ψ F(Y_{n+1})| ≤ 39 · F(0) · 2`. -/
theorem block_reduction (ω : ℤ → Bool) (R y : ℝ) (hR : 0 ≤ R) (a : ℤ) (K : ℕ)
    (ha : blockBaseY ω a ≤ y - R) (hb : y + R ≤ blockBaseY ω (a + K)) :
    |∑ i ∈ Finset.range K, rowChord ω R y (a + i) - CR R -
        ∑ i ∈ Finset.range K, psi (ω (a + i)) * chordLen R (blockBaseY ω (a + i + 1) - y)| ≤
      39 * (2 * chordLen R 0) := by
  set Y : ℕ → ℝ := fun i => blockBaseY ω (a + i)
  have hYs : ∀ i : ℕ, blockBaseY ω (a + i + 1) = Y (i + 1) := by
    intro i; simp only [Y]; congr 1; push_cast; ring
  have hcont : Continuous (fun t => chordLen R (t - y)) := (continuous_chordLen R).comp (by fun_prop)
  -- integral decomposition
  have hsumint : ∑ i ∈ Finset.range K, (∫ t in (Y i)..(Y (i + 1)), chordLen R (t - y)) =
      ∫ t in (Y 0)..(Y K), chordLen R (t - y) :=
    intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hcont.intervalIntegrable _ _)
  have hY0 : Y 0 = blockBaseY ω a := by simp [Y]
  rw [hY0] at hsumint
  have hcover := integral_cover R y _ _ hR ha hb
  have hCR : CR R = lamBar * ∑ i ∈ Finset.range K, (∫ t in (Y i)..(Y (i + 1)), chordLen R (t - y)) := by
    unfold CR; rw [hsumint]; simp only [Y] at hcover ⊢; rw [hcover]
  have hlb := lamBar_pos_lt
  -- per-block error
  have hper : ∀ i ∈ Finset.range K,
      |rowChord ω R y (a + i) - lamBar * (∫ t in (Y i)..(Y (i + 1)), chordLen R (t - y)) -
          psi (ω (a + i)) * chordLen R (blockBaseY ω (a + i + 1) - y)| ≤
        39 * Fvar R y (Y i) (Y (i + 1)) := by
    intro i _
    have e1 := rowChord_block ω R y (a + i)
    have e2 := integral_block ω R y (a + i)
    rw [hYs i] at e1 e2 ⊢
    have hYi : blockBaseY ω (a + i) = Y i := rfl
    rw [hYi] at e1 e2
    have hpsi : psi (ω (a + i)) = blockRows (ω (a + i)) - lamBar * blockHeight (ω (a + i)) := rfl
    rw [hpsi]
    set Fb := chordLen R (Y (i + 1) - y)
    set I := ∫ t in (Y i)..(Y (i + 1)), chordLen R (t - y)
    set V := Fvar R y (Y i) (Y (i + 1))
    have hV : 0 ≤ V := Fvar_nonneg _ _ _ _ (blockBaseY_mono ω (by push_cast; omega))
    have : rowChord ω R y (a + i) - lamBar * I - (blockRows (ω (a + i)) - lamBar * blockHeight (ω (a + i))) * Fb =
        (rowChord ω R y (a + i) - blockRows (ω (a + i)) * Fb) - lamBar * (I - blockHeight (ω (a + i)) * Fb) := by ring
    rw [this]
    calc _ ≤ |rowChord ω R y (a + i) - blockRows (ω (a + i)) * Fb| + |lamBar * (I - blockHeight (ω (a + i)) * Fb)| :=
          abs_sub _ _
      _ ≤ 18 * V + 3 * (7 * V) := by
          rw [abs_mul, abs_of_pos hlb.1]
          have : lamBar * |I - blockHeight (ω (a + i)) * Fb| ≤ 3 * (7 * V) :=
            mul_le_mul (le_of_lt hlb.2) e2 (abs_nonneg _) (by norm_num)
          linarith
      _ = 39 * V := by ring
  rw [hCR, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ Finset.range K, |rowChord ω R y (a + i) - lamBar * (∫ t in (Y i)..(Y (i + 1)), chordLen R (t - y)) -
          psi (ω (a + i)) * chordLen R (blockBaseY ω (a + i + 1) - y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range K, 39 * Fvar R y (Y i) (Y (i + 1)) := Finset.sum_le_sum hper
    _ = 39 * ∑ i ∈ Finset.range K, Fvar R y (Y i) (Y (i + 1)) := by rw [Finset.mul_sum]
    _ ≤ 39 * (2 * chordLen R 0) := by
        have := sum_Fvar_le R y Y K; linarith

end

end TorquatoStillinger
