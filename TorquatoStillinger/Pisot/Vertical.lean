module

public import TorquatoStillinger.Pisot.ChordCalc

@[expose] public section


/-!
# Vertical part, step 1: per-block estimates

For a density parameter `λ ≥ 0` put `ψ_λ(b) = 2H_b - λ h_b` and
`m_λ(b) = Σ_rows (row offset) - λ h_b²/2`. For block `n` with `z = Y_n - y`, `z' = Y_{n+1} - y`,
the block error `ε_n = rowChord_n - λ ∫_{block} G` satisfies

* in the bulk (`-R < z`, `z' < R`): `|ε_n - ψ_λ G(z) - m_λ G'(z)| ≤ (18 h_B + λ h_B²) |G'(z') - G'(z)|`;
* on monotone pieces (`z' ≤ 0` or `0 ≤ z`): `|ε_n - ψ_λ G(z)| ≤ (18 + λ h_B) |G(z') - G(z)|`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set

/-- Offset of row `(isD, k)` above the base of a block of letter `b`. -/
def rowOff (b isD : Bool) (k : ℕ) : ℝ := if isD then slabSpan (blockH b) + (k : ℝ) * dy1 else (k : ℝ) * dy1

lemma rowY_eq (ω : ℤ → Bool) (n : ℤ) (isD : Bool) (k : ℕ) :
    rowY ω n isD k = blockBaseY ω n + rowOff (ω n) isD k := by
  unfold rowY rowOff; cases isD <;> simp; ring

lemma rowOff_mem (ω : ℤ → Bool) (n : ℤ) (isD : Bool) (k : ℕ) (hk : k < blockH (ω n)) :
    0 ≤ rowOff (ω n) isD k ∧ rowOff (ω n) isD k < blockHeight (ω n) := by
  have h := rowY_in_block ω n isD k hk
  rw [rowY_eq, blockBaseY_succ] at h
  constructor <;> linarith [h.1, h.2]

/-- `ψ_λ(b) = 2 H_b - λ h_b`. -/
def psiL (lam : ℝ) (b : Bool) : ℝ := blockRows b - lam * blockHeight b

/-- First-moment functional `m_λ(b)`. -/
def mL (lam : ℝ) (b : Bool) : ℝ :=
  (∑ k ∈ Finset.range (blockH b), (rowOff b false k + rowOff b true k)) - lam * blockHeight b ^ 2 / 2

/-- Block error. -/
def epsBlk (ω : ℤ → Bool) (lam R y : ℝ) (n : ℤ) : ℝ :=
  rowChord ω R y n - lam * ∫ t in (blockBaseY ω n)..(blockBaseY ω (n + 1)), chordLen R (t - y)

lemma blockRows_eq_sum (b : Bool) : blockRows b = ∑ _k ∈ Finset.range (blockH b), (2 : ℝ) := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; unfold blockRows; push_cast; ring

lemma blockH_le_nine_real (b : Bool) : (blockH b : ℝ) ≤ 9 := by exact_mod_cast blockH_le_nine b

lemma integral_block_shift (ω : ℤ → Bool) (R y : ℝ) (n : ℤ) :
    ∫ t in (blockBaseY ω n)..(blockBaseY ω (n + 1)), chordLen R (t - y) =
      ∫ u in (blockBaseY ω n - y)..(blockBaseY ω (n + 1) - y), chordLen R u :=
  intervalIntegral.integral_comp_sub_right (fun u => chordLen R u) y

lemma blockHeight_eq_diff (ω : ℤ → Bool) (y : ℝ) (n : ℤ) :
    blockHeight (ω n) = (blockBaseY ω (n + 1) - y) - (blockBaseY ω n - y) := by
  rw [blockBaseY_succ]; ring

/-- **Bulk block estimate.** -/
theorem epsBlk_bulk (ω : ℤ → Bool) (lam R y : ℝ) (n : ℤ) (hlam : 0 ≤ lam) (hR : 0 < R)
    (h1 : -R < blockBaseY ω n - y) (h2 : blockBaseY ω (n + 1) - y < R) :
    |epsBlk ω lam R y n - psiL lam (ω n) * chordLen R (blockBaseY ω n - y) -
        mL lam (ω n) * Gd R (blockBaseY ω n - y)| ≤
      (18 * hB + lam * hB ^ 2) *
        |Gd R (blockBaseY ω (n + 1) - y) - Gd R (blockBaseY ω n - y)| := by
  set z := blockBaseY ω n - y
  set z' := blockBaseY ω (n + 1) - y
  set osc := |Gd R z' - Gd R z|
  have hh := blockHeight_eq_diff ω y n
  have hhB := blockHeight_le_hB (ω n)
  have hh0 := blockHeight_pos (ω n)
  have hzz : z ≤ z' := by linarith
  -- rows
  have hrow : ∀ isD : Bool, ∀ k < blockH (ω n),
      |chordLen R (rowY ω n isD k - y) - chordLen R z - rowOff (ω n) isD k * Gd R z| ≤ hB * osc := by
    intro isD k hk
    obtain ⟨o1, o2⟩ := rowOff_mem ω n isD k hk
    have e : rowY ω n isD k - y = z + rowOff (ω n) isD k := by rw [rowY_eq]; ring
    rw [e]
    have := taylor_block hR h1 h2 (by linarith : z ≤ z + rowOff (ω n) isD k) (by linarith)
    rw [show z + rowOff (ω n) isD k - z = rowOff (ω n) isD k by ring] at this
    refine le_trans this (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hrows : |rowChord ω R y n - blockRows (ω n) * chordLen R z -
      (∑ k ∈ Finset.range (blockH (ω n)), (rowOff (ω n) false k + rowOff (ω n) true k)) * Gd R z| ≤
      18 * hB * osc := by
    unfold rowChord
    rw [blockRows_eq_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k ∈ Finset.range (blockH (ω n)), 2 * (hB * osc) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
          rw [Finset.mem_range] at hk
          have a1 := hrow false k hk; have a2 := hrow true k hk
          rw [show chordLen R (rowY ω n false k - y) + chordLen R (rowY ω n true k - y) - 2 * chordLen R z -
              (rowOff (ω n) false k + rowOff (ω n) true k) * Gd R z =
            (chordLen R (rowY ω n false k - y) - chordLen R z - rowOff (ω n) false k * Gd R z) +
            (chordLen R (rowY ω n true k - y) - chordLen R z - rowOff (ω n) true k * Gd R z) by ring]
          exact le_trans (abs_add_le _ _) (by linarith)
      _ = (blockH (ω n) : ℝ) * (2 * (hB * osc)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 18 * hB * osc := by
          have := blockH_le_nine_real (ω n)
          have : 0 ≤ hB * osc := mul_nonneg hB_pos.le (abs_nonneg _)
          nlinarith
  -- integral
  have hint := taylor_block_integral hR h1 h2 hzz
  rw [← hh] at hint
  have hint' : |lam * (∫ u in z..z', chordLen R u) - lam * (blockHeight (ω n) * chordLen R z) -
      lam * (blockHeight (ω n) ^ 2 / 2 * Gd R z)| ≤ lam * hB ^ 2 * osc := by
    rw [show lam * (∫ u in z..z', chordLen R u) - lam * (blockHeight (ω n) * chordLen R z) -
        lam * (blockHeight (ω n) ^ 2 / 2 * Gd R z) =
        lam * ((∫ u in z..z', chordLen R u) - blockHeight (ω n) * chordLen R z -
          blockHeight (ω n) ^ 2 / 2 * Gd R z) by ring, abs_mul, abs_of_nonneg hlam]
    have : blockHeight (ω n) ^ 2 ≤ hB ^ 2 := pow_le_pow_left₀ hh0.le hhB 2
    calc _ ≤ lam * (blockHeight (ω n) ^ 2 * osc) := mul_le_mul_of_nonneg_left hint hlam
      _ ≤ lam * (hB ^ 2 * osc) := by
          apply mul_le_mul_of_nonneg_left _ hlam
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = _ := by ring
  unfold epsBlk
  rw [integral_block_shift]
  rw [show rowChord ω R y n - lam * (∫ u in z..z', chordLen R u) - psiL lam (ω n) * chordLen R z -
      mL lam (ω n) * Gd R z =
      (rowChord ω R y n - blockRows (ω n) * chordLen R z -
        (∑ k ∈ Finset.range (blockH (ω n)), (rowOff (ω n) false k + rowOff (ω n) true k)) * Gd R z) -
      (lam * (∫ u in z..z', chordLen R u) - lam * (blockHeight (ω n) * chordLen R z) -
        lam * (blockHeight (ω n) ^ 2 / 2 * Gd R z)) by unfold psiL mL; ring]
  calc _ ≤ 18 * hB * osc + lam * hB ^ 2 * osc := le_trans (abs_sub _ _) (by linarith)
    _ = _ := by ring

/-- **Edge block estimate** (block inside a monotone piece of `G`). -/
theorem epsBlk_edge (ω : ℤ → Bool) (lam R y : ℝ) (n : ℤ) (hlam : 0 ≤ lam)
    (hmono : blockBaseY ω (n + 1) - y ≤ 0 ∨ 0 ≤ blockBaseY ω n - y) :
    |epsBlk ω lam R y n - psiL lam (ω n) * chordLen R (blockBaseY ω n - y)| ≤
      (18 + lam * hB) *
        |chordLen R (blockBaseY ω (n + 1) - y) - chordLen R (blockBaseY ω n - y)| := by
  set z := blockBaseY ω n - y
  set z' := blockBaseY ω (n + 1) - y
  set osc := |chordLen R z' - chordLen R z|
  have hh := blockHeight_eq_diff ω y n
  have hhB := blockHeight_le_hB (ω n)
  have hh0 := blockHeight_pos (ω n)
  have hzz : z ≤ z' := by linarith
  -- monotone comparison on the block
  have hcmp : ∀ u, z ≤ u → u ≤ z' → |chordLen R u - chordLen R z| ≤ osc := by
    intro u hu1 hu2
    rcases hmono with hm | hm
    · have a1 := chordLen_mono_neg R hu1 (by linarith)
      have a2 := chordLen_mono_neg R hu2 hm
      simp only [osc]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := chordLen_anti_pos R hm hu1
      have a2 := chordLen_anti_pos R (by linarith) hu2
      simp only [osc]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hrows : |rowChord ω R y n - blockRows (ω n) * chordLen R z| ≤ 18 * osc := by
    unfold rowChord
    rw [blockRows_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ k ∈ Finset.range (blockH (ω n)), 2 * osc := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
          rw [Finset.mem_range] at hk
          have b1 := rowOff_mem ω n false k hk; have b2 := rowOff_mem ω n true k hk
          have e1 : rowY ω n false k - y = z + rowOff (ω n) false k := by rw [rowY_eq]; ring
          have e2 : rowY ω n true k - y = z + rowOff (ω n) true k := by rw [rowY_eq]; ring
          have a1 := hcmp _ (by linarith [b1.1]) (by linarith [b1.2] : z + rowOff (ω n) false k ≤ z')
          have a2 := hcmp _ (by linarith [b2.1]) (by linarith [b2.2] : z + rowOff (ω n) true k ≤ z')
          rw [e1, e2, show chordLen R (z + rowOff (ω n) false k) + chordLen R (z + rowOff (ω n) true k) -
              2 * chordLen R z = (chordLen R (z + rowOff (ω n) false k) - chordLen R z) +
              (chordLen R (z + rowOff (ω n) true k) - chordLen R z) by ring]
          exact le_trans (abs_add_le _ _) (by linarith)
      _ = (blockH (ω n) : ℝ) * (2 * osc) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 18 * osc := by have := blockH_le_nine_real (ω n); have := abs_nonneg (chordLen R z' - chordLen R z); nlinarith
  have hc : Continuous (chordLen R) := continuous_chordLen R
  have hint : |(∫ u in z..z', chordLen R u) - blockHeight (ω n) * chordLen R z| ≤ hB * osc := by
    rw [show (∫ u in z..z', chordLen R u) - blockHeight (ω n) * chordLen R z =
        ∫ u in z..z', (chordLen R u - chordLen R z) by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, hh]]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := z) (b := z') (C := osc)
      (f := fun u => chordLen R u - chordLen R z) (by
        intro u hu; rw [uIoc_of_le hzz] at hu
        rw [Real.norm_eq_abs]; exact hcmp u hu.1.le hu.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ z' - z), ← hh] at hb
    calc _ ≤ osc * blockHeight (ω n) := hb
      _ ≤ hB * osc := by have := abs_nonneg (chordLen R z' - chordLen R z); nlinarith
  unfold epsBlk
  rw [integral_block_shift]
  rw [show rowChord ω R y n - lam * (∫ u in z..z', chordLen R u) - psiL lam (ω n) * chordLen R z =
      (rowChord ω R y n - blockRows (ω n) * chordLen R z) -
        lam * ((∫ u in z..z', chordLen R u) - blockHeight (ω n) * chordLen R z) by unfold psiL; ring]
  calc _ ≤ 18 * osc + lam * (hB * osc) := by
        refine le_trans (abs_sub _ _) ?_
        rw [abs_mul, abs_of_nonneg hlam]
        have := mul_le_mul_of_nonneg_left hint hlam
        linarith
    _ = _ := by ring

end

end TorquatoStillinger
