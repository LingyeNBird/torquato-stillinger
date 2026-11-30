module

public import TorquatoStillinger.Laminate3DQ2.FixedPoint

@[expose] public section


/-!
# Vertical part of the 3D laminate for `a ↦ aaab, b ↦ ab`: lower bound

Mirrors `Laminate3D/Vertical.lean`; the generic interval lemmas are reused from there.

`Svert R B y = Σ_{|n| ≤ B} (R² - (Y_n - y)²)_+` is the (normalised) mean number of points of the
ball `B((u, y), R)` (after averaging the in-plane position `u`). For every occurrence `m` of the
window word, the two adjacent centre windows `I₁, I₂` (length `λ₁^K ℓ_a`) satisfy
`∫_{I₂} Svert - ∫_{I₁} Svert = D_K` (`window_pair`), and Cauchy–Schwarz gives, for every constant
`c`, a lower bound on `∫_{-M}^{M} (κ Svert - c)²` that grows like `λ₁^{4K} λ₂^{2K}`.
-/

namespace TorquatoStillinger.Q2

noncomputable section

open MeasureTheory intervalIntegral Set Finset

def Svert (R : ℝ) (B : ℕ) (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc (-(B : ℤ)) B, Gz R (Y3 n - y)

lemma Svert_continuous (R : ℝ) (B : ℕ) : Continuous (Svert R B) := by
  unfold Svert
  exact continuous_finsetSum _ (fun n _ => (Gz_continuous R).comp (continuous_const.sub continuous_id))

lemma integral_Svert {R lo hi : ℝ} (hR : 0 < R) (hlh : lo ≤ hi) (h2R : hi ≤ lo + 2 * R) (B : ℕ) :
    ∫ y in lo..hi, Svert R B y = ∑ n ∈ Finset.Icc (-(B : ℤ)) B, Hpw R lo hi (Y3 n) := by
  unfold Svert
  have hi : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, IntervalIntegrable (fun y => Gz R (Y3 n - y)) volume lo hi :=
    fun n _ => ((Gz_continuous R).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  exact sum_congr rfl (fun n _ => integral_G_eq_Hpw hR hlh h2R _)

/-! ### Constants -/

lemma laP_pos : 0 < laP := by unfold laP; linarith [s2_pos]
lemma R0P_pos : 0 < R0P := by unfold R0P; linarith [laP_pos]
lemma lamA_pos : 0 < lamA := by unfold lamA; linarith [s2_pos]
lemma lamA_gt : 3 < lamA := by unfold lamA; linarith [s2_bounds.1]
lemma lamB_pos : 0 < lamB := by unfold lamB; linarith [s2_bounds.2]

/-! ### One occurrence -/

set_option maxHeartbeats 2000000 in
/-- **The window pair.** For the occurrence `m` (offset `S = λ₁^{K+3} TP m`), the two windows give
the exact difference `D_K`. -/
theorem window_pair (K m : ℕ) (B : ℕ)
    (hB : (subPN (K + 3) (prefixU m)).length + (subPN K VP).length ≤ B) :
    let X := lamA ^ K
    let S := lamA ^ (K + 3) * TP m
    (∫ y in (S + X * lo2P)..(S + X * lo2P + X * laP), Svert (X * R0P) B y) -
      (∫ y in (S + X * lo1P)..(S + X * lo1P + X * laP), Svert (X * R0P) B y) =
      lamB ^ K * (lamA ^ K) ^ 2 * ((4 + 2 * s2) * lamA ^ K + s2) := by
  intro X S
  have hX : 0 < X := pow_pos lamA_pos K
  have hla := laP_pos; have hR0 := R0P_pos
  have hR : 0 < X * R0P := mul_pos hX hR0
  have hw : 0 ≤ X * laP := (mul_pos hX hla).le
  have h2 : ∀ lo : ℝ, lo + X * laP ≤ lo + 2 * (X * R0P) := by
    intro lo; unfold R0P; nlinarith
  rw [integral_Svert hR (by linarith) (h2 _), integral_Svert hR (by linarith) (h2 _), ← sum_sub_distrib]
  -- the summand is `gDiff`
  have hg : ∀ n, Hpw (X * R0P) (S + X * lo2P) (S + X * lo2P + X * laP) (Y3 n) -
      Hpw (X * R0P) (S + X * lo1P) (S + X * lo1P + X * laP) (Y3 n) = gDiff K S (Y3 n) := fun n => rfl
  simp only [hg]
  set W := subPN K VP with hW
  set N := (subPN (K + 3) (prefixU m)).length with hN
  -- positions of the occurrence
  have hocc : ∀ r ≤ W.length, Y3 ((N + r : ℕ) : ℤ) = S + lenP (W.take r) := by
    intro r hr; rw [Y3_nat]; exact occurrence_window K m r hr
  -- `gDiff` vanishes left of `S` and right of `S + |W|`
  have hleft : ∀ t, t ≤ S → gDiff K S t = 0 := by
    intro t ht; unfold gDiff
    have hR0' : 0 ≤ lamA ^ K * R0P := hR.le
    rw [Hpw_left hR0' (by linarith) (h2 _) (by unfold lo2P; nlinarith),
      Hpw_left hR0' (by linarith) (h2 _) (by unfold lo1P; nlinarith)]; ring
  have hlenW : lenP W = X * (10 * laP + 4) := by rw [hW, lenP_subPN, lenP_VP]
  have hright : ∀ t, S + lenP W ≤ t → gDiff K S t = 0 := by
    intro t ht; unfold gDiff
    have hR0' : 0 ≤ lamA ^ K * R0P := hR.le
    rw [hlenW] at ht
    rw [Hpw_right hR0' (by linarith) (h2 _) (by unfold lo2P R0P; nlinarith),
      Hpw_right hR0' (by linarith) (h2 _) (by unfold lo1P R0P; nlinarith)]; ring
  -- restrict the sum to the occurrence
  have himg : (Finset.range W.length).image (fun r => ((N + r : ℕ) : ℤ)) ⊆ Finset.Icc (-(B : ℤ)) B := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_range] at hn
    obtain ⟨r, hr, rfl⟩ := hn
    simp only [Finset.mem_Icc]; constructor <;> omega
  rw [← sum_subset himg (fun n hn hnot => ?_)]
  · rw [sum_image (fun a _ b _ h => by simpa using h)]
    rw [sum_congr rfl (fun r hr => by rw [hocc r (Finset.mem_range.mp hr).le])]
    exact window_diff K S
  · -- outside the occurrence
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hnot
    rcases lt_or_ge n N with h | h
    · apply hleft
      have := Y3_strictMono.monotone (show n ≤ ((N + 0 : ℕ) : ℤ) by push_cast; omega)
      rw [hocc 0 (Nat.zero_le _)] at this
      simpa [lenP] using this
    · have hge : ((N + W.length : ℕ) : ℤ) ≤ n := by
        by_contra hc; push_neg at hc
        exact hnot (n - N).toNat (by omega) (by omega)
      apply hright
      have := Y3_strictMono.monotone hge
      rwa [hocc W.length le_rfl, List.take_length] at this

/-! ### Summing over occurrences -/

lemma lamA_cube_gt : 3 * laP + R0P + 1 ≤ lamA ^ 3 := by
  have := s2_bounds; have h5 := s2_sq
  have h3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, h5]
  unfold R0P laP lamA; nlinarith

set_option maxHeartbeats 4000000 in
/-- **Vertical lower bound on the box.** -/
theorem vert_box_lower (K : ℕ) (κ c M : ℝ) (B : ℕ)
    (hM : 4 * (lamA ^ (K + 3) * laP) ≤ M)
    (hB : M + lamA ^ K * (10 * laP + 4) ≤ B) :
    κ ^ 2 * (lamB ^ K * (lamA ^ K) ^ 2 * ((4 + 2 * s2) * lamA ^ K + s2)) ^ 2 /
        (8 * (lamA ^ (K + 3) * laP) * (lamA ^ K * laP)) ≤
      1 / (2 * M) * ∫ y in (-M)..M, (κ * Svert (lamA ^ K * R0P) B y - c) ^ 2 := by
  set X := lamA ^ K with hXd
  set P := lamA ^ (K + 3) with hPd
  set w := X * laP with hwd
  set D := lamB ^ K * X ^ 2 * ((4 + 2 * s2) * X + s2) with hDd
  have hX : 0 < X := pow_pos lamA_pos K
  have hla := laP_pos
  have hw : 0 < w := mul_pos hX hla
  have hPX : P = X * lamA ^ 3 := by rw [hPd, hXd, pow_add]
  have hP : 0 < P := by rw [hPX]; exact mul_pos hX (pow_pos lamA_pos 3)
  have hPla : 0 < P * laP := mul_pos hP hla
  have hM0 : 0 < M := by linarith
  set g : ℝ → ℝ := fun y => (κ * Svert (X * R0P) B y - c) ^ 2 with hgd
  have hgc : Continuous g := ((continuous_const.mul (Svert_continuous _ B)).sub continuous_const).pow 2
  have hg0 : ∀ y, 0 ≤ g y := fun y => sq_nonneg _
  -- number of occurrences
  set n0 := ⌊M / (P * laP)⌋₊ - 1 with hn0
  have hfl : M / (P * laP) - 1 < (⌊M / (P * laP)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hfl2 : (⌊M / (P * laP)⌋₊ : ℝ) ≤ M / (P * laP) := Nat.floor_le (by positivity)
  have hge4 : (4 : ℝ) ≤ M / (P * laP) := by rw [le_div_iff₀ hPla]; linarith
  have hn0r : (n0 : ℝ) = (⌊M / (P * laP)⌋₊ : ℝ) - 1 := by
    rw [hn0, Nat.cast_sub (by exact_mod_cast (show (1 : ℝ) ≤ ⌊M / (P * laP)⌋₊ by linarith))]; simp
  -- occurrence data
  set S : ℕ → ℝ := fun m => P * TP m with hSd
  set a : ℕ → ℝ := fun m => S m + X * lo1P with had
  set b : ℕ → ℝ := fun m => a m + w + w with hbd
  have hlo1 : X * lo1P + w + w + X ≤ P := by
    rw [hPX, hwd]; unfold lo1P
    have := lamA_cube_gt; nlinarith
  have hSab : ∀ m, S m ≤ a m := fun m => by simp only [had]; unfold lo1P; have := R0P_pos; nlinarith
  have hab : ∀ m, a m ≤ b m := fun m => by simp only [hbd]; linarith
  have hbS : ∀ m, b m ≤ S (m + 1) := by
    intro m; simp only [hbd, had, hSd]
    rw [TP_succ]
    have := mul_le_mul_of_nonneg_left (ellP_ge_one (uP m)) hP.le
    nlinarith
  have hsum := integral_ge_sum_sub hgc hg0 S a b hSab hab hbS n0
  have hn0M : (n0 : ℝ) * (P * laP) ≤ M := by
    rw [hn0r]
    have : (⌊M / (P * laP)⌋₊ : ℝ) * (P * laP) ≤ M := by
      have := mul_le_mul_of_nonneg_right hfl2 hPla.le
      rwa [div_mul_cancel₀ _ hPla.ne'] at this
    nlinarith
  -- each occurrence contributes
  have hocc : ∀ m ∈ Finset.range n0, κ ^ 2 * D ^ 2 / (2 * w) ≤ ∫ y in (a m)..(b m), g y := by
    intro m hm
    have hmn : m < n0 := Finset.mem_range.mp hm
    have hBm : (subPN (K + 3) (prefixU m)).length + (subPN K VP).length ≤ B := by
      have h1 := occurrence_window K m (subPN K VP).length le_rfl
      rw [List.take_length, lenP_subPN, lenP_VP] at h1
      have h2 := TP_ge ((subPN (K + 3) (prefixU m)).length + (subPN K VP).length)
      have h3 : P * TP m + X * (10 * laP + 4) ≤ M + X * (10 * laP + 4) := by
        have := TP_le m
        have hm' : ((m : ℕ) : ℝ) + 1 ≤ n0 := by exact_mod_cast hmn
        have : P * TP m ≤ P * (m * laP) := mul_le_mul_of_nonneg_left this hP.le
        have : P * ((m : ℝ) * laP) ≤ (n0 : ℝ) * (P * laP) := by nlinarith
        linarith
      have : (((subPN (K + 3) (prefixU m)).length + (subPN K VP).length : ℕ) : ℝ) ≤ B := by
        push_cast at h2 ⊢; rw [← hPd, ← hXd] at h1; linarith
      exact_mod_cast this
    have hwp := window_pair K m B hBm
    simp only at hwp
    have hq : S m + X * lo1P + X * laP = S m + X * lo2P := by unfold lo1P lo2P; ring
    rw [hq] at hwp
    have hpl := pair_lower (Svert_continuous (X * R0P) B) (a m) (S m + X * lo2P)
      (S m + X * lo2P + X * laP) w κ c (by simp only [had, hwd]; unfold lo1P lo2P; ring)
      (by simp only [hwd]) hw
    rw [hwp] at hpl
    have hb' : S m + X * lo2P + X * laP = b m := by simp only [hbd, had, hwd]; unfold lo1P lo2P; ring
    rw [hb'] at hpl
    exact hpl
  have hsum2 : (n0 : ℝ) * (κ ^ 2 * D ^ 2 / (2 * w)) ≤ ∫ y in (S 0)..(S n0), g y := by
    have := Finset.sum_le_sum hocc
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  -- `[S 0, S n0] ⊂ [-M, M]`
  have hS0 : S 0 = 0 := by simp [hSd, TP_zero]
  have hSn : S n0 ≤ M := by
    simp only [hSd]
    have := TP_le n0
    have : P * TP n0 ≤ P * (n0 * laP) := mul_le_mul_of_nonneg_left this hP.le
    have : (n0 : ℝ) * (P * laP) ≤ M := by
      rw [hn0r]
      have : (⌊M / (P * laP)⌋₊ : ℝ) * (P * laP) ≤ M := by
        have := mul_le_mul_of_nonneg_right hfl2 hPla.le
        rwa [div_mul_cancel₀ _ hPla.ne'] at this
      nlinarith
    nlinarith
  have hbig := intervalIntegral.integral_mono_interval (μ := volume) (show -M ≤ S 0 by rw [hS0]; linarith)
    (show S 0 ≤ S n0 by rw [hS0]; simp only [hSd]; exact mul_nonneg hP.le (le_trans (by positivity) (TP_ge _)))
    hSn (Filter.Eventually.of_forall (fun y => hg0 y)) (hgc.intervalIntegrable (-M) M)
  -- `n0 ≥ M / (2 P ℓ_a)`
  have hn0b : M / (2 * (P * laP)) ≤ n0 := by
    rw [hn0r]
    have : M / (2 * (P * laP)) = (M / (P * laP)) / 2 := by field_simp
    rw [this]; linarith
  have hK : 0 ≤ κ ^ 2 * D ^ 2 / (2 * w) := by positivity
  have hfin : κ ^ 2 * D ^ 2 / (8 * (P * laP) * w) ≤ 1 / (2 * M) * ((n0 : ℝ) * (κ ^ 2 * D ^ 2 / (2 * w))) := by
    have h1 := mul_le_mul_of_nonneg_right hn0b hK
    have e : 1 / (2 * M) * (M / (2 * (P * laP)) * (κ ^ 2 * D ^ 2 / (2 * w))) =
        κ ^ 2 * D ^ 2 / (8 * (P * laP) * w) := by field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hint : (n0 : ℝ) * (κ ^ 2 * D ^ 2 / (2 * w)) ≤ ∫ y in (-M)..M, g y := le_trans hsum2 hbig
  exact le_trans hfin (mul_le_mul_of_nonneg_left hint (by positivity))

end

end TorquatoStillinger.Q2
