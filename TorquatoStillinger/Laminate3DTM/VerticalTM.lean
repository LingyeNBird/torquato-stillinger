module

public import TorquatoStillinger.Laminate3D.Kernel
public import TorquatoStillinger.Pisot.Instances

@[expose] public section


/-!
# Vertical part of the 3D Thue–Morse laminate

Planes at `Y n = blockBaseY omegaTM n` (tile lengths `h_A`, `h_B`). Since `omegaTM` is pair-balanced,
`Y (2k) = k λ` (`λ = h_A + h_B`) and `Y (2k+1) = k λ + h(ω(2k))`. With the parabolic kernel
`G(t) = (R² - t²)₊`:

* a lattice sum satisfies `|Σ_k G(kλ + c) - 4R³/(3λ)| ≤ 9 R λ` (midpoint rule, `lattice_G`);
* the Thue–Morse modulation contributes `O(R)` by pair cancellation.

Hence `|Σ_n G(Y n - y) - (2/λ)(4/3)R³| ≤ C R` (`vert_TM`).
-/

namespace TorquatoStillinger.TM3

noncomputable section

open Finset

/-! ### The kernel -/

lemma Gz_nonneg (R t : ℝ) : 0 ≤ Gz R t := le_max_right _ _

lemma Gz_lip {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) : |Gz R a - Gz R b| ≤ 2 * R * |a - b| := by
  unfold Gz
  have key : ∀ a b : ℝ, max (R ^ 2 - a ^ 2) 0 - max (R ^ 2 - b ^ 2) 0 ≤ 2 * R * |a - b| := by
    intro a b
    rcases le_total (R ^ 2 - a ^ 2) 0 with ha | ha
    · rw [max_eq_right ha]; have := le_max_right (R ^ 2 - b ^ 2) 0; have := abs_nonneg (a - b); nlinarith
    · rw [max_eq_left ha]
      rcases le_total (R ^ 2 - b ^ 2) 0 with hb | hb
      · rw [max_eq_right hb]
        -- `|a| ≤ R ≤ |b|`
        have ha' : |a| ≤ R := by
          have : a ^ 2 ≤ R ^ 2 := by linarith
          exact abs_le_of_sq_le_sq' this hR |> fun h => abs_le.mpr h
        have hb' : R ≤ |b| := by
          have : R ^ 2 ≤ b ^ 2 := by linarith
          rw [← abs_of_nonneg hR]; exact sq_le_sq.mp this
        have h1 : R ^ 2 - a ^ 2 = (R - |a|) * (R + |a|) := by rw [← sq_abs a]; ring
        have h2 : R - |a| ≤ |a - b| := by
          have := abs_sub_abs_le_abs_sub b a; rw [abs_sub_comm] at this; linarith
        rw [h1, sub_zero]
        have : R + |a| ≤ 2 * R := by linarith
        have h3 : 0 ≤ R - |a| := by linarith
        nlinarith [abs_nonneg a]
      · rw [max_eq_left hb]
        have ha' : |a| ≤ R := abs_le_of_sq_le_sq' (by linarith) hR |> fun h => abs_le.mpr h
        have hb' : |b| ≤ R := abs_le_of_sq_le_sq' (by linarith) hR |> fun h => abs_le.mpr h
        have : R ^ 2 - a ^ 2 - (R ^ 2 - b ^ 2) = (b - a) * (b + a) := by ring
        rw [this]
        have hab : |b + a| ≤ 2 * R := by
          calc |b + a| ≤ |b| + |a| := abs_add_le _ _
            _ ≤ 2 * R := by linarith
        calc (b - a) * (b + a) ≤ |(b - a) * (b + a)| := le_abs_self _
          _ = |a - b| * |b + a| := by rw [abs_mul, abs_sub_comm]
          _ ≤ |a - b| * (2 * R) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
          _ = 2 * R * |a - b| := by ring
  rw [abs_le]
  constructor
  · have := key b a; rw [abs_sub_comm] at this; linarith
  · exact key a b

/-- Near the edge of the window the kernel is small. -/
lemma Gz_near_edge {R t w : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) (ht : R - w ≤ |t|) : Gz R t ≤ 2 * R * w := by
  unfold Gz
  rcases le_total (R ^ 2 - t ^ 2) 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h]
    have hr : |t| ≤ R := abs_le_of_sq_le_sq' (by linarith) hR |> fun h => abs_le.mpr h
    have : R ^ 2 - t ^ 2 = (R - |t|) * (R + |t|) := by rw [← sq_abs t]; ring
    rw [this]
    have h1 : R - |t| ≤ w := by linarith
    have h2 : R + |t| ≤ 2 * R := by linarith
    have h3 : 0 ≤ R - |t| := by linarith
    calc (R - |t|) * (R + |t|) ≤ w * (2 * R) := mul_le_mul h1 h2 (by positivity) hw
      _ = 2 * R * w := by ring

/-- Midpoint rule for the parabola on an interior cell. -/
lemma midpoint_cell (R p h : ℝ) (hh : 0 < h) (h1 : -R ≤ p - h) (h2 : p + h ≤ R) :
    Gz R p - (Fz R (clampR R (p + h)) - Fz R (clampR R (p - h))) / (2 * h) = h ^ 2 / 3 := by
  have c1 : clampR R (p + h) = p + h := by unfold clampR; rw [min_eq_left h2, max_eq_right (by linarith)]
  have c2 : clampR R (p - h) = p - h := by unfold clampR; rw [min_eq_left (by linarith), max_eq_right h1]
  have g : Gz R p = R ^ 2 - p ^ 2 := by unfold Gz; rw [max_eq_left (by nlinarith)]
  rw [c1, c2, g]; unfold Fz; field_simp; ring

/-- Outside cells contribute nothing. -/
lemma midpoint_out (R p h : ℝ) (hR : 0 ≤ R) (hh : 0 < h) (hout : p + h ≤ -R ∨ R ≤ p - h) :
    Gz R p - (Fz R (clampR R (p + h)) - Fz R (clampR R (p - h))) / (2 * h) = 0 := by
  rcases hout with h1 | h1
  · have c1 : clampR R (p + h) = -R := by unfold clampR; rw [min_eq_left (by linarith), max_eq_left h1]
    have c2 : clampR R (p - h) = -R := by unfold clampR; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    have g : Gz R p = 0 := by unfold Gz; rw [max_eq_right (by nlinarith)]
    rw [c1, c2, g]; ring
  · have c1 : clampR R (p + h) = R := by unfold clampR; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have c2 : clampR R (p - h) = R := by unfold clampR; rw [min_eq_right h1, max_eq_right (by linarith)]
    have g : Gz R p = 0 := by unfold Gz; rw [max_eq_right (by nlinarith)]
    rw [c1, c2, g]; ring

/-- Boundary cells. -/
lemma midpoint_bdry {R p h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hb : (p - h < -R ∧ -R < p + h) ∨ (p - h < R ∧ R < p + h)) :
    |Gz R p - (Fz R (clampR R (p + h)) - Fz R (clampR R (p - h))) / (2 * h)| ≤ 8 * R * h := by
  have hedge : ∀ t, p - h ≤ t → t ≤ p + h → Gz R t ≤ 2 * R * (2 * h) := by
    intro t ht1 ht2
    apply Gz_near_edge hR.le (by positivity)
    rcases hb with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · have : t ≤ -R + 2 * h := by linarith
      have : -(R - 2 * h) ≥ t ∨ R - 2 * h ≤ t := by
        by_cases hc : t ≤ -(R - 2 * h)
        · left; linarith
        · right; push Not at hc; linarith
      rcases this with h' | h'
      · linarith [neg_le_abs t]
      · exact h'.trans (le_abs_self t)
    · have : R - 2 * h ≤ t := by linarith
      exact this.trans (le_abs_self t)
  have hint := integral_Gz hR (show p - h ≤ p + h by linarith)
  have hI : |∫ z in (p - h)..(p + h), Gz R z| ≤ 2 * R * (2 * h) * ((p + h) - (p - h)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p - h) (b := p + h)
      (C := 2 * R * (2 * h)) (f := Gz R) (fun t ht => by
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [Real.norm_eq_abs, abs_of_nonneg (Gz_nonneg R t)]
        exact hedge t ht.1.le ht.2)
    simp only [Real.norm_eq_abs] at this
    rw [abs_of_nonneg (by linarith : 0 ≤ p + h - (p - h))] at this
    exact this
  rw [hint] at hI
  have hp : Gz R p ≤ 2 * R * (2 * h) := hedge p (by linarith) (by linarith)
  have h2h : (0 : ℝ) < 2 * h := by positivity
  have hq : |(Fz R (clampR R (p + h)) - Fz R (clampR R (p - h))) / (2 * h)| ≤ 2 * R * (2 * h) := by
    rw [abs_div, abs_of_pos h2h, div_le_iff₀ h2h]
    calc _ ≤ 2 * R * (2 * h) * ((p + h) - (p - h)) := hI
      _ = 2 * R * (2 * h) * (2 * h) := by ring
  calc |Gz R p - (Fz R (clampR R (p + h)) - Fz R (clampR R (p - h))) / (2 * h)|
      ≤ |Gz R p| + |(Fz R (clampR R (p + h)) - Fz R (clampR R (p - h))) / (2 * h)| := abs_sub _ _
    _ ≤ 2 * R * (2 * h) + 2 * R * (2 * h) := by
        rw [abs_of_nonneg (Gz_nonneg R p)]; linarith
    _ = 8 * R * h := by ring

/-! ### Counting lattice points -/

lemma card_window {lam c u v : ℝ} (hl : 0 < lam) (S : Finset ℤ)
    (hS : ∀ k ∈ S, u ≤ k * lam + c ∧ k * lam + c ≤ v) (h0 : 0 ≤ (v - u) / lam + 1) :
    (S.card : ℝ) ≤ (v - u) / lam + 1 := by
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simpa using h0
  · set m := S.min' hne
    set M := S.max' hne
    have hsub : S ⊆ Finset.Icc m M := fun k hk =>
      Finset.mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    have hm := hS m (S.min'_mem hne)
    have hM := hS M (S.max'_mem hne)
    have hmM : m ≤ M := S.min'_le M (S.max'_mem hne)
    have hreal : ((M - m : ℤ) : ℝ) * lam ≤ v - u := by push_cast; nlinarith [hm.1, hM.2]
    have hcard : (S.card : ℝ) ≤ ((M - m : ℤ) : ℝ) + 1 := by
      have : (S.card : ℤ) ≤ M + 1 - m := by
        have h' : ((S.card : ℕ) : ℤ) ≤ ((M + 1 - m).toNat : ℤ) := by exact_mod_cast hc
        rwa [Int.toNat_of_nonneg (by omega)] at h'
      have : (S.card : ℝ) ≤ ((M + 1 - m : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    have : ((M - m : ℤ) : ℝ) ≤ (v - u) / lam := by rw [le_div_iff₀ hl]; exact hreal
    linarith

lemma card_le_one_window {lam c a : ℝ} (hl : 0 < lam) (S : Finset ℤ)
    (hS : ∀ k ∈ S, a < k * lam + c ∧ k * lam + c < a + lam) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro k hk k' hk'
  have h1 := hS k hk; have h2 := hS k' hk'
  have hd : |(k * lam + c) - (k' * lam + c)| < lam := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hd' : |((k : ℝ) - k')| < 1 := by
    rw [show (k * lam + c) - (k' * lam + c) = ((k : ℝ) - k') * lam by ring, abs_mul,
      abs_of_pos hl] at hd
    by_contra hc; push Not at hc; nlinarith
  have hlt := abs_lt.mp hd'
  have a1 : (-1 : ℝ) < ((k - k' : ℤ) : ℝ) := by push_cast; linarith [hlt.1]
  have a2 : ((k - k' : ℤ) : ℝ) < 1 := by push_cast; linarith [hlt.2]
  have b1 : (-1 : ℤ) < k - k' := by exact_mod_cast a1
  have b2 : k - k' < 1 := by exact_mod_cast a2
  omega

/-! ### The lattice sum -/

lemma tele_Ico (g : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico a (a + n), (g (k + 1) - g k) = g (a + n) - g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    have hn : a + (n : ℤ) ∉ Finset.Ico a (a + n) := by simp
    rw [e, Finset.sum_insert hn, ih]; push_cast; ring_nf

lemma Icc_eq_Ico (B : ℕ) : Finset.Icc (-(B : ℤ)) B = Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ)) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega

lemma Fz_R_sub (R : ℝ) : Fz R R - Fz R (-R) = 4 * R ^ 3 / 3 := by unfold Fz; ring

/-- **Midpoint rule for the lattice sum of the parabola.** -/
theorem lattice_G (lam R c : ℝ) (hl : 0 < lam) (hR : 0 < R) (B : ℕ)
    (hB : R + |c| + lam ≤ B * lam) :
    |∑ k ∈ Finset.Icc (-(B : ℤ)) B, Gz R (k * lam + c) - 4 * R ^ 3 / (3 * lam)| ≤ 9 * R * lam := by
  set h := lam / 2 with hh
  have hh0 : 0 < h := by positivity
  set Φ : ℝ → ℝ := fun t => Fz R (clampR R t)
  set δ : ℤ → ℝ := fun k => Gz R (k * lam + c) - (Φ (k * lam + c + h) - Φ (k * lam + c - h)) / (2 * h)
  have h2h : 2 * h = lam := by rw [hh]; ring
  -- telescoping
  set g : ℤ → ℝ := fun k => Φ (k * lam + c - h)
  have hg : ∀ k : ℤ, Φ (k * lam + c + h) = g (k + 1) := by
    intro k; simp only [g]; congr 1; push_cast; rw [← h2h]; ring
  have htel : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, (Φ (k * lam + c + h) - Φ (k * lam + c - h)) = 4 * R ^ 3 / 3 := by
    simp_rw [hg]
    rw [Icc_eq_Ico, tele_Ico]
    have hc := le_abs_self c; have hc' := neg_abs_le c
    have e1 : -(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ) = (B : ℤ) + 1 := by push_cast; ring
    rw [e1]
    simp only [g, Φ]
    have t1 : clampR R ((((B : ℤ) + 1 : ℤ) : ℝ) * lam + c - h) = R := by
      unfold clampR; push_cast
      rw [min_eq_right (by rw [hh]; nlinarith), max_eq_right (by linarith)]
    have t2 : clampR R (((-(B : ℤ) : ℤ) : ℝ) * lam + c - h) = -R := by
      unfold clampR; push_cast
      rw [min_eq_left (by rw [hh]; nlinarith), max_eq_left (by rw [hh]; nlinarith)]
    rw [t1, t2, Fz_R_sub]
  have hsplit : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, Gz R (k * lam + c) =
      ∑ k ∈ Finset.Icc (-(B : ℤ)) B, δ k + 4 * R ^ 3 / (3 * lam) := by
    have : ∀ k : ℤ, Gz R (k * lam + c) = δ k + (Φ (k * lam + c + h) - Φ (k * lam + c - h)) / lam := by
      intro k; simp only [δ]; rw [h2h]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, htel]; ring
  rw [hsplit, add_sub_cancel_right]
  -- classification of cells
  set S := Finset.Icc (-(B : ℤ)) B
  set I := S.filter (fun k : ℤ => -R ≤ k * lam + c - h ∧ k * lam + c + h ≤ R)
  set B1 := S.filter (fun k : ℤ => k * lam + c - h < -R ∧ -R < k * lam + c + h)
  set B2 := S.filter (fun k : ℤ => k * lam + c - h < R ∧ R < k * lam + c + h)
  have hpt : ∀ k ∈ S, |δ k| ≤ (if k ∈ I then lam ^ 2 / 12 else 0) + (if k ∈ B1 then 4 * R * lam else 0) +
      (if k ∈ B2 then 4 * R * lam else 0) := by
    intro k hk
    have hp1 : 0 ≤ (if k ∈ B1 then 4 * R * lam else 0) := by split_ifs <;> positivity
    have hp2 : 0 ≤ (if k ∈ B2 then 4 * R * lam else 0) := by split_ifs <;> positivity
    have hp0 : 0 ≤ (if k ∈ I then lam ^ 2 / 12 else 0) := by split_ifs <;> positivity
    by_cases hI : -R ≤ k * lam + c - h ∧ k * lam + c + h ≤ R
    · have hkI : k ∈ I := Finset.mem_filter.mpr ⟨hk, hI⟩
      rw [if_pos hkI]
      have := midpoint_cell R (k * lam + c) h hh0 hI.1 hI.2
      simp only [δ, Φ]; rw [this, abs_of_nonneg (by positivity)]
      rw [hh]; nlinarith
    · by_cases hb1 : k * lam + c - h < -R ∧ -R < k * lam + c + h
      · have hkB : k ∈ B1 := Finset.mem_filter.mpr ⟨hk, hb1⟩
        rw [if_pos hkB]
        have := midpoint_bdry (p := k * lam + c) hR hh0 (Or.inl hb1)
        simp only [δ, Φ]; rw [hh] at this ⊢; nlinarith
      · by_cases hb2 : k * lam + c - h < R ∧ R < k * lam + c + h
        · have hkB : k ∈ B2 := Finset.mem_filter.mpr ⟨hk, hb2⟩
          rw [if_pos hkB]
          have := midpoint_bdry (p := k * lam + c) hR hh0 (Or.inr hb2)
          simp only [δ, Φ]; rw [hh] at this ⊢; nlinarith
        · have hout : k * lam + c + h ≤ -R ∨ R ≤ k * lam + c - h := by
            by_contra hc; push Not at hc hI hb1 hb2
            have a1 := hc.1; have a2 := hc.2
            have b1 : -R ≤ k * lam + c - h := by
              by_contra hh'; push Not at hh'; exact absurd (hb1 hh') (not_le.mpr a1)
            have b2 : R < k * lam + c + h := by
              by_contra hh'; push Not at hh'; exact absurd (hI b1) (not_lt.mpr hh')
            exact absurd (hb2 (by linarith)) (not_le.mpr b2)
          have := midpoint_out R (k * lam + c) h hR.le hh0 hout
          simp only [δ, Φ]; rw [this, abs_zero]; linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcI : (I.card : ℝ) ≤ 2 * R / lam := by
    have := card_window (u := -R + h) (v := R - h) (c := c) hl I (fun k hk => by
      have := (Finset.mem_filter.mp hk).2; constructor <;> linarith) (by
        rw [show (R - h - (-R + h)) / lam + 1 = 2 * R / lam by rw [hh]; field_simp; ring]; positivity)
    rw [show (R - h - (-R + h)) / lam + 1 = 2 * R / lam by rw [hh]; field_simp; ring] at this
    exact this
  have hcB1 : B1.card ≤ 1 := card_le_one_window (a := -R - h) hl B1 (fun k hk => by
    have := (Finset.mem_filter.mp hk).2; constructor <;> linarith [h2h])
  have hcB2 : B2.card ≤ 1 := card_le_one_window (a := R - h) hl B2 (fun k hk => by
    have := (Finset.mem_filter.mp hk).2; constructor <;> linarith [h2h])
  have hI' : S ∩ I = I := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have hB1' : S ∩ B1 = B1 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  have hB2' : S ∩ B2 = B2 := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [hI', hB1', hB2'] at hsum
  have c1 : (B1.card : ℝ) ≤ 1 := by exact_mod_cast hcB1
  have c2 : (B2.card : ℝ) ≤ 1 := by exact_mod_cast hcB2
  calc |∑ k ∈ S, δ k| ≤ ∑ k ∈ S, |δ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ I.card * (lam ^ 2 / 12) + B1.card * (4 * R * lam) + B2.card * (4 * R * lam) := hsum
    _ ≤ 2 * R / lam * (lam ^ 2 / 12) + 1 * (4 * R * lam) + 1 * (4 * R * lam) := by
        gcongr
    _ ≤ 9 * R * lam := by
        rw [show 2 * R / lam * (lam ^ 2 / 12) = R * lam / 6 by field_simp; ring]; nlinarith

lemma lattice_G_Ico (lam R c : ℝ) (hl : 0 < lam) (hR : 0 < R) (B : ℕ)
    (hB : R + |c| + lam ≤ B * lam) :
    |∑ k ∈ Finset.Ico (-(B : ℤ)) B, Gz R (k * lam + c) - 4 * R ^ 3 / (3 * lam)| ≤ 9 * R * lam := by
  have h := lattice_G lam R c hl hR B hB
  have e : Finset.Icc (-(B : ℤ)) B = insert (B : ℤ) (Finset.Ico (-(B : ℤ)) B) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hn : (B : ℤ) ∉ Finset.Ico (-(B : ℤ)) B := by simp
  rw [e, Finset.sum_insert hn] at h
  have hz : Gz R ((B : ℤ) * lam + c) = 0 := by
    unfold Gz; rw [max_eq_right]
    have := neg_abs_le c; push_cast; nlinarith
  rwa [hz, zero_add] at h

/-! ### Pair structure of the Thue–Morse heights -/

def lamTM : ℝ := hA + hB
def dTM : ℝ := (hA - hB) / 2

/-- Plane heights. -/
def Y (n : ℤ) : ℝ := blockBaseY omegaTM n

lemma blockHeight_pair (b : Bool) : blockHeight b + blockHeight (!b) = lamTM := by
  cases b <;> simp [lamTM, hA, hB] <;> ring

lemma Y_even (k : ℤ) : Y (2 * k) = k * lamTM := by
  induction k using Int.induction_on with
  | zero => simp [Y]
  | succ k ih =>
    have e : Y (2 * ((k : ℤ) + 1)) = Y (2 * k) + lamTM := by
      unfold Y
      rw [show 2 * ((k : ℤ) + 1) = (2 * k + 1) + 1 by ring, blockBaseY_succ, blockBaseY_succ,
        omegaTM_pair, ← blockHeight_pair (omegaTM (2 * k))]; ring
    rw [e, ih]; push_cast; ring
  | pred k ih =>
    have e : Y (2 * (-(k : ℤ))) = Y (2 * (-(k : ℤ) - 1)) + lamTM := by
      unfold Y
      rw [show 2 * (-(k : ℤ)) = (2 * (-(k : ℤ) - 1) + 1) + 1 by ring, blockBaseY_succ, blockBaseY_succ,
        omegaTM_pair, ← blockHeight_pair (omegaTM (2 * (-(k : ℤ) - 1)))]; ring
    rw [ih] at e; push_cast at e ⊢; linarith

lemma Y_odd (k : ℤ) : Y (2 * k + 1) = k * lamTM + blockHeight (omegaTM (2 * k)) := by
  unfold Y; rw [blockBaseY_succ]; rw [← Y, Y_even]

/-- Signs `s_k = ±1`: `h(ω(2k)) = λ/2 + s_k d`. -/
def sTM (k : ℤ) : ℝ := if omegaTM (2 * k) then -1 else 1

lemma height_sign (k : ℤ) : blockHeight (omegaTM (2 * k)) = lamTM / 2 + sTM k * dTM := by
  unfold sTM lamTM dTM
  cases omegaTM (2 * k) <;> simp [hA, hB] <;> ring

lemma sTM_pair (j : ℤ) : sTM (2 * j + 1) = -sTM (2 * j) := by
  unfold sTM
  rw [show 2 * (2 * j + 1) = 2 * (2 * j + 1) from rfl, omegaTM_coarse_pair]
  cases omegaTM (2 * (2 * j)) <;> simp

lemma sTM_sq (k : ℤ) : sTM k = 1 ∨ sTM k = -1 := by
  unfold sTM; split_ifs <;> simp

lemma sum_pairs (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico (2 * a) (2 * a + 2 * n), f k = ∑ j ∈ Finset.Ico a (a + n), (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : Finset.Ico (2 * a) (2 * a + 2 * ((n + 1 : ℕ) : ℤ)) =
        insert (2 * a + 2 * n + 1) (insert (2 * a + 2 * n) (Finset.Ico (2 * a) (2 * a + 2 * n))) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    have e2 : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [e1, e2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    rw [show 2 * (a + (n : ℤ)) = 2 * a + 2 * n by ring]; ring

/-! ### The antisymmetric Thue–Morse part -/

lemma lamTM_pos : 0 < lamTM := by unfold lamTM; linarith [hA_pos, hB_pos]

lemma abs_dTM_lt : 2 * |dTM| < lamTM := by
  unfold dTM lamTM
  have := hA_pos; have := hB_pos
  rw [abs_div, abs_two]
  have : |hA - hB| < hA + hB := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

/-- `D(q) = G(q + d) - G(q - d)`. -/
def Dd (R d q : ℝ) : ℝ := Gz R (q + d) - Gz R (q - d)

lemma Dd_abs {R : ℝ} (hR : 0 ≤ R) (d q : ℝ) : |Dd R d q| ≤ 4 * R * |d| := by
  unfold Dd
  have := Gz_lip hR (q + d) (q - d)
  rw [show q + d - (q - d) = 2 * d by ring, abs_mul, abs_two] at this; linarith

lemma pair_diff {R d q lam : ℝ} (hR : 0 < R) (hl : 0 < lam) (hd : 2 * |d| < lam) :
    |Dd R d q - Dd R d (q + lam)| ≤
      (if -R ≤ q - |d| ∧ q + lam + |d| ≤ R then 4 * |d| * lam else 0) +
      (if q - |d| < -R ∧ -R < q + lam + |d| then 8 * R * |d| else 0) +
      (if q - |d| < R ∧ R < q + lam + |d| then 8 * R * |d| else 0) := by
  have h0 : ∀ (P : Prop) [Decidable P] (a : ℝ), 0 ≤ a → 0 ≤ (if P then a else 0) := by
    intro P _ a ha; split_ifs <;> linarith
  have hda := abs_nonneg d
  have hle_d := le_abs_self d; have hge_d := neg_abs_le d
  by_cases hI : -R ≤ q - |d| ∧ q + lam + |d| ≤ R
  · rw [if_pos hI]
    have hq : ∀ t, -R ≤ t → t ≤ R → Gz R t = R ^ 2 - t ^ 2 := fun t h1 h2 => by
      unfold Gz; rw [max_eq_left (by nlinarith)]
    have e : Dd R d q - Dd R d (q + lam) = 4 * d * lam := by
      unfold Dd
      rw [hq (q + d) (by linarith) (by linarith), hq (q - d) (by linarith) (by linarith),
        hq (q + lam + d) (by linarith) (by linarith), hq (q + lam - d) (by linarith) (by linarith)]
      ring
    rw [e, abs_mul, abs_mul, abs_of_pos hl, show |(4 : ℝ)| = 4 by norm_num]
    have := h0 (q - |d| < -R ∧ -R < q + lam + |d|) (8 * R * |d|) (by positivity)
    have := h0 (q - |d| < R ∧ R < q + lam + |d|) (8 * R * |d|) (by positivity)
    linarith
  · rw [if_neg hI]
    have htri : |Dd R d q - Dd R d (q + lam)| ≤ 8 * R * |d| := by
      have := Dd_abs hR.le d q; have := Dd_abs hR.le d (q + lam)
      calc _ ≤ |Dd R d q| + |Dd R d (q + lam)| := abs_sub _ _
        _ ≤ 8 * R * |d| := by linarith
    by_cases hb1 : q - |d| < -R ∧ -R < q + lam + |d|
    · rw [if_pos hb1]
      have := h0 (q - |d| < R ∧ R < q + lam + |d|) (8 * R * |d|) (by positivity)
      linarith
    · by_cases hb2 : q - |d| < R ∧ R < q + lam + |d|
      · rw [if_pos hb2, if_neg hb1]; linarith
      · rw [if_neg hb1, if_neg hb2]
        have hout : q + lam + |d| ≤ -R ∨ R ≤ q - |d| := by
          by_contra hc; push Not at hc hI hb1 hb2
          have b1 : -R ≤ q - |d| := by
            by_contra h'; push Not at h'; exact absurd (hb1 h') (not_le.mpr hc.1)
          have b2 : R < q + lam + |d| := by
            by_contra h'; push Not at h'; exact absurd (hI b1) (not_lt.mpr h')
          exact absurd (hb2 (by linarith)) (not_le.mpr b2)
        have hz : ∀ t, (t ≤ -R ∨ R ≤ t) → Gz R t = 0 := fun t ht => by
          unfold Gz; rw [max_eq_right]; rcases ht with ht | ht <;> nlinarith
        have : Dd R d q - Dd R d (q + lam) = 0 := by
          unfold Dd
          rcases hout with ho | ho
          · rw [hz (q + d) (Or.inl (by linarith)), hz (q - d) (Or.inl (by linarith)),
              hz (q + lam + d) (Or.inl (by linarith)), hz (q + lam - d) (Or.inl (by linarith))]; ring
          · rw [hz (q + d) (Or.inr (by linarith)), hz (q - d) (Or.inr (by linarith)),
              hz (q + lam + d) (Or.inr (by linarith)), hz (q + lam - d) (Or.inr (by linarith))]; ring
        rw [this, abs_zero]; norm_num

lemma antisym_sum (R y : ℝ) (hR : 0 < R) (J : ℕ) :
    |∑ k ∈ Finset.Ico (-(2 * J : ℤ)) (2 * J), sTM k * Dd R dTM (k * lamTM + lamTM / 2 - y)| ≤
      20 * R * |dTM| + 2 * |dTM| * lamTM := by
  set lam := lamTM
  set d := dTM
  have hl : 0 < lam := lamTM_pos
  have hd : 2 * |d| < lam := abs_dTM_lt
  have hda := abs_nonneg d
  have e0 : Finset.Ico (-(2 * J : ℤ)) (2 * J) = Finset.Ico (2 * (-(J : ℤ))) (2 * (-(J : ℤ)) + 2 * ((2 * J : ℕ) : ℤ)) := by
    congr 1 <;> push_cast <;> ring
  rw [e0, sum_pairs]
  set q : ℤ → ℝ := fun j => j * (2 * lam) + (lam / 2 - y)
  have hpair : ∀ j : ℤ, sTM (2 * j) * Dd R d (((2 * j : ℤ) : ℝ) * lam + lam / 2 - y) +
      sTM (2 * j + 1) * Dd R d (((2 * j + 1 : ℤ) : ℝ) * lam + lam / 2 - y) =
      sTM (2 * j) * (Dd R d (q j) - Dd R d (q j + lam)) := by
    intro j; rw [sTM_pair]; simp only [q]; push_cast; ring_nf
  simp_rw [hpair]
  set S := Finset.Ico (-(J : ℤ)) (-(J : ℤ) + ((2 * J : ℕ) : ℤ))
  have hb : ∀ j ∈ S, |sTM (2 * j) * (Dd R d (q j) - Dd R d (q j + lam))| ≤
      (if -R ≤ q j - |d| ∧ q j + lam + |d| ≤ R then 4 * |d| * lam else 0) +
      (if q j - |d| < -R ∧ -R < q j + lam + |d| then 8 * R * |d| else 0) +
      (if q j - |d| < R ∧ R < q j + lam + |d| then 8 * R * |d| else 0) := by
    intro j _
    rw [abs_mul]
    have hs : |sTM (2 * j)| = 1 := by rcases sTM_sq (2 * j) with h | h <;> rw [h] <;> norm_num
    rw [hs, one_mul]
    exact pair_diff hR hl hd
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have h2l : 0 < 2 * lam := by positivity
  have cI := card_window (lam := 2 * lam) (c := lam / 2 - y) (u := -R + |d|) (v := R - lam - |d|) h2l
    (S.filter (fun j => -R ≤ q j - |d| ∧ q j + lam + |d| ≤ R)) (fun j hj => by
      have := (Finset.mem_filter.mp hj).2; simp only [q] at this; constructor <;> linarith)
    (by rw [div_add_one h2l.ne', le_div_iff₀ h2l]; linarith)
  have cB1 := card_le_one_window (lam := 2 * lam) (c := lam / 2 - y) (a := -R - lam - |d|) h2l
    (S.filter (fun j => q j - |d| < -R ∧ -R < q j + lam + |d|)) (fun j hj => by
      have := (Finset.mem_filter.mp hj).2; simp only [q] at this; constructor <;> linarith)
  have cB2 := card_le_one_window (lam := 2 * lam) (c := lam / 2 - y) (a := R - lam - |d|) h2l
    (S.filter (fun j => q j - |d| < R ∧ R < q j + lam + |d|)) (fun j hj => by
      have := (Finset.mem_filter.mp hj).2; simp only [q] at this; constructor <;> linarith)
  have c1 : ((S.filter (fun j => q j - |d| < -R ∧ -R < q j + lam + |d|)).card : ℝ) ≤ 1 := by exact_mod_cast cB1
  have c2 : ((S.filter (fun j => q j - |d| < R ∧ R < q j + lam + |d|)).card : ℝ) ≤ 1 := by exact_mod_cast cB2
  set nI := ((S.filter (fun j => -R ≤ q j - |d| ∧ q j + lam + |d| ≤ R)).card : ℝ)
  have hnI : nI * (4 * |d| * lam) ≤ ((R - lam - |d| - (-R + |d|)) / (2 * lam) + 1) * (4 * |d| * lam) :=
    mul_le_mul_of_nonneg_right cI (by positivity)
  have e1 : ((R - lam - |d| - (-R + |d|)) / (2 * lam) + 1) * (4 * |d| * lam) =
      2 * |d| * (2 * R - lam - 2 * |d|) + 4 * |d| * lam := by field_simp; ring
  rw [e1] at hnI
  have h8 : 0 ≤ 8 * R * |d| := by positivity
  nlinarith [mul_le_mul_of_nonneg_right c1 h8, mul_le_mul_of_nonneg_right c2 h8]

/-- **Vertical bound for the Thue–Morse stacking.** -/
theorem vert_TM (R y : ℝ) (hR : 0 < R) (J : ℕ) (hJ : R + |y| + 2 * lamTM ≤ 2 * J * lamTM) :
    |∑ n ∈ Finset.Ico (-(4 * J : ℤ)) (4 * J), Gz R (Y n - y) - 8 * R ^ 3 / (3 * lamTM)| ≤
      18 * R * lamTM + 10 * R * |dTM| + |dTM| * lamTM := by
  have hl : 0 < lamTM := lamTM_pos
  have hd : 2 * |dTM| < lamTM := abs_dTM_lt
  have e0 : Finset.Ico (-(4 * J : ℤ)) (4 * J) = Finset.Ico (2 * (-(2 * J : ℤ))) (2 * (-(2 * J : ℤ)) + 2 * ((4 * J : ℕ) : ℤ)) := by
    congr 1 <;> push_cast <;> ring
  rw [e0, sum_pairs]
  have e1 : -(2 * J : ℤ) + ((4 * J : ℕ) : ℤ) = 2 * J := by push_cast; ring
  rw [e1]
  have hsplit : ∀ k : ℤ, Gz R (Y (2 * k) - y) + Gz R (Y (2 * k + 1) - y) =
      Gz R (k * lamTM + -y) + ((Gz R (k * lamTM + (lamTM / 2 - y + dTM)) + Gz R (k * lamTM + (lamTM / 2 - y - dTM))) / 2 +
        sTM k * Dd R dTM (k * lamTM + lamTM / 2 - y) / 2) := by
    intro k
    rw [Y_even, Y_odd, height_sign]
    unfold Dd
    rcases sTM_sq k with hs | hs <;> rw [hs] <;> ring_nf
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_add_distrib]
  have hB : ∀ c : ℝ, |c| ≤ |y| + lamTM → R + |c| + lamTM ≤ ((2 * J : ℕ) : ℝ) * lamTM := by
    intro c hc; push_cast; linarith
  have hd' : |dTM| ≤ lamTM / 2 := by linarith
  have L0 := lattice_G_Ico lamTM R (-y) hl hR (2 * J) (hB _ (by rw [abs_neg]; linarith))
  have L1 := lattice_G_Ico lamTM R (lamTM / 2 - y + dTM) hl hR (2 * J) (hB _ (by
    calc |lamTM / 2 - y + dTM| ≤ |lamTM / 2| + |y| + |dTM| := by
          calc |lamTM / 2 - y + dTM| ≤ |lamTM / 2 - y| + |dTM| := abs_add_le _ _
            _ ≤ |lamTM / 2| + |y| + |dTM| := by linarith [abs_sub (lamTM / 2) y]
      _ ≤ |y| + lamTM := by rw [abs_of_pos (by positivity)]; linarith))
  have L2 := lattice_G_Ico lamTM R (lamTM / 2 - y - dTM) hl hR (2 * J) (hB _ (by
    calc |lamTM / 2 - y - dTM| ≤ |lamTM / 2| + |y| + |dTM| := by
          calc |lamTM / 2 - y - dTM| ≤ |lamTM / 2 - y| + |dTM| := abs_sub _ _
            _ ≤ |lamTM / 2| + |y| + |dTM| := by linarith [abs_sub (lamTM / 2) y]
      _ ≤ |y| + lamTM := by rw [abs_of_pos (by positivity)]; linarith))
  have A := antisym_sum R y hR J
  have hX : 8 * R ^ 3 / (3 * lamTM) = 2 * (4 * R ^ 3 / (3 * lamTM)) := by ring
  push_cast at L0 L1 L2 A ⊢
  rw [hX]
  rw [abs_le] at L0 L1 L2 A ⊢
  constructor <;> linarith [L0.1, L0.2, L1.1, L1.2, L2.1, L2.2, A.1, A.2]

end

end TorquatoStillinger.TM3
