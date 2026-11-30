module

public import TorquatoStillinger.NonPisot.Occurrences

@[expose] public section


/-!
# Pointwise ball-count estimate on an occurrence window

For even `j ≥ 20`, `R = 60 λ₁^j`, an occurrence of `w` at letter `t` (block `s = sj j t`), and a
centre with `x.2 = Y_s + λ₁^j (y₀ + δ)` whose window lies inside the occurrence region:

  `|N(x, R) - C(R) - λ₂^j λ₁^j MTn 60 y₀ w 0 0 ε δ| ≤ λ₂^j K̃ (240 λ₁^j / L) + E_j`,

with `E_j = 78 (120 λ₁^j / L) + 18 (120 λ₁^j / h_A + 2)`.
-/

namespace TorquatoStillinger

noncomputable section

lemma sum_Ico_int_eq_range (f : ℤ → ℝ) (a : ℤ) (K : ℕ) :
    ∑ n ∈ Finset.Ico a (a + K), f n = ∑ i ∈ Finset.range K, f (a + i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : Finset.Ico a (a + ((K + 1 : ℕ) : ℤ)) = insert (a + K) (Finset.Ico a (a + K)) := by
      ext n; simp only [Finset.mem_insert, Finset.mem_Ico]; push_cast; omega
    rw [this, Finset.sum_insert (by simp)]; ring

/-- At most `2R/h_A + 2` blocks meet a strip of height `2R`. -/
lemma meets_count (ω : ℤ → Bool) (y R : ℝ) (hR : 0 ≤ R) (S : Finset ℤ) :
    ∑ n ∈ S, (if blockMeets ω y R n then (18 : ℝ) else 0) ≤ 18 * (2 * R / hA + 2) := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  set T := S.filter (blockMeets ω y R)
  have hA0 := hA_pos
  have hq0 : 0 ≤ 2 * R / hA := div_nonneg (by linarith) (le_of_lt hA0)
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]; simp; linarith
  · set n0 := T.min' h
    have hn0 : n0 ∈ T := T.min'_mem h
    have hn0m := (Finset.mem_filter.mp hn0).2
    set K := ⌊2 * R / hA⌋₊
    have hsub : T ⊆ Finset.Icc n0 (n0 + 1 + K) := by
      intro n hn
      have hm := (Finset.mem_filter.mp hn).2
      have hle : n0 ≤ n := T.min'_le n hn
      rw [Finset.mem_Icc]; refine ⟨hle, ?_⟩
      by_contra hc; push Not at hc
      have hY := blockBaseY_add_nat_ge ω (n0 + 1) (n - (n0 + 1)).toNat
      rw [show n0 + 1 + (((n - (n0 + 1)).toNat : ℕ) : ℤ) = n by omega] at hY
      have h2R : (((n - (n0 + 1)).toNat : ℕ) : ℝ) * hA ≤ 2 * R := by
        have := hm.1; have := hn0m.2; linarith
      have hk : (K : ℝ) + 1 ≤ (((n - (n0 + 1)).toNat : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K + 1 ≤ (n - (n0 + 1)).toNat)
      have hfl : 2 * R / hA < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have : ((K : ℝ) + 1) * hA ≤ 2 * R := le_trans (mul_le_mul_of_nonneg_right hk (le_of_lt hA0)) h2R
      rw [div_lt_iff₀ hA0] at hfl
      linarith
    have hcard : (T.card : ℝ) ≤ (K : ℝ) + 2 := by
      have h1 := Finset.card_le_card hsub
      rw [Int.card_Icc, show n0 + 1 + (K : ℤ) + 1 - n0 = ((K + 2 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast] at h1
      exact_mod_cast h1
    have hK : (K : ℝ) ≤ 2 * R / hA := Nat.floor_le hq0
    nlinarith

/-- Sum of `|ΔF|` over consecutive block ends is at most `2 F(0)`. -/
lemma sum_absdiff_le (ω : ℤ → Bool) (R y : ℝ) (s : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N,
      |chordLen R (blockBaseY ω (s + (i + 1 : ℕ) + 1) - y) - chordLen R (blockBaseY ω (s + i + 1) - y)| ≤
      2 * chordLen R 0 := by
  set Y : ℕ → ℝ := fun i => blockBaseY ω (s + i + 1)
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (sum_Fvar_le R y Y N)
  have hmono : Y i ≤ Y (i + 1) := blockBaseY_mono ω (by push_cast; omega)
  have := F_sub_le_Fvar' R y (Y i) (Y (i + 1)) hmono
  rw [abs_sub_comm] at this
  simpa [Y] using this

lemma Kseq_even_le (j : ℕ) (hj : Even j) : Kseq j ≤ lam2 ^ j * Ktilde := by
  have := Kseq_le j
  rw [hj.neg_pow] at this
  unfold Ktilde; exact this

lemma lam2_pow_pos (j : ℕ) (hj : Even j) : 0 < lam2 ^ j := by
  rw [← hj.neg_pow]; exact pow_pos (by linarith [lam2_neg]) j

/-- **Pointwise two-sided estimate on an occurrence window.** -/
theorem count_on_window (j : ℕ) (hj : 20 ≤ j) (heven : Even j) (t : ℕ) (w : List Bool)
    (hw : ∀ l < w.length, uSeq (t + l) = w.getD l false)
    (hq : |wsum qLen w| ≤ 100) (y0 δ : ℝ) (x : Vec2)
    (hx : x.2 = blockBaseY omegaSub (sj j t : ℤ) + lam1 ^ j * (y0 + δ))
    (hlo : 60 ≤ y0 + δ) (hhi : y0 + δ + 60 + 1 / 100 ≤ wsum pLen w) :
    |(ballCount (Sigma7Packing omegaSub) x (60 * lam1 ^ j) : ℝ) - CR (60 * lam1 ^ j) -
        lam2 ^ j * (lam1 ^ j * MTn 60 y0 w 0 0 ((lam2 / lam1) ^ j) δ)| ≤
      lam2 ^ j * Ktilde * (2 * chordLen (60 * lam1 ^ j) 0) + 39 * (2 * chordLen (60 * lam1 ^ j) 0) +
        18 * (2 * (60 * lam1 ^ j) / hA + 2) := by
  set R := 60 * lam1 ^ j with hRdef
  have hl1 : 0 < lam1 ^ j := pow_pos lam1_pos j
  have hR : 0 ≤ R := by positivity
  set s : ℤ := (sj j t : ℤ)
  set N := (substN j w).length
  set Ys := blockBaseY omegaSub s
  set y := x.2
  have hYs0 : 0 ≤ Ys := Y_sj_nonneg j t
  have hocc := occ_block j t w hw
  -- window inside the occurrence
  have hε := eps_small j hj
  have hend := Y_occ_end j t w hw
  have hqterm : |lam2 ^ j * wsum qLen w| ≤ lam1 ^ j * (1 / 100) := by
    have e : lam2 ^ j * wsum qLen w = lam1 ^ j * ((lam2 / lam1) ^ j * wsum qLen w) := by
      rw [div_pow]; field_simp
    rw [e, abs_mul, abs_of_pos hl1, abs_mul]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hl1)
    calc |(lam2 / lam1) ^ j| * |wsum qLen w| ≤ (1 / 10 ^ 4) * 100 :=
          mul_le_mul hε hq (abs_nonneg _) (by norm_num)
      _ = 1 / 100 := by norm_num
  have hwin_lo : Ys ≤ y - R := by
    rw [hx]; have : lam1 ^ j * 60 ≤ lam1 ^ j * (y0 + δ) := mul_le_mul_of_nonneg_left hlo (le_of_lt hl1)
    simp only [Ys, R] at *; nlinarith
  have hwin_hi : y + R ≤ blockBaseY omegaSub (s + N) := by
    rw [hend, hx]
    have h1 : lam1 ^ j * (y0 + δ + 60 + 1 / 100) ≤ lam1 ^ j * wsum pLen w :=
      mul_le_mul_of_nonneg_left hhi (le_of_lt hl1)
    have h2 := (abs_le.mp hqterm).1
    simp only [R]; nlinarith
  -- box index
  obtain ⟨B0, hB0⟩ := ballCount_rows omegaSub x R hR
  set B : ℕ := max B0 (sj j t + N)
  have hBB0 : B0 ≤ B := le_max_left _ _
  have hBs : sj j t + N ≤ B := le_max_right _ _
  have hrows := hB0 B hBB0
  have hmeets := meets_count omegaSub y R hR (Finset.Ico (-(B : ℤ)) B)
  -- block reduction on [-B, B)
  have hIco : Finset.Ico (-(B : ℤ)) B = Finset.Ico (-(B : ℤ)) (-(B : ℤ) + ((2 * B : ℕ) : ℤ)) := by
    congr 1; push_cast; ring
  have hYmB : blockBaseY omegaSub (-(B : ℤ)) ≤ y - R := by
    have : blockBaseY omegaSub (-(B : ℤ)) ≤ blockBaseY omegaSub 0 := blockBaseY_mono _ (by omega)
    rw [blockBaseY_zero] at this; linarith
  have hYB : y + R ≤ blockBaseY omegaSub (-(B : ℤ) + ((2 * B : ℕ) : ℤ)) := by
    have : blockBaseY omegaSub (s + N) ≤ blockBaseY omegaSub (-(B : ℤ) + ((2 * B : ℕ) : ℤ)) :=
      blockBaseY_mono _ (by push_cast; simp only [s]; omega)
    linarith
  have hred := block_reduction omegaSub R y hR (-(B : ℤ)) (2 * B) hYmB hYB
  rw [← sum_Ico_int_eq_range, ← sum_Ico_int_eq_range (fun n => psi (omegaSub n) *
    chordLen R (blockBaseY omegaSub (n + 1) - y)), ← hIco] at hred
  -- restrict the ψ-sum to the occurrence
  have hrestrict : ∑ n ∈ Finset.Ico (-(B : ℤ)) B, psi (omegaSub n) * chordLen R (blockBaseY omegaSub (n + 1) - y) =
      ∑ i ∈ Finset.range N, psi (omegaSub (s + i)) * chordLen R (blockBaseY omegaSub (s + i + 1) - y) := by
    rw [← sum_Ico_int_eq_range (fun n => psi (omegaSub n) * chordLen R (blockBaseY omegaSub (n + 1) - y))]
    symm
    apply Finset.sum_subset
    · intro n hn; simp only [Finset.mem_Ico, s] at hn ⊢
      have := Y_sj_nonneg j t
      constructor <;> omega
    · intro n hn hnot
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn hnot
      have hz : chordLen R (blockBaseY omegaSub (n + 1) - y) = 0 := by
        apply chordLen_eq_zero_of_abs_ge hR
        rcases hnot with h | h
        · have : blockBaseY omegaSub (n + 1) ≤ Ys := blockBaseY_mono _ (by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : blockBaseY omegaSub (s + N) ≤ blockBaseY omegaSub (n + 1) := blockBaseY_mono _ (by omega)
          rw [abs_of_nonneg (by linarith)]; linarith
      rw [hz, mul_zero]
  rw [hrestrict] at hred
  -- word Abel + scaling
  have habel := word_abel omegaSub R y j w s hocc
  have hvar := sum_absdiff_le omegaSub R y s N
  have hscale := MTpos_eq_scaled 60 y0 δ j w Ys 0 0
  simp only [mul_zero, add_zero] at hscale
  have hy' : y = Ys + lam1 ^ j * (y0 + δ) := hx
  rw [← hy', show 60 * lam1 ^ j = R from rfl] at hscale
  rw [hscale] at habel
  have hK := Kseq_even_le j heven
  have hK0 : 0 ≤ Kseq j := le_trans (abs_nonneg _) (strict_prefix_bound j false 0 (substN_length_pos j false))
  have hF0 : 0 ≤ chordLen R 0 := chordLen_nonneg _ _
  have habel' : |∑ i ∈ Finset.range N, psi (omegaSub (s + i)) * chordLen R (blockBaseY omegaSub (s + i + 1) - y) -
      lam2 ^ j * (lam1 ^ j * MTn 60 y0 w 0 0 ((lam2 / lam1) ^ j) δ)| ≤ lam2 ^ j * Ktilde * (2 * chordLen R 0) := by
    refine le_trans habel (le_trans (mul_le_mul_of_nonneg_left hvar hK0) ?_)
    exact mul_le_mul_of_nonneg_right hK (by linarith)
  -- combine
  set G := ∑ i ∈ Finset.range N, psi (omegaSub (s + i)) * chordLen R (blockBaseY omegaSub (s + i + 1) - y)
  set Srow := ∑ n ∈ Finset.Ico (-(B : ℤ)) B, rowChord omegaSub R y n
  have e1 := abs_le.mp hrows
  have e2 := abs_le.mp hred
  have e3 := abs_le.mp habel'
  rw [abs_le]; constructor <;> linarith

end

end TorquatoStillinger
