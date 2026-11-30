module

public import TorquatoStillinger.Laminate3DGen.Main

@[expose] public section


/-!
# Vertical part for stackings with controlled second-order discrepancy

If the plane heights are `Y n = α n + e n` with `|e n - ē| ≤ E` and window sums
`|Σ_{i<ℓ} (e(n₀+i) - ē)| ≤ A (1 + log(ℓ+1))`, then the parabolic kernel sums to its mean up to
`O(R log R)` (`vert_gen`). Proof: compare with the lattice `α n + ē` (`lattice_G`); the first-order
term `Σ (x_n) d_n` is handled by Abel summation against window sums.
-/

namespace TorquatoStillinger.Gen3

noncomputable section

open Finset

/-- Abel: `Σ_{k<m} k f(k) = Σ_{j<m} Σ_{j<k<m} f(k)`. -/
lemma abel_k (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range m, (k : ℝ) * f k = ∑ j ∈ range m, ∑ k ∈ Finset.Ico (j + 1) m, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have : ∀ j ∈ range m, ∑ k ∈ Finset.Ico (j + 1) (m + 1), f k = ∑ k ∈ Finset.Ico (j + 1) m, f k + f m := by
      intro j hj
      rw [Finset.sum_Ico_succ_top (by have := Finset.mem_range.mp hj; omega)]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    simp

/-- Window sums from a shifted start. -/
lemma window_Ico (f : ℤ → ℝ) (n1 : ℤ) (j m : ℕ) (hjm : j + 1 ≤ m) :
    ∑ k ∈ Finset.Ico (j + 1) m, f (n1 + k) = ∑ i ∈ range (m - (j + 1)), f ((n1 + (j + 1 : ℕ)) + i) := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1; push_cast; ring

/-- Weighted sum of a sequence with controlled windows along an arithmetic progression. -/
lemma arith_weighted (d : ℤ → ℝ) (W : ℝ) (hW0 : 0 ≤ W)
    (hW : ∀ (n0 : ℤ) (ℓ : ℕ), ℓ ≤ m → |∑ i ∈ range ℓ, d (n0 + i)| ≤ W) (n1 : ℤ) (x0 α : ℝ) (hα : 0 ≤ α) :
    |∑ k ∈ range m, (x0 + α * k) * d (n1 + k)| ≤ |x0| * W + α * m * W := by
  have e1 : ∑ k ∈ range m, (x0 + α * k) * d (n1 + k) =
      x0 * ∑ k ∈ range m, d (n1 + k) + α * ∑ k ∈ range m, (k : ℝ) * d (n1 + k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [e1, abel_k (fun k => d (n1 + k)) m]
  have h1 : |∑ k ∈ range m, d (n1 + k)| ≤ W := hW n1 m le_rfl
  have h2 : |∑ j ∈ range m, ∑ k ∈ Finset.Ico (j + 1) m, d (n1 + k)| ≤ m * W := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ j ∈ range m, |∑ k ∈ Finset.Ico (j + 1) m, d (n1 + k)| ≤ W := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [window_Ico d n1 j m (by omega)]
      exact hW _ _ (by omega)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc |x0 * ∑ k ∈ range m, d (n1 + k) + α * ∑ j ∈ range m, ∑ k ∈ Finset.Ico (j + 1) m, d (n1 + k)|
      ≤ |x0| * W + α * (m * W) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg hα]; exact mul_le_mul_of_nonneg_left h2 hα
    _ = |x0| * W + α * m * W := by ring

/-- The bound of `vert_gen`. -/
def Vbd (α E A R : ℝ) : ℝ :=
  9 * R * α + 2 * ((3 * R + α) * (A * (1 + Real.log (2 * R / α + 2)))) +
    (2 * R / α + 1) * E ^ 2 + 2 * (2 * E / α + 1) * (2 * R * E)

set_option maxHeartbeats 4000000 in
/-- **Vertical part from second-order discrepancy.** -/
theorem vert_gen {α E A R y ebar : ℝ} (hα : 0 < α) (hR : 1 ≤ R) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (Y e : ℤ → ℝ) (hY : ∀ n, Y n = α * n + e n) (he : ∀ n, |e n - ebar| ≤ E)
    (hW : ∀ (n0 : ℤ) (ℓ : ℕ), |∑ i ∈ range ℓ, (e (n0 + i) - ebar)| ≤ A * (1 + Real.log (ℓ + 1)))
    (B : ℕ) (hB : R + |ebar - y| + E + α ≤ B * α) :
    |∑ n ∈ Finset.Icc (-(B : ℤ)) B, Gz R (Y n - y) - 4 * R ^ 3 / (3 * α)| ≤ Vbd α E A R := by
  have hR0 : 0 < R := by linarith
  set c := ebar - y with hc
  set x : ℤ → ℝ := fun n => n * α + c with hx
  set d : ℤ → ℝ := fun n => e n - ebar with hd
  have hYx : ∀ n, Y n - y = x n + d n := by intro n; simp only [x, d, hY, hc]; ring
  have hdE : ∀ n, |d n| ≤ E := he
  set S := Finset.Icc (-(B : ℤ)) B
  -- lattice part
  have hlat := TM3.lattice_G α R c hα hR0 B (by linarith)
  -- perturbation
  set δ : ℤ → ℝ := fun n => Gz R (x n + d n) - Gz R (x n)
  have hsplit : ∑ n ∈ S, Gz R (Y n - y) = ∑ n ∈ S, Gz R (n * α + c) + ∑ n ∈ S, δ n := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [δ, hYx, x]; ring
  set PI : ℤ → Prop := fun n => -R + E ≤ x n ∧ x n ≤ R - E
  set PB : ℤ → Prop := fun n => ¬ PI n ∧ (-R - E < x n ∧ x n < R + E)
  have hpt : ∀ n, δ n = (if PI n then -2 * x n * d n - d n ^ 2 else 0) + (if PB n then δ n else 0) := by
    intro n
    have hq : ∀ t, -R ≤ t → t ≤ R → Gz R t = R ^ 2 - t ^ 2 := fun t h1 h2 => by
      unfold Gz; rw [max_eq_left (by nlinarith)]
    have hdn := abs_le.mp (hdE n)
    by_cases hI : PI n
    · have hB' : ¬ PB n := fun h => h.1 hI
      rw [if_pos hI, if_neg hB']
      simp only [δ]
      rw [hq (x n + d n) (by linarith [hI.1]) (by linarith [hI.2]), hq (x n) (by linarith [hI.1]) (by linarith [hI.2])]
      ring
    · by_cases hb : PB n
      · rw [if_neg hI, if_pos hb]; ring
      · rw [if_neg hI, if_neg hb]
        have hout : x n ≤ -R - E ∨ R + E ≤ x n := by
          by_contra hc'; push Not at hc'; exact hb ⟨hI, hc'⟩
        have hz : ∀ t, (t ≤ -R ∨ R ≤ t) → Gz R t = 0 := fun t ht => by
          unfold Gz; rw [max_eq_right]; rcases ht with ht | ht <;> nlinarith
        simp only [δ]
        rcases hout with ho | ho
        · rw [hz (x n + d n) (Or.inl (by linarith)), hz (x n) (Or.inl (by linarith))]; ring
        · rw [hz (x n + d n) (Or.inr (by linarith)), hz (x n) (Or.inr (by linarith))]; ring
  have hδsum : ∑ n ∈ S, δ n = ∑ n ∈ S.filter PI, (-2 * x n * d n - d n ^ 2) + ∑ n ∈ S.filter PB, δ n := by
    rw [Finset.sum_congr rfl (fun n _ => hpt n), Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  -- boundary terms
  have hBd : |∑ n ∈ S.filter PB, δ n| ≤ 2 * (2 * E / α + 1) * (2 * R * E) := by
    have hδb : ∀ n, |δ n| ≤ 2 * R * E := by
      intro n; simp only [δ]
      have := TM3.Gz_lip hR0.le (x n + d n) (x n)
      rw [show x n + d n - x n = d n by ring] at this
      have := mul_le_mul_of_nonneg_left (hdE n) (by positivity : (0 : ℝ) ≤ 2 * R); linarith
    have hsub : S.filter PB ⊆ S.filter (fun n => -R - E ≤ x n ∧ x n ≤ -R + E) ∪
        S.filter (fun n => R - E ≤ x n ∧ x n ≤ R + E) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      obtain ⟨hnS, hnI, h1, h2⟩ := hn
      by_cases h : x n < -R + E
      · left; exact ⟨hnS, h1.le, h.le⟩
      · right; refine ⟨hnS, ?_, h2.le⟩
        by_contra h'; push Not at h h'; exact hnI ⟨h, h'.le⟩
    have c1 := TM3.card_window (lam := α) (c := c) (u := -R - E) (v := -R + E) hα
      (S.filter (fun n => -R - E ≤ x n ∧ x n ≤ -R + E)) (fun n hn => (Finset.mem_filter.mp hn).2)
      (by rw [show (-R + E - (-R - E)) / α + 1 = 2 * E / α + 1 by ring]; positivity)
    have c2 := TM3.card_window (lam := α) (c := c) (u := R - E) (v := R + E) hα
      (S.filter (fun n => R - E ≤ x n ∧ x n ≤ R + E)) (fun n hn => (Finset.mem_filter.mp hn).2)
      (by rw [show (R + E - (R - E)) / α + 1 = 2 * E / α + 1 by ring]; positivity)
    rw [show (-R + E - (-R - E)) / α + 1 = 2 * E / α + 1 by ring] at c1
    rw [show (R + E - (R - E)) / α + 1 = 2 * E / α + 1 by ring] at c2
    have hcard : ((S.filter PB).card : ℝ) ≤ 2 * (2 * E / α + 1) := by
      have := Finset.card_le_card hsub
      have := Finset.card_union_le (S.filter (fun n => -R - E ≤ x n ∧ x n ≤ -R + E))
        (S.filter (fun n => R - E ≤ x n ∧ x n ≤ R + E))
      have h3 : ((S.filter PB).card : ℝ) ≤ (S.filter (fun n => -R - E ≤ x n ∧ x n ≤ -R + E)).card +
          (S.filter (fun n => R - E ≤ x n ∧ x n ≤ R + E)).card := by exact_mod_cast (by omega)
      linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun n _ => hδb n)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  -- interior terms: an integer interval
  set n1 : ℤ := ⌈(-R + E - c) / α⌉
  set n2 : ℤ := ⌊(R - E - c) / α⌋ + 1
  have hPI : ∀ n : ℤ, PI n ↔ n1 ≤ n ∧ n < n2 := by
    intro n
    simp only [PI, x, n1, n2]
    rw [Int.ceil_le, Int.lt_add_one_iff, Int.le_floor, div_le_iff₀ hα, le_div_iff₀ hα]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hfilt : S.filter PI = Finset.Ico n1 n2 := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico]
    rw [hPI]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      have hp := (hPI n).mpr h
      simp only [PI, x] at hp
      have hcab := neg_abs_le c; have hcab' := le_abs_self c
      have hlo : -((B : ℝ) * α) < n * α := by nlinarith
      have hhi : (n : ℝ) * α < B * α := by nlinarith
      have h1 : -(B : ℝ) < n := by
        by_contra hc'; push Not at hc'; nlinarith
      have h2 : (n : ℝ) < B := by
        by_contra hc'; push Not at hc'; nlinarith
      simp only [S, Finset.mem_Icc]
      constructor
      · have : -(B : ℤ) < n := by exact_mod_cast h1
        omega
      · have : n < (B : ℤ) := by exact_mod_cast h2
        omega
  have hInt : |∑ n ∈ S.filter PI, (-2 * x n * d n - d n ^ 2)| ≤
      2 * ((3 * R + α) * (A * (1 + Real.log (2 * R / α + 2)))) + (2 * R / α + 1) * E ^ 2 := by
    rw [hfilt]
    have hlogpos : 0 ≤ 1 + Real.log (2 * R / α + 2) := by
      have h0 : 0 ≤ 2 * R / α := by positivity
      have : 0 ≤ Real.log (2 * R / α + 2) := Real.log_nonneg (by linarith)
      linarith
    rcases le_or_gt n2 n1 with hle | hlt
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty, abs_zero]; positivity
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n2 = n1 + m := ⟨(n2 - n1).toNat, by omega⟩
      rw [hm, sum_Ico_range]
      -- bound on `m`
      have hI1 : PI n1 := (hPI n1).mpr ⟨le_rfl, by omega⟩
      have hI2 : PI (n1 + ((m - 1 : ℕ) : ℤ)) := (hPI _).mpr ⟨by omega, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hmR : (m : ℝ) ≤ 2 * R / α + 1 := by
        simp only [PI, x] at hI1 hI2
        have hcast : (((n1 + ((m - 1 : ℕ) : ℤ)) : ℤ) : ℝ) = (n1 : ℝ) + (m : ℝ) - 1 := by
          push_cast [Nat.cast_sub hm1]; ring
        rw [hcast] at hI2
        rw [div_add_one hα.ne', le_div_iff₀ hα]
        nlinarith [hI1.1, hI2.2]
      set W := A * (1 + Real.log (m + 1))
      have hWle : W ≤ A * (1 + Real.log (2 * R / α + 2)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        have : Real.log ((m : ℝ) + 1) ≤ Real.log (2 * R / α + 2) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hW0 : 0 ≤ W := mul_nonneg hA (by
        have : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
        linarith)
      have hWm : ∀ (n0 : ℤ) (ℓ : ℕ), ℓ ≤ m → |∑ i ∈ range ℓ, d (n0 + i)| ≤ W := by
        intro n0 ℓ hℓ
        refine (hW n0 ℓ).trans (mul_le_mul_of_nonneg_left ?_ hA)
        have hℓ' : (ℓ : ℝ) ≤ m := by exact_mod_cast hℓ
        have : Real.log ((ℓ : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by linarith)
        linarith
      have hxk : ∀ k : ℕ, x (n1 + k) = x n1 + α * k := by intro k; simp only [x]; push_cast; ring
      have hA1 := arith_weighted (m := m) d W hW0 hWm n1 (x n1) α hα.le
      have hx1 : |x n1| ≤ R := by
        simp only [PI] at hI1; rw [abs_le]; constructor <;> linarith [hI1.1, hI1.2]
      have hsplit2 : ∑ k ∈ range m, (-2 * x (n1 + k) * d (n1 + k) - d (n1 + k) ^ 2) =
          -2 * ∑ k ∈ range m, (x n1 + α * k) * d (n1 + k) - ∑ k ∈ range m, d (n1 + k) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_); rw [hxk]; ring
      rw [hsplit2]
      have hd2 : |∑ k ∈ range m, d (n1 + k) ^ 2| ≤ m * E ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        calc ∑ k ∈ range m, d (n1 + k) ^ 2 ≤ ∑ _k ∈ range m, E ^ 2 :=
              Finset.sum_le_sum (fun k _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdE _) 2)
          _ = m * E ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hαm : α * m ≤ 2 * R + α := by
        have := mul_le_mul_of_nonneg_left hmR hα.le
        rw [mul_add, mul_one, mul_div_cancel₀ _ hα.ne'] at this; linarith
      calc |-2 * ∑ k ∈ range m, (x n1 + α * k) * d (n1 + k) - ∑ k ∈ range m, d (n1 + k) ^ 2|
          ≤ 2 * |∑ k ∈ range m, (x n1 + α * k) * d (n1 + k)| + |∑ k ∈ range m, d (n1 + k) ^ 2| := by
            refine (abs_sub _ _).trans (le_of_eq ?_); rw [abs_mul]; norm_num
        _ ≤ 2 * (|x n1| * W + α * m * W) + m * E ^ 2 := by linarith
        _ ≤ 2 * ((3 * R + α) * (A * (1 + Real.log (2 * R / α + 2)))) + (2 * R / α + 1) * E ^ 2 := by
            have e1 : |x n1| * W + α * m * W ≤ (R + (2 * R + α)) * W := by
              have := mul_le_mul_of_nonneg_right hx1 hW0
              have := mul_le_mul_of_nonneg_right hαm hW0
              nlinarith
            have e2 : (R + (2 * R + α)) * W ≤ (3 * R + α) * (A * (1 + Real.log (2 * R / α + 2))) := by
              rw [show R + (2 * R + α) = 3 * R + α by ring]
              exact mul_le_mul_of_nonneg_left hWle (by positivity)
            have e3 : (m : ℝ) * E ^ 2 ≤ (2 * R / α + 1) * E ^ 2 := mul_le_mul_of_nonneg_right hmR (sq_nonneg E)
            linarith
  -- combine
  rw [hsplit, hδsum]
  unfold Vbd
  have hl := abs_le.mp hlat
  rw [abs_le] at hInt hBd ⊢
  constructor <;> linarith [hl.1, hl.2, hInt.1, hInt.2, hBd.1, hBd.2]

end

end TorquatoStillinger.Gen3
