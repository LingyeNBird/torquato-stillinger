module

public import TorquatoStillinger.Kendall.Slices

@[expose] public section


/-!
# Unfolding a periodic sum over a fundamental interval

`Σ_{|m| ≤ K} ∫₀¹ Φ(T x, T x - c - m T) dx = (1/T) ∫_{-ρ}^{ρ} Φ(v + c, v) dv`
when `Φ` is `T`-periodic in its first argument and vanishes when `|second argument| > ρ`,
provided the translated cells cover `[-ρ, ρ]`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set Real Finset

/-- Adjacent intervals `[a + j T, a + (j+1) T]`, `j < n`, add up. -/
lemma sum_adjacent (h : ℝ → ℝ) (a T : ℝ) (n : ℕ) (hi : ∀ u v, IntervalIntegrable h volume u v) :
    ∑ j ∈ range n, ∫ v in (a + j * T)..(a + (j + 1) * T), h v = ∫ v in a..(a + n * T), h v := by
  have := intervalIntegral.sum_integral_adjacent_intervals (f := h) (a := fun j : ℕ => a + j * T) (n := n)
    (fun k _ => hi _ _)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero] at this
  exact this

theorem unfold1 (Φ : ℝ → ℝ → ℝ) (T c ρ : ℝ) (hT : 0 < T) (K : ℕ)
    (hper : ∀ u w, Φ (u + T) w = Φ u w) (hsupp : ∀ u w, ρ < |w| → Φ u w = 0)
    (hi : ∀ (d : ℝ) (u v : ℝ), IntervalIntegrable (fun w => Φ (w + d) w) volume u v)
    (hlo : -c - K * T ≤ -ρ) (hhi : ρ ≤ -c + (K + 1) * T) (hρ : 0 ≤ ρ) :
    ∑ m ∈ Finset.Icc (-(K : ℤ)) K, ∫ x in (0 : ℝ)..1, Φ (T * x) (T * x - c - m * T) =
      T⁻¹ * ∫ v in (-ρ)..ρ, Φ (v + c) v := by
  -- periodicity in multiples of `T`
  have hperZ : ∀ (m : ℤ) u w, Φ (u + m * T) w = Φ u w := by
    have hnat : ∀ (k : ℕ) u w, Φ (u + k * T) w = Φ u w := by
      intro k; induction k with
      | zero => simp
      | succ k ih => intro u w; rw [show u + ((k + 1 : ℕ) : ℝ) * T = (u + k * T) + T by push_cast; ring, hper, ih]
    intro m u w
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · push_cast; exact hnat k u w
    · have := hnat k (u - k * T) w
      rw [show u - k * T + k * T = u by ring] at this
      push_cast; rw [show u + -(k : ℝ) * T = u - k * T by ring, ← this]
  -- each term
  have hterm : ∀ m : ℤ, ∫ x in (0 : ℝ)..1, Φ (T * x) (T * x - c - m * T) =
      T⁻¹ * ∫ v in (-c - m * T)..(T - c - m * T), Φ (v + c) v := by
    intro m
    have := intervalIntegral.integral_comp_mul_sub (fun v => Φ (v + c + m * T) v) (a := 0) (b := 1)
      (show T ≠ 0 from hT.ne') (c + m * T)
    simp only [mul_zero, zero_sub, mul_one, smul_eq_mul] at this
    rw [show (-(c + m * T)) = -c - m * T by ring, show T - (c + m * T) = T - c - m * T by ring] at this
    calc ∫ x in (0 : ℝ)..1, Φ (T * x) (T * x - c - m * T)
        = ∫ x in (0 : ℝ)..1, Φ (T * x - (c + m * T) + c + m * T) (T * x - (c + m * T)) := by
          apply integral_congr; intro x _; simp only; congr 1 <;> ring
      _ = T⁻¹ * ∫ v in (-c - m * T)..(T - c - m * T), Φ (v + c + m * T) v := this
      _ = T⁻¹ * ∫ v in (-c - m * T)..(T - c - m * T), Φ (v + c) v := by
          congr 1; apply integral_congr; intro v _; simp only; rw [hperZ]
  rw [sum_congr rfl (fun m _ => hterm m), ← Finset.mul_sum]
  congr 1
  -- reindex `m = K - j`
  have hreindex : ∑ m ∈ Finset.Icc (-(K : ℤ)) K, ∫ v in (-c - m * T)..(T - c - m * T), Φ (v + c) v =
      ∑ j ∈ range (2 * K + 1), ∫ v in ((-c - K * T) + j * T)..((-c - K * T) + (j + 1) * T), Φ (v + c) v := by
    apply Finset.sum_bij' (fun m _ => ((K : ℤ) - m).toNat) (fun j _ => (K : ℤ) - j)
    · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have e : (((K : ℤ) - m).toNat : ℝ) = (K : ℝ) - m := by
        have : (((K : ℤ) - m).toNat : ℤ) = (K : ℤ) - m := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [e]; congr 1 <;> ring
  rw [hreindex, sum_adjacent _ _ _ _ (hi c)]
  -- restrict to `[-ρ, ρ]`
  push_cast
  set A := -c - K * T
  set B := A + (2 * K + 1 : ℝ) * T
  have hB : B = -c + (K + 1) * T := by simp only [B, A]; ring
  rw [← integral_add_adjacent_intervals (hi c A (-ρ)) (hi c (-ρ) B),
    ← integral_add_adjacent_intervals (hi c (-ρ) ρ) (hi c ρ B)]
  have z1 : ∫ v in A..(-ρ), Φ (v + c) v = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [ae_ne_real (-ρ)] with y hy hyI
      rw [uIoc_of_le hlo] at hyI
      have hlt : y < -ρ := lt_of_le_of_ne hyI.2 hy
      exact hsupp _ _ (by rw [abs_of_neg (by linarith)]; linarith)
  have z3 : ∫ v in ρ..B, Φ (v + c) v = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards with y hyI
      rw [uIoc_of_le (by rw [hB]; exact hhi)] at hyI
      exact hsupp _ _ (by rw [abs_of_pos (by linarith [hyI.1])]; exact hyI.1)
  rw [z1, z3]; ring

end

end TorquatoStillinger
