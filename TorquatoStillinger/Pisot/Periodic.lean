module

public import TorquatoStillinger.Pisot.Reduction
public import TorquatoStillinger.Pisot.FibTwoSided

@[expose] public section


/-!
# Every periodic Σ7 laminate is hyperuniform

For a slab order of period `q ≥ 1`, take `λ` = (rows per period)/(height per period). Then the
`ψ_λ`-primitive `S` is `q`-periodic, hence bounded with a uniform mean. Moreover
`λ < 6/(h_B - h_A)` because `2 h_B < 3 h_A`, so `ψ_λ(a) ≠ ψ_λ(b)`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- Window sums of a `q`-periodic sequence with zero period sum are bounded by `q C`. -/
lemma periodic_window_bound (u : ℤ → ℝ) (q : ℕ) (hq : 0 < q) (hper : ∀ n, u (n + q) = u n)
    (hzero : ∀ n0 : ℤ, ∑ i ∈ range q, u (n0 + i) = 0) (C : ℝ) (hC : ∀ n, |u n| ≤ C) :
    ∀ ℓ : ℕ, ∀ n0 : ℤ, |∑ i ∈ range ℓ, u (n0 + i)| ≤ q * C := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro n0
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
    rcases lt_or_ge ℓ q with h | h
    · calc _ ≤ ∑ i ∈ range ℓ, |u (n0 + i)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ range ℓ, C := sum_le_sum (fun i _ => hC _)
        _ = ℓ * C := by simp
        _ ≤ q * C := mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hC0
    · obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = q + ℓ' := ⟨ℓ - q, by omega⟩
      rw [sum_range_add, hzero, zero_add]
      have := ih ℓ' (by omega) (n0 + q)
      have e : ∑ i ∈ range ℓ', u (n0 + ((q + i : ℕ) : ℤ)) = ∑ i ∈ range ℓ', u ((n0 + q) + i) :=
        sum_congr rfl (fun i _ => by congr 1; push_cast; ring)
      rw [e]; exact this

lemma bounded_window_uniform (u : ℤ → ℝ) (C : ℝ) (hC : ∀ ℓ : ℕ, ∀ n0 : ℤ, |∑ i ∈ range ℓ, u (n0 + i)| ≤ C) :
    ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ → |∑ i ∈ range ℓ, u (n0 + i)| ≤ ε * ℓ := by
  intro ε hε
  obtain ⟨ℓ0, h⟩ := exists_nat_gt (C / ε)
  refine ⟨ℓ0, fun n0 ℓ hℓ => le_trans (hC ℓ n0) ?_⟩
  have : (ℓ0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [div_lt_iff₀ hε] at h
  nlinarith

/-- Period windows of a periodic sequence all have the same sum. -/
lemma window_rotate (v : ℤ → ℝ) (q : ℕ) (hq : 0 < q) (hper : ∀ n, v (n + q) = v n) :
    ∀ n0 : ℤ, ∑ i ∈ range q, v (n0 + i) = ∑ i ∈ range q, v (i : ℤ) := by
  have key : ∀ m : ℤ, ∑ i ∈ range q, v (m + 1 + i) = ∑ i ∈ range q, v (m + i) := by
    intro m
    rw [show q = (q - 1) + 1 from by omega, sum_range_succ, sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
    rw [show m + 1 + ((q - 1 : ℕ) : ℤ) = m + ((q - 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      show q - 1 + 1 = q from by omega, hper]
    congr 1
    apply sum_congr rfl; intro i _; congr 1; ring
  have kz : ∀ k : ℕ, ∑ i ∈ range q, v ((k : ℤ) + i) = ∑ i ∈ range q, v (i : ℤ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, key, ih]
  have kn : ∀ k : ℕ, ∑ i ∈ range q, v (-(k : ℤ) + i) = ∑ i ∈ range q, v (i : ℤ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← key (-((k + 1 : ℕ) : ℤ))]
      apply sum_congr rfl; intro i _; congr 1; push_cast; ring
  intro n0
  rcases le_or_gt 0 n0 with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n0 = k := ⟨n0.toNat, by omega⟩; exact kz k
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n0 = -(k : ℤ) := ⟨(-n0).toNat, by omega⟩; rw [hk]; exact kn k

lemma two_hB_lt_three_hA : 2 * hB < 3 * hA := by
  rw [hA_tt, hB_tt]; have := tt_pos; nlinarith [s2_tight.1]

lemma hA_lt_hB' : hA < hB := hA_lt_hB

/-- Any density of the form (rows)/(height) of a nonempty block word avoids the degenerate value. -/
lemma psiL_ne_of_lt (lam : ℝ) (h : lam * (hB - hA) < 6) : psiL lam false ≠ psiL lam true := by
  intro he
  simp only [psiL, blockRows_false, blockRows_true] at he
  rw [show blockHeight false = hA from rfl, show blockHeight true = hB from rfl] at he
  linarith

/-- **Periodic laminates are hyperuniform.** -/
theorem periodic_laminate_hyperuniform (ω : ℤ → Bool) (q : ℕ) (hq : 0 < q)
    (hper : ∀ n, ω (n + q) = ω n) : IsHyperuniformDeterministic (Sigma7Packing ω) := by
  classical
  set Rr : ℝ := ∑ i ∈ range q, blockRows (ω i)
  set Hh : ℝ := ∑ i ∈ range q, blockHeight (ω i)
  have hH : 0 < Hh := sum_pos (fun i _ => blockHeight_pos _) (by simp; omega)
  set lam : ℝ := Rr / Hh
  have hlam : 0 ≤ lam := div_nonneg (sum_nonneg fun i _ => blockRows_nonneg _) hH.le
  have hd : 0 < hB - hA := by linarith [hA_lt_hB]
  -- `λ < 6/(h_B - h_A)`
  have hrow : ∀ x : Bool, blockRows x * (hB - hA) < 6 * blockHeight x := by
    have := two_hB_lt_three_hA
    intro x; cases x
    · rw [blockRows_false, show blockHeight false = hA from rfl]; linarith
    · rw [blockRows_true, show blockHeight true = hB from rfl]; linarith
  have hlt : lam * (hB - hA) < 6 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hH, sum_mul, mul_sum]
    exact sum_lt_sum_of_nonempty (by simp; omega) (fun i _ => hrow _)
  have hne := psiL_ne_of_lt lam hlt
  have hshift : ∀ (f : Bool → ℝ) (n0 : ℤ), ∑ i ∈ range q, f (ω (n0 + i)) = ∑ i ∈ range q, f (ω i) :=
    fun f => window_rotate (fun n => f (ω n)) q hq (fun n => by simp only [hper])
  have hzero : ∀ n0 : ℤ, ∑ i ∈ range q, psiL lam (ω (n0 + i)) = 0 := by
    intro n0
    rw [hshift (psiL lam) n0]
    simp only [psiL]
    rw [sum_sub_distrib, ← mul_sum]
    show Rr - Rr / Hh * Hh = 0
    rw [div_mul_cancel₀ Rr hH.ne', sub_self]
  -- `S` and its bounds
  set S : ℤ → ℝ := primZ (fun n => psiL lam (ω n))
  have hS : ∀ n, S (n + 1) = S n + psiL lam (ω n) := fun n => primZ_succ _ n
  set Cψ := |psiL lam false| + |psiL lam true|
  have hψb : ∀ n, |psiL lam (ω n)| ≤ Cψ := by
    intro n; cases ω n
    · linarith [abs_nonneg (psiL lam true)]
    · linarith [abs_nonneg (psiL lam false)]
  have hψper : ∀ n, psiL lam (ω (n + q)) = psiL lam (ω n) := fun n => by rw [hper]
  have hwin := periodic_window_bound (fun n => psiL lam (ω n)) q hq hψper hzero Cψ hψb
  have hSwin : ∀ (n0 : ℤ) (ℓ : ℕ), S (n0 + ℓ) - S n0 = ∑ i ∈ range ℓ, psiL lam (ω (n0 + i)) := by
    intro n0 ℓ
    rw [window_eq_prim (fun n => psiL lam (ω n)) S hS n0 ℓ]
  have hSb : ∀ n, |S n| ≤ q * Cψ := by
    intro n
    have h0 : S 0 = 0 := primZ_zero _
    rcases le_or_gt 0 n with h | h
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
      have := hSwin 0 m; rw [h0, zero_add, sub_zero] at this
      rw [this]; simpa using hwin m 0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have := hSwin n m; rw [show n + m = 0 by omega, h0, zero_sub] at this
      rw [show S n = -(∑ i ∈ range m, psiL lam (ω (n + i))) by linarith, abs_neg]
      exact hwin m n
  -- `S` is periodic
  have hSper : ∀ n, S (n + q) = S n := by
    intro n; have := hSwin n q; rw [hzero] at this; linarith
  set Sbar : ℝ := (∑ i ∈ range q, S i) / q
  have hSzero : ∀ n0 : ℤ, ∑ i ∈ range q, (S (n0 + i) - Sbar) = 0 := by
    intro n0
    have hall : ∑ i ∈ range q, S (n0 + i) = ∑ i ∈ range q, S (i : ℤ) :=
      window_rotate S q hq hSper n0
    rw [sum_sub_distrib, hall]
    simp only [sum_const, card_range, nsmul_eq_mul, Sbar]
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
    ring
  have hSdev : ∀ n, |S n - Sbar| ≤ q * Cψ + |Sbar| := by
    intro n; have := hSb n; have := abs_sub (S n) Sbar; linarith
  have hSdevper : ∀ n, S (n + q) - Sbar = S n - Sbar := fun n => by rw [hSper]
  have hU := bounded_window_uniform (fun n => S n - Sbar) _
    (periodic_window_bound (fun n => S n - Sbar) q hq hSdevper hSzero _ hSdev)
  exact hyperuniform_of_bounded_uniform ω lam hlam S hS (q * Cψ) hSb hne Sbar hU

end

end TorquatoStillinger
