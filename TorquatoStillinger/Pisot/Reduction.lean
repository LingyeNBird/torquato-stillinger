module

public import TorquatoStillinger.Pisot.Instances

@[expose] public section


/-!
# Reduction: bounded discrepancy + uniform mean of `S` ⇒ `VertHyp`

This is the paper criterion of `notes/pisot_hyperuniform.md` §2. If `S` is a primitive of
`ψ_λ ∘ ω` with

* **(B)** `|S| ≤ B`, and
* **(U)** a uniform Cesàro mean `S̄`,

and `ψ_λ(a) ≠ ψ_λ(b)`, then `ω` satisfies `VertHyp ω λ`, so `Sigma7Packing ω` is hyperuniform.
On a two-letter alphabet every letter function is `f₀ + f₁ ψ`, and `S_{n+1} ψ_n` telescopes up to
`ψ_n²`. This reduces everything to (B) and (U).
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- Coefficients of a letter function in the basis `{1, ψ}`. -/
def coef1 (ψ f : Bool → ℝ) : ℝ := (f false - f true) / (ψ false - ψ true)
def coef0 (ψ f : Bool → ℝ) : ℝ := f false - coef1 ψ f * ψ false

lemma letter_decomp (ψ f : Bool → ℝ) (hne : ψ false ≠ ψ true) (x : Bool) :
    f x = coef0 ψ f + coef1 ψ f * ψ x := by
  have h : ψ false - ψ true ≠ 0 := sub_ne_zero.mpr hne
  cases x
  · unfold coef0; ring
  · unfold coef0 coef1; field_simp; ring

/-- **Reduction theorem.** -/
def vertHyp_of_bounded_uniform (ω : ℤ → Bool) (lam : ℝ) (S : ℤ → ℝ)
    (hS : ∀ n, S (n + 1) = S n + psiL lam (ω n)) (B : ℝ) (hSb : ∀ n, |S n| ≤ B)
    (hne : psiL lam false ≠ psiL lam true) (Sbar : ℝ)
    (hU : ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ →
      |∑ i ∈ range ℓ, (S (n0 + i) - Sbar)| ≤ ε * ℓ) : VertHyp ω lam := by
  classical
  set ψ := psiL lam
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hSb 0)
  have hψn : ∀ n, psiL lam (ω n) = S (n + 1) - S n := fun n => by rw [hS]; ring
  -- decompositions
  set h0 := coef0 ψ blockHeight; set h1 := coef1 ψ blockHeight
  set m0 := coef0 ψ (mL lam); set m1 := coef1 ψ (mL lam)
  set p0 := coef0 ψ (fun x => ψ x ^ 2); set p1 := coef1 ψ (fun x => ψ x ^ 2)
  have hh : ∀ x, blockHeight x = h0 + h1 * ψ x := letter_decomp ψ _ hne
  have hm : ∀ x, mL lam x = m0 + m1 * ψ x := letter_decomp ψ _ hne
  have hp : ∀ x, ψ x ^ 2 = p0 + p1 * ψ x := letter_decomp ψ (fun x => ψ x ^ 2) hne
  -- height window sums
  have hHwin : ∀ (n0 : ℤ) (ℓ : ℕ), ∑ i ∈ range ℓ, (blockHeight (ω (n0 + i)) - h0) =
      h1 * (S (n0 + ℓ) - S n0) := by
    intro n0 ℓ
    have := window_eq_prim (fun n => blockHeight (ω n) - h0) (fun n => h1 * S n)
      (fun n => by show h1 * S (n + 1) = h1 * S n + (blockHeight (ω n) - h0); rw [hS, hh]; ring) n0 ℓ
    rw [this]; ring
  have hHb : ∀ (n0 : ℤ) (ℓ : ℕ), |∑ i ∈ range ℓ, (blockHeight (ω (n0 + i)) - h0)| ≤ 2 * |h1| * B := by
    intro n0 ℓ
    rw [hHwin, abs_mul]
    have := abs_sub (S (n0 + ℓ)) (S n0)
    have := hSb (n0 + ℓ); have := hSb n0
    nlinarith [abs_nonneg h1]
  have hh0 : 0 < h0 := by
    by_contra hc; push_neg at hc
    obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (2 * |h1| * B / hA)
    have hb := hHb 0 ℓ
    have hge : (ℓ : ℝ) * hA ≤ ∑ i ∈ range ℓ, (blockHeight (ω (0 + i)) - h0) := by
      calc (ℓ : ℝ) * hA = ∑ _i ∈ range ℓ, hA := by simp
        _ ≤ _ := sum_le_sum (fun i _ => by linarith [hA_le_blockHeight (ω (0 + i))])
    have hA0 := hA_pos
    rw [div_lt_iff₀ hA0] at hℓ
    have := le_abs_self (∑ i ∈ range ℓ, (blockHeight (ω (0 + i)) - h0))
    linarith
  -- `W` window sums
  set c1 := m1 - h1 * p1 / 2
  set Wbar := m0 - h1 * p0 / 2 - h0 * Sbar
  have hWid : ∀ n : ℤ, mL lam (ω n) - S (n + 1) * blockHeight (ω n) - Wbar =
      -h0 * (S (n + 1) - Sbar) + c1 * (S (n + 1) - S n) - h1 / 2 * (S (n + 1) ^ 2 - S n ^ 2) := by
    intro n
    have e1 := hm (ω n); have e2 := hh (ω n); have e3 := hp (ω n)
    have e4 : ψ (ω n) = S (n + 1) - S n := hψn n
    simp only [c1, Wbar]
    linear_combination e1 - S (n + 1) * e2 - (h1 / 2) * e3 +
      (m1 - h1 * p1 / 2 - S (n + 1) * h1 + (h1 / 2) * (ψ (ω n) + (S (n + 1) - S n))) * e4
  exact {
    S := S
    hS := hS
    Bs := B
    hSb := hSb
    hbar := h0
    hbar_pos := hh0
    B1 := 2 * |h1| * B
    hB1 := hHb
    Wbar := Wbar
    hW := by
      intro ε hε
      have hh0a : 0 < |h0| + 1 := by positivity
      obtain ⟨ℓ1, hℓ1⟩ := hU (ε / (2 * (|h0| + 1))) (by positivity)
      set C : ℝ := 2 * |c1| * B + |h1| * B ^ 2
      have hC : 0 ≤ C := by positivity
      obtain ⟨ℓ2, hℓ2⟩ := exists_nat_gt (2 * C / ε)
      refine ⟨max ℓ1 ℓ2, fun n0 ℓ hℓ => ?_⟩
      have hl1 : ℓ1 ≤ ℓ := le_trans (le_max_left _ _) hℓ
      have hl2 : (ℓ2 : ℝ) ≤ ℓ := by exact_mod_cast le_trans (le_max_right _ _) hℓ
      simp_rw [hWid]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have t1 : ∑ i ∈ range ℓ, (S (n0 + ↑i + 1) - Sbar) = ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar) := by
        apply sum_congr rfl; intro i _; congr 2; ring
      have t2 : ∑ i ∈ range ℓ, (S (n0 + ↑i + 1) - S (n0 + ↑i)) = S (n0 + ℓ) - S n0 :=
        window_eq_prim (fun n => S (n + 1) - S n) S (fun n => by ring) n0 ℓ
      have t3 : ∑ i ∈ range ℓ, (S (n0 + ↑i + 1) ^ 2 - S (n0 + ↑i) ^ 2) = S (n0 + ℓ) ^ 2 - S n0 ^ 2 :=
        window_eq_prim (fun n => S (n + 1) ^ 2 - S n ^ 2) (fun n => S n ^ 2) (fun n => by ring) n0 ℓ
      rw [t1, t2, t3]
      have u1 := hℓ1 (n0 + 1) ℓ hl1
      have u2 : |c1 * (S (n0 + ℓ) - S n0)| ≤ 2 * |c1| * B := by
        rw [abs_mul]; have := abs_sub (S (n0 + ℓ)) (S n0)
        have := hSb (n0 + ℓ); have := hSb n0; nlinarith [abs_nonneg c1]
      have u3 : |h1 / 2 * (S (n0 + ℓ) ^ 2 - S n0 ^ 2)| ≤ |h1| * B ^ 2 := by
        rw [abs_mul, abs_div, abs_two]
        have a1 : S (n0 + ℓ) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb _) 2
        have a2 : S n0 ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hSb _) 2
        have : |S (n0 + ℓ) ^ 2 - S n0 ^ 2| ≤ 2 * B ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (S (n0 + ℓ)), sq_nonneg (S n0)]
        have := abs_nonneg h1
        nlinarith
      have u4 : |-h0 * ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar)| ≤ |h0| * (ε / (2 * (|h0| + 1)) * ℓ) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left u1 (abs_nonneg _)
      have u5 : |h0| * (ε / (2 * (|h0| + 1)) * ℓ) ≤ ε / 2 * ℓ := by
        rw [show |h0| * (ε / (2 * (|h0| + 1)) * ℓ) = (|h0| / (|h0| + 1)) * (ε / 2 * ℓ) by field_simp]
        have : |h0| / (|h0| + 1) ≤ 1 := by rw [div_le_one hh0a]; linarith
        have : 0 ≤ ε / 2 * ℓ := by positivity
        nlinarith [div_nonneg (abs_nonneg h0) hh0a.le]
      have u6 : C ≤ ε / 2 * ℓ := by
        rw [div_lt_iff₀ hε] at hℓ2; nlinarith
      calc _ ≤ |-h0 * ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar)| + |c1 * (S (n0 + ℓ) - S n0)| +
            |h1 / 2 * (S (n0 + ℓ) ^ 2 - S n0 ^ 2)| := by
            have := abs_add_le (-h0 * ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar) + c1 * (S (n0 + ℓ) - S n0))
              (-(h1 / 2 * (S (n0 + ℓ) ^ 2 - S n0 ^ 2)))
            have := abs_add_le (-h0 * ∑ i ∈ range ℓ, (S ((n0 + 1) + ↑i) - Sbar)) (c1 * (S (n0 + ℓ) - S n0))
            rw [abs_neg] at *
            rw [sub_eq_add_neg]; linarith
        _ ≤ ε * ℓ := by simp only [C] at u6; linarith }

/-- **Criterion (B)+(U).** -/
theorem hyperuniform_of_bounded_uniform (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (S : ℤ → ℝ)
    (hS : ∀ n, S (n + 1) = S n + psiL lam (ω n)) (B : ℝ) (hSb : ∀ n, |S n| ≤ B)
    (hne : psiL lam false ≠ psiL lam true) (Sbar : ℝ)
    (hU : ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ →
      |∑ i ∈ range ℓ, (S (n0 + i) - Sbar)| ≤ ε * ℓ) :
    IsHyperuniformDeterministic (Sigma7Packing ω) :=
  hyperuniform_of_vertHyp ω lam hlam (vertHyp_of_bounded_uniform ω lam S hS B hSb hne Sbar hU)

end

end TorquatoStillinger
