module

public import TorquatoStillinger.Pisot.Criterion

@[expose] public section


/-!
# Hyperuniform instances: pair-balanced slab orders (periodic, Thue–Morse)

A slab order is **pair-balanced** if `ω(2k+1) = ¬ω(2k)` for all `k ∈ ℤ`. With the density
`λ = 30/(h_A + h_B)` one has `ψ_a + ψ_b = 0`, and all primitives needed by `VertHyp` are explicit:

* `S(2k) = 0`, `S(2k+1) = ψ(ω(2k))`;
* the height primitive and the `W`-primitive are bounded as soon as the coarse sequence
  `k ↦ F(ω(2k))` has a bounded primitive.

Consequences:
* `periodic_hyperuniform`: the periodic laminate `(AB)^ℤ` is hyperuniform;
* `thueMorse_hyperuniform`: the Thue–Morse laminate (`λ₂ = 0`, Pisot) is hyperuniform.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- Window sums from a primitive. -/
lemma window_eq_prim (u Φ : ℤ → ℝ) (h : ∀ n, Φ (n + 1) = Φ n + u n) (n0 : ℤ) (ℓ : ℕ) :
    ∑ i ∈ range ℓ, u (n0 + i) = Φ (n0 + ℓ) - Φ n0 := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_range_succ, ih, show n0 + ((ℓ + 1 : ℕ) : ℤ) = (n0 + ℓ) + 1 by push_cast; ring, h]; ring

lemma window_bound_of_prim (u Φ : ℤ → ℝ) (h : ∀ n, Φ (n + 1) = Φ n + u n) (C : ℝ)
    (hC : ∀ n, |Φ n| ≤ C) (n0 : ℤ) (ℓ : ℕ) : |∑ i ∈ range ℓ, u (n0 + i)| ≤ 2 * C := by
  rw [window_eq_prim u Φ h]
  have := abs_sub (Φ (n0 + ℓ)) (Φ n0)
  linarith [hC (n0 + ℓ), hC n0]

/-- Bounded primitive ⇒ uniform Cesàro means (with mean zero). -/
lemma uniform_of_prim (u Φ : ℤ → ℝ) (h : ∀ n, Φ (n + 1) = Φ n + u n) (C : ℝ)
    (hC : ∀ n, |Φ n| ≤ C) :
    ∀ ε > 0, ∃ ℓ0 : ℕ, ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ → |∑ i ∈ range ℓ, u (n0 + i)| ≤ ε * ℓ := by
  intro ε hε
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  obtain ⟨ℓ0, hℓ0⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨ℓ0, fun n0 ℓ hℓ => le_trans (window_bound_of_prim u Φ h C hC n0 ℓ) ?_⟩
  have : (ℓ0 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [div_lt_iff₀ hε] at hℓ0
  nlinarith

/-! ### Parity bookkeeping on `ℤ` -/

lemma int_even_or_odd (n : ℤ) : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · left; exact ⟨n / 2, by omega⟩
  · right; exact ⟨n / 2, by omega⟩

/-! ### Pair-balanced orders -/

/-- The density for which `ψ_a + ψ_b = 0`. -/
def lamPair : ℝ := 30 / (hA + hB)

lemma lamPair_nonneg : 0 ≤ lamPair := by unfold lamPair; have := hA_pos; have := hB_pos; positivity

lemma psi_pair (x : Bool) : psiL lamPair x + psiL lamPair (!x) = 0 := by
  have hpos : 0 < hA + hB := by have := hA_pos; have := hB_pos; linarith
  cases x <;> simp only [psiL, Bool.not_false, Bool.not_true, blockRows_false, blockRows_true] <;>
    rw [show blockHeight false = hA from rfl, show blockHeight true = hB from rfl] <;>
    unfold lamPair <;> field_simp <;> ring

lemma height_pair (x : Bool) : blockHeight x + blockHeight (!x) = hA + hB := by
  cases x <;> simp [hA, hB, add_comm]

/-- Coarse weight `F(x) = (m(x) - ψ(x) h(x)) + m(¬x)`. -/
def Fw (x : Bool) : ℝ := (mL lamPair x - psiL lamPair x * blockHeight x) + mL lamPair (!x)

/-- **Pair-balanced criterion.** If `ω(2k+1) = ¬ω(2k)` and the coarse sequence `k ↦ F(ω(2k))` has a
bounded primitive (with drift `c`), then `ω` satisfies `VertHyp` with `λ = 30/(h_A+h_B)`. -/
def vertHyp_of_pairs (ω : ℤ → Bool) (hpair : ∀ k : ℤ, ω (2 * k + 1) = !ω (2 * k))
    (c : ℝ) (Ψ : ℤ → ℝ) (BΨ : ℝ) (hΨ : ∀ k, Ψ (k + 1) = Ψ k + (Fw (ω (2 * k)) - c))
    (hΨb : ∀ k, |Ψ k| ≤ BΨ) : VertHypQ ω lamPair := by
  classical
  -- `S`
  let S : ℤ → ℝ := fun n => if n % 2 = 0 then 0 else psiL lamPair (ω (n - 1))
  have hS : ∀ n, S (n + 1) = S n + psiL lamPair (ω n) := by
    intro n
    rcases int_even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [S, show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega, ↓reduceIte,
        one_ne_zero,  zero_add]
      congr 2; ring
    · simp only [S, show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte,
        one_ne_zero,  show 2 * k + 1 - 1 = 2 * k by ring, hpair]
      linarith [psi_pair (ω (2 * k))]
  have hSb : ∀ n, |S n| ≤ |psiL lamPair false| + |psiL lamPair true| := by
    intro n
    simp only [S]
    split_ifs
    · simp only [abs_zero]; positivity
    · cases ω (n - 1) <;> simp
  -- heights
  let hbar : ℝ := (hA + hB) / 2
  let Φh : ℤ → ℝ := fun n => if n % 2 = 0 then 0 else blockHeight (ω (n - 1)) - hbar
  have hΦh : ∀ n, Φh (n + 1) = Φh n + (blockHeight (ω n) - hbar) := by
    intro n
    rcases int_even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [Φh, show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega, ↓reduceIte,
        one_ne_zero,  zero_add]
      congr 3; ring
    · simp only [Φh, show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte,
        one_ne_zero,  show 2 * k + 1 - 1 = 2 * k by ring, hpair]
      have := height_pair (ω (2 * k))
      simp only [hbar]; linarith
  have hΦhb : ∀ n, |Φh n| ≤ |hA - hbar| + |hB - hbar| := by
    intro n
    simp only [Φh]
    split_ifs
    · simp only [abs_zero]; positivity
    · cases ω (n - 1)
      · simp only [show blockHeight false = hA from rfl]; linarith [abs_nonneg (hB - hbar)]
      · simp only [show blockHeight true = hB from rfl]; linarith [abs_nonneg (hA - hbar)]
  -- `W`
  let W : ℤ → ℝ := fun n => mL lamPair (ω n) - S (n + 1) * blockHeight (ω n)
  have hWpair : ∀ k, W (2 * k) + W (2 * k + 1) = Fw (ω (2 * k)) := by
    intro k
    simp only [W, S, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega,
      one_ne_zero,  ↓reduceIte, show 2 * k + 1 - 1 = 2 * k by ring,
      hpair, Fw]
    ring
  let ΦW : ℤ → ℝ := fun n => if n % 2 = 0 then Ψ (n / 2) else Ψ (n / 2) + (W (n - 1) - c / 2)
  have hΦW : ∀ n, ΦW (n + 1) = ΦW n + (W n - c / 2) := by
    intro n
    rcases int_even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [ΦW, show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega, ↓reduceIte,
        one_ne_zero,  show (2 * k + 1) / 2 = k by omega,
        show 2 * k / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by ring]
    · simp only [ΦW, show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, ↓reduceIte,
        one_ne_zero,  show (2 * k + 1 + 1) / 2 = k + 1 by omega,
        show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by ring, hΨ]
      have := hWpair k
      linarith
  -- a uniform bound on `W`
  set CWm : ℝ := |mL lamPair false| + |mL lamPair true| +
    (|psiL lamPair false| + |psiL lamPair true|) * hB
  have hWb : ∀ n, |W n| ≤ CWm := by
    intro n
    have h1 : |mL lamPair (ω n)| ≤ |mL lamPair false| + |mL lamPair true| := by
      cases ω n <;> simp
    have h2 := hSb (n + 1)
    have hh := blockHeight_le_hB (ω n); have hh0 := blockHeight_pos (ω n)
    have h3 : |S (n + 1) * blockHeight (ω n)| ≤ (|psiL lamPair false| + |psiL lamPair true|) * hB := by
      rw [abs_mul, abs_of_pos hh0]; exact mul_le_mul h2 hh hh0.le (by positivity)
    simp only [W]
    have := abs_sub (mL lamPair (ω n)) (S (n + 1) * blockHeight (ω n))
    linarith
  have hΦWb : ∀ n, |ΦW n| ≤ BΨ + (CWm + |c / 2|) := by
    intro n
    simp only [ΦW]
    have hB0 : 0 ≤ BΨ := le_trans (abs_nonneg _) (hΨb 0)
    split_ifs
    · have := hΨb (n / 2)
      have : 0 ≤ CWm := le_trans (abs_nonneg _) (hWb 0)
      have : 0 ≤ |c / 2| := abs_nonneg _
      linarith
    · have h1 := hΨb (n / 2); have h2 := hWb (n - 1)
      have := abs_add_le (Ψ (n / 2)) (W (n - 1) - c / 2)
      have := abs_sub (W (n - 1)) (c / 2)
      linarith
  exact {
    S := S
    hS := hS
    Bs := |psiL lamPair false| + |psiL lamPair true|
    hSb := hSb
    hbar := hbar
    hbar_pos := by simp only [hbar]; have := hA_pos; have := hB_pos; positivity
    B1 := 2 * (|hA - hbar| + |hB - hbar|)
    hB1 := fun n0 ℓ => window_bound_of_prim _ Φh hΦh _ hΦhb n0 ℓ
    Wbar := c / 2
    hW := by
      intro ε hε
      obtain ⟨ℓ0, h⟩ := uniform_of_prim _ ΦW hΦW _ hΦWb ε hε
      refine ⟨ℓ0, fun n0 ℓ hℓ => ?_⟩
      have := h n0 ℓ hℓ
      convert this using 3
    Cw := 2 * (BΨ + (CWm + |c / 2|))
    hWq := fun n0 ℓ => by
      have := window_bound_of_prim _ ΦW hΦW _ hΦWb n0 ℓ
      convert this using 3 }

/-! ### Periodic laminate -/

/-- The periodic order `…ABAB…` (`A` at even blocks). -/
def omegaPer (n : ℤ) : Bool := decide (n % 2 = 1)

lemma omegaPer_pair (k : ℤ) : omegaPer (2 * k + 1) = !omegaPer (2 * k) := by
  simp only [omegaPer, show (2 * k + 1) % 2 = 1 by omega, show (2 * k) % 2 = 0 by omega]; decide

lemma omegaPer_even (k : ℤ) : omegaPer (2 * k) = false := by
  simp only [omegaPer, show (2 * k) % 2 = 0 by omega]; decide

/-- **The periodic Σ7 laminate is hyperuniform.** -/
theorem periodic_hyperuniform : IsHyperuniformDeterministic (Sigma7Packing omegaPer) :=
  hyperuniform_of_vertHyp omegaPer lamPair lamPair_nonneg
    (vertHyp_of_pairs omegaPer omegaPer_pair (Fw false) (fun _ => 0) 0
      (fun k => by rw [omegaPer_even]; ring) (fun _ => by simp)).toVertHyp

/-! ### Thue–Morse laminate -/

/-- Thue–Morse sequence `t(n)` = parity of the binary digit sum. -/
def tm : ℕ → Bool
  | 0 => false
  | n + 1 => if (n + 1) % 2 = 0 then tm ((n + 1) / 2) else !tm ((n + 1) / 2)
decreasing_by all_goals omega

lemma tm_even (k : ℕ) : tm (2 * k) = tm k := by
  rcases k with _ | k
  · simp [tm]
  · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, tm]
    simp only [show (2 * k + 1 + 1) % 2 = 0 by omega, ↓reduceIte, show (2 * k + 1 + 1) / 2 = k + 1 by omega]

lemma tm_odd (k : ℕ) : tm (2 * k + 1) = !tm k := by
  rw [tm]
  simp only [show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
    show (2 * k + 1) / 2 = k by omega]

/-- Two-sided Thue–Morse order: `t(n)` for `n ≥ 0` and `t(-n-1)` for `n < 0` (the `σ²`-fixed point
`a.a` of `a ↦ ab, b ↦ ba`). -/
def omegaTM (n : ℤ) : Bool := if 0 ≤ n then tm n.toNat else tm (-n - 1).toNat

lemma omegaTM_pair (k : ℤ) : omegaTM (2 * k + 1) = !omegaTM (2 * k) := by
  unfold omegaTM
  rcases le_or_gt 0 k with hk | hk
  · rw [if_pos (by omega), if_pos (by omega), show (2 * k + 1).toNat = 2 * k.toNat + 1 by omega,
      show (2 * k).toNat = 2 * k.toNat by omega]
    simp only [tm_odd, tm_even]
  · rw [if_neg (by omega), if_neg (by omega), show (-(2 * k + 1) - 1).toNat = 2 * (-k - 1).toNat by omega,
      show (-(2 * k) - 1).toNat = 2 * (-k - 1).toNat + 1 by omega]
    simp only [tm_odd, tm_even, Bool.not_not]

/-- The coarse sequence `v(k) = ω(2k)` is itself pair-balanced. -/
lemma omegaTM_coarse_pair (j : ℤ) : omegaTM (2 * (2 * j + 1)) = !omegaTM (2 * (2 * j)) := by
  unfold omegaTM
  rcases le_or_gt 0 j with hj | hj
  · rw [if_pos (by omega), if_pos (by omega), show (2 * (2 * j + 1)).toNat = 2 * (2 * j.toNat + 1) by omega,
      show (2 * (2 * j)).toNat = 2 * (2 * j.toNat) by omega]
    simp only [tm_odd, tm_even]
  · rw [if_neg (by omega), if_neg (by omega),
      show (-(2 * (2 * j + 1)) - 1).toNat = 2 * (2 * (-j - 1).toNat) + 1 by omega,
      show (-(2 * (2 * j)) - 1).toNat = 2 * (2 * (-j - 1).toNat + 1) + 1 by omega]
    simp only [tm_odd, tm_even, Bool.not_not]

/-- **The Thue–Morse Σ7 laminate is hyperuniform.** -/
theorem thueMorse_hyperuniform : IsHyperuniformDeterministic (Sigma7Packing omegaTM) := by
  classical
  set c : ℝ := (Fw false + Fw true) / 2
  let Ψ : ℤ → ℝ := fun k => if k % 2 = 0 then 0 else Fw (omegaTM (2 * (k - 1))) - c
  have hΨ : ∀ k, Ψ (k + 1) = Ψ k + (Fw (omegaTM (2 * k)) - c) := by
    intro k
    rcases int_even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · simp only [Ψ, show (2 * j + 1) % 2 = 1 by omega, show (2 * j) % 2 = 0 by omega, ↓reduceIte,
        one_ne_zero,  zero_add, show 2 * j + 1 - 1 = 2 * j by ring]
    · simp only [Ψ, show (2 * j + 1 + 1) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, ↓reduceIte,
        one_ne_zero,  show 2 * j + 1 - 1 = 2 * j by ring,
        omegaTM_coarse_pair]
      have : Fw (omegaTM (2 * (2 * j))) + Fw (!omegaTM (2 * (2 * j))) = 2 * c := by
        simp only [c]; cases omegaTM (2 * (2 * j)) <;> simp <;> ring
      linarith
  have hΨb : ∀ k, |Ψ k| ≤ |Fw false - c| + |Fw true - c| := by
    intro k
    simp only [Ψ]
    split_ifs
    · simp only [abs_zero]; positivity
    · cases omegaTM (2 * (k - 1))
      · linarith [abs_nonneg (Fw true - c)]
      · linarith [abs_nonneg (Fw false - c)]
  exact hyperuniform_of_vertHyp omegaTM lamPair lamPair_nonneg
    (vertHyp_of_pairs omegaTM omegaTM_pair c Ψ _ hΨ hΨb).toVertHyp

end

end TorquatoStillinger
