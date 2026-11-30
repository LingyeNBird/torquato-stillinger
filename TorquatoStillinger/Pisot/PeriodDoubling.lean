module

public import TorquatoStillinger.Pisot.Periodic

@[expose] public section


/-!
# The period-doubling order (`a ↦ ab, b ↦ aa`, `λ₂ = -1`): combinatorics

`pdB m` is `true` (letter `b`) iff `m ≠ 0` and the 2-adic valuation of `m` is odd; the slab order is
`ωPD n = pdB (n + 1)`, the two-sided Toeplitz (period-doubling) sequence.

* `pdB_shift`: `pdB (m + 2^K t) = pdB m` whenever `2^K ∤ m`;
* `pdB_pow_mul_odd`: `pdB (2^K u) = (K odd)` for odd `u`, so the special pair
  `m* = 2^K (4j+1)` and `m* + 2^K = 2^{K+1}(2j+1)` carry opposite letters;
* `bcnt_disc`: on windows of length `ℓ ≤ 2^k` the number of `b`'s is `ℓ/3 ± ((4/3)k + 1)`.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

/-- Letter `b` at `m` iff `v₂(m)` is odd (and `m ≠ 0`). -/
def pdB (m : ℤ) : Bool :=
  if m = 0 then false else if m % 2 = 1 then false else !pdB (m / 2)
termination_by m.natAbs
decreasing_by omega

lemma pdB_zero : pdB 0 = false := by rw [pdB]; simp

lemma pdB_odd (m : ℤ) (h : m % 2 = 1) : pdB m = false := by
  rw [pdB]; split_ifs <;> simp_all

lemma pdB_two_mul (u : ℤ) (hu : u ≠ 0) : pdB (2 * u) = !pdB u := by
  rw [pdB, if_neg (by omega), if_neg (by omega), show 2 * u / 2 = u by omega]

lemma pdB_shift : ∀ (K : ℕ) (m t : ℤ), ¬ (2 ^ K : ℤ) ∣ m → pdB (m + 2 ^ K * t) = pdB m := by
  intro K
  induction K with
  | zero => intro m t h; exact absurd (by simp) h
  | succ K ih =>
    intro m t h
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · obtain ⟨u, rfl⟩ : ∃ u, m = 2 * u := ⟨m / 2, by omega⟩
      have hu : ¬ (2 ^ K : ℤ) ∣ u := by
        intro hd; apply h; rw [pow_succ]; exact mul_comm (2 : ℤ) _ ▸ mul_dvd_mul_left 2 hd |>.trans (by simp)
      have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
      have hv0 : u + 2 ^ K * t ≠ 0 := by
        intro hz; apply hu; exact ⟨-t, by linarith⟩
      rw [show 2 * u + 2 ^ (K + 1) * t = 2 * (u + 2 ^ K * t) by ring, pdB_two_mul _ hv0,
        pdB_two_mul _ hu0, ih u t hu]
    · rw [pdB_odd m hm, pdB_odd]
      have : (2 : ℤ) ∣ 2 ^ (K + 1) * t := ⟨2 ^ K * t, by ring⟩
      omega

lemma pdB_pow_mul_odd (K : ℕ) (u : ℤ) (hu : u % 2 = 1) : pdB (2 ^ K * u) = decide (K % 2 = 1) := by
  induction K with
  | zero => simp [pdB_odd u hu]
  | succ K ih =>
    have hne : (2 : ℤ) ^ K * u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
    rw [show (2 : ℤ) ^ (K + 1) * u = 2 * (2 ^ K * u) by ring, pdB_two_mul _ hne, ih]
    by_cases h : K % 2 = 1
    · simp [h, show (K + 1) % 2 = 0 by omega]
    · simp [h, show (K + 1) % 2 = 1 by omega]

/-- The special pair carries opposite letters. -/
lemma pdB_special_pair (K : ℕ) (j : ℤ) :
    pdB (2 ^ K * (4 * j + 1) + 2 ^ K) = !pdB (2 ^ K * (4 * j + 1)) := by
  rw [pdB_pow_mul_odd K _ (by omega),
    show (2 : ℤ) ^ K * (4 * j + 1) + 2 ^ K = 2 ^ (K + 1) * (2 * j + 1) by ring,
    pdB_pow_mul_odd (K + 1) _ (by omega)]
  by_cases h : K % 2 = 1
  · simp [h, show (K + 1) % 2 = 0 by omega]
  · simp [h, show (K + 1) % 2 = 1 by omega]

/-- The two-sided period-doubling slab order. -/
def ωPD (n : ℤ) : Bool := pdB (n + 1)

/-! ### Discrepancy of the letter count -/

/-- Number of `b`'s in `[m₀, m₀ + ℓ)`. -/
def bcnt (m0 : ℤ) (ℓ : ℕ) : ℝ := ∑ i ∈ range ℓ, (if pdB (m0 + i) then (1 : ℝ) else 0)

/-- Even/odd split of a window sum. -/
lemma sum_split_parity (f : ℤ → ℝ) (m0 : ℤ) (ℓ : ℕ) :
    ∑ i ∈ range ℓ, f (m0 + i) =
      ∑ j ∈ range ((ℓ + 1) / 2), f (m0 + 2 * j) + ∑ j ∈ range (ℓ / 2), f (m0 + 1 + 2 * j) := by
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    rcases ℓ with _ | _ | ℓ
    · simp
    · simp
    · rw [sum_range_succ, sum_range_succ, ih ℓ (by omega),
        show (ℓ + 2 + 1) / 2 = (ℓ + 1) / 2 + 1 by omega, show (ℓ + 2) / 2 = ℓ / 2 + 1 by omega,
        sum_range_succ, sum_range_succ]
      rcases Nat.even_or_odd ℓ with ⟨r, hr⟩ | ⟨r, hr⟩
      · subst hr
        rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega]
        have k1 : f (m0 + ((r + r : ℕ) : ℤ)) = f (m0 + 2 * ((r : ℕ) : ℤ)) := by congr 1; push_cast; ring
        have k2 : f (m0 + ((r + r + 1 : ℕ) : ℤ)) = f (m0 + 1 + 2 * ((r : ℕ) : ℤ)) := by congr 1; push_cast; ring
        rw [k1, k2]; try ring
      · subst hr
        rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega,
          sum_range_succ]
        have k1 : f (m0 + ((2 * r + 1 : ℕ) : ℤ)) = f (m0 + 1 + 2 * ((r : ℕ) : ℤ)) := by congr 1; push_cast; ring
        have k2 : f (m0 + ((2 * r + 1 + 1 : ℕ) : ℤ)) = f (m0 + 2 * ((r + 1 : ℕ) : ℤ)) := by
          rw [show m0 + ((2 * r + 1 + 1 : ℕ) : ℤ) = m0 + 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring]
        rw [k1, k2]; try ring

/-- Halving step: the `b`'s on even positions are the `a`'s of the halved window (up to the hole). -/
lemma bcnt_even_part (u0 : ℤ) (n : ℕ) :
    |∑ j ∈ range n, (if pdB (2 * u0 + 2 * j) then (1 : ℝ) else 0) - (n - bcnt u0 n)| ≤ 1 := by
  unfold bcnt
  rw [show (n : ℝ) - ∑ i ∈ range n, (if pdB (u0 + i) then (1 : ℝ) else 0) =
      ∑ j ∈ range n, (if pdB (u0 + j) then (0 : ℝ) else 1) by
    rw [show (n : ℝ) = ∑ _j ∈ range n, (1 : ℝ) by simp, ← sum_sub_distrib]
    apply sum_congr rfl; intro j _; split_ifs <;> ring]
  rw [← sum_sub_distrib]
  -- the summands agree except possibly at the hole `u0 + j = 0`
  have hterm : ∀ j : ℕ, (if pdB (2 * u0 + 2 * j) then (1 : ℝ) else 0) - (if pdB (u0 + j) then 0 else 1) =
      if u0 + j = 0 then -1 else 0 := by
    intro j
    by_cases h : u0 + (j : ℤ) = 0
    · rw [if_pos h, show 2 * u0 + 2 * (j : ℤ) = 0 by omega, show u0 + (j : ℤ) = 0 from h, pdB_zero]; simp
    · rw [if_neg h, show 2 * u0 + 2 * (j : ℤ) = 2 * (u0 + j) by ring, pdB_two_mul _ h]
      cases pdB (u0 + j) <;> simp
  simp_rw [hterm]
  -- at most one `j` hits the hole
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, abs_mul, abs_neg, abs_one, mul_one]
  have : ((range n).filter (fun j : ℕ => u0 + (j : ℤ) = 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [mem_filter] at ha hb
    omega
  rw [Nat.abs_cast]; exact_mod_cast this

/-- **Discrepancy bound.** -/
theorem bcnt_disc (k : ℕ) : ∀ (ℓ : ℕ), ℓ ≤ 2 ^ k → ∀ m0 : ℤ, |bcnt m0 ℓ - ℓ / 3| ≤ 4 / 3 * k + 1 := by
  induction k with
  | zero =>
    intro ℓ hℓ m0
    simp only [pow_zero] at hℓ
    interval_cases ℓ
    · simp [bcnt]
    · simp only [bcnt, range_one, sum_singleton, Nat.cast_one]
      split_ifs <;> norm_num [abs_le]
  | succ k ih =>
    intro ℓ hℓ m0
    have hsplit := sum_split_parity (fun m => if pdB m then (1 : ℝ) else 0) m0 ℓ
    unfold bcnt at *
    rw [hsplit]
    rcases Int.emod_two_eq_zero_or_one m0 with hm | hm
    · -- `m₀ = 2 u₀`: evens are the first family, odds contribute `0`
      obtain ⟨u0, rfl⟩ : ∃ u0, m0 = 2 * u0 := ⟨m0 / 2, by omega⟩
      have hodd : ∑ j ∈ range (ℓ / 2), (if pdB (2 * u0 + 1 + 2 * j) then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero (fun j _ => by rw [pdB_odd _ (by omega)]; simp)
      rw [hodd, add_zero]
      set ne := (ℓ + 1) / 2
      have hne : ne ≤ 2 ^ k := by simp only [ne]; rw [pow_succ] at hℓ; omega
      have h1 := bcnt_even_part u0 ne
      have h2 := ih ne hne u0
      have h3 : |(ne : ℝ) * 2 - ℓ| ≤ 1 := by
        rw [abs_le]; constructor
        · have : ℓ ≤ 2 * ne := by simp only [ne]; omega
          have : (ℓ : ℝ) ≤ 2 * ne := by exact_mod_cast this
          linarith
        · have : 2 * ne ≤ ℓ + 1 := by simp only [ne]; omega
          have : (2 * ne : ℝ) ≤ ℓ + 1 := by exact_mod_cast this
          linarith
      unfold bcnt at h1
      rw [abs_le] at h1 h2 h3 ⊢
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · -- `m₀ = 2 u₀ + 1`: odds are the first family
      obtain ⟨u0, rfl⟩ : ∃ u0, m0 = 2 * u0 + 1 := ⟨m0 / 2, by omega⟩
      have hodd : ∑ j ∈ range ((ℓ + 1) / 2), (if pdB (2 * u0 + 1 + 2 * j) then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero (fun j _ => by rw [pdB_odd _ (by omega)]; simp)
      rw [hodd, zero_add]
      have hev : ∑ j ∈ range (ℓ / 2), (if pdB (2 * u0 + 1 + 1 + 2 * j) then (1 : ℝ) else 0) =
          ∑ j ∈ range (ℓ / 2), (if pdB (2 * (u0 + 1) + 2 * j) then (1 : ℝ) else 0) := by
        apply sum_congr rfl; intro j _; congr 2; ring
      rw [hev]
      set ne := ℓ / 2
      have hne : ne ≤ 2 ^ k := by simp only [ne]; rw [pow_succ] at hℓ; omega
      have h1 := bcnt_even_part (u0 + 1) ne
      have h2 := ih ne hne (u0 + 1)
      have h3 : |(ne : ℝ) * 2 - ℓ| ≤ 1 := by
        rw [abs_le]; constructor
        · have : ℓ ≤ 2 * ne + 1 := by simp only [ne]; omega
          have : (ℓ : ℝ) ≤ 2 * ne + 1 := by exact_mod_cast this
          linarith
        · have : 2 * ne ≤ ℓ := by simp only [ne]; omega
          have : (2 * ne : ℝ) ≤ ℓ := by exact_mod_cast this
          linarith
      unfold bcnt at h1
      rw [abs_le] at h1 h2 h3 ⊢
      push_cast
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end

end TorquatoStillinger
