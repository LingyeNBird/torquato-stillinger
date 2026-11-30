module

public import TorquatoStillinger.Pisot.VarUpper
public import TorquatoStillinger.Pisot.Instances

@[expose] public section


/-!
# Pisot side with an explicit rate: `σ²(R) = O(R^{3/2})`

If the `W`-windows of `VertHyp` are uniformly bounded (`VertHypQ`), the explicit estimate
`vertical_packing` with `τ = 1/(2 R^{1/4})` and `ℓ₀ = ⌈√R⌉` gives `|A(y)| ≤ C R^{3/4}` uniformly.
With the horizontal bound `O(R^{3/2})` this yields `σ²(R) ≤ C R^{3/2}`.
Instances: the periodic `ABAB…` and Thue–Morse laminates.
-/

namespace TorquatoStillinger

noncomputable section

open Finset

set_option maxHeartbeats 4000000 in
/-- **Vertical part with rate `R^{3/4}`.** Here `q = R^{1/4}`. -/
theorem vertical_rate (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (H : VertHypQ ω lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ R ≥ R0, ∀ (y : ℝ) (a : ℤ) (K : ℕ),
      blockBaseY ω a ≤ y - R → y + R ≤ blockBaseY ω (a + K) →
      |∑ i ∈ range K, epsBlk ω lam R y (a + i)| ≤ C * Real.sqrt (Real.sqrt R) ^ 3 := by
  have hL := L_pos; have hAp := hA_pos; have hBp := hB_pos
  have hBs : 0 ≤ H.Bs := le_trans (abs_nonneg _) (H.hSb 0)
  have hB1 : 0 ≤ H.B1 := le_trans (abs_nonneg _) (H.hB1 0 0)
  have hhb := H.hbar_pos
  have hCw : 0 ≤ H.Cw := by have := H.hWq 0 0; simpa using this
  set g := 2 / L with hg
  have hg0 : 0 < g := by positivity
  set X1 := (18 + lam * hB) + H.Bs
  set X2 := (18 * hB + lam * hB ^ 2) + H.Bs * hB
  set CW := 18 * hB + lam * hB ^ 2 + H.Bs * hB + |H.Wbar|
  have hX1 : 0 ≤ X1 := by positivity
  have hX2 : 0 ≤ X2 := by positivity
  have hCW : 0 ≤ CW := by positivity
  set C := X1 * (2 * g) + X2 * (4 * g) + 6 * g * (2 * H.Cw / hA + 2 * CW) +
    |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, max 1 (max (16 * hB ^ 2) (4 * hB)), le_max_left _ _, ?_⟩
  intro R hR y a K ha hK
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR16 : 16 * hB ^ 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR4 : 4 * hB ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  have hR0 : 0 < R := by linarith
  set q := Real.sqrt (Real.sqrt R) with hq
  have hsR : Real.sqrt R = q ^ 2 := by rw [hq, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hRq : R = q ^ 4 := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, ← hsR, Real.sq_sqrt hR0.le]
  have hq1 : 1 ≤ q := by
    rw [hq, Real.one_le_sqrt, Real.one_le_sqrt]; exact hR1
  have hq0 : 0 < q := by linarith
  have hq3 : q ≤ q ^ 3 := by nlinarith
  have hq2 : 4 * hB ≤ q ^ 2 := by
    rw [← hsR]
    rw [show 4 * hB = Real.sqrt ((4 * hB) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set τ := 1 / (2 * q) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := by
    rw [hτ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hD : hB ≤ τ ^ 2 * R := by
    rw [hτ, hRq]
    have : (1 / (2 * q)) ^ 2 * q ^ 4 = q ^ 2 / 4 := by field_simp; ring
    rw [this]; linarith
  set ℓ0 := ⌈q ^ 2⌉₊
  set ε := H.Cw / q ^ 2
  have hε : 0 ≤ ε := by positivity
  have hℓ0 : ∀ (n0 : ℤ) (ℓ : ℕ), ℓ0 ≤ ℓ →
      |∑ i ∈ range ℓ, (mL lam (ω (n0 + i)) - H.S (n0 + i + 1) * blockHeight (ω (n0 + i)) - H.Wbar)| ≤
        ε * ℓ := by
    intro n0 ℓ hℓ
    refine le_trans (H.hWq n0 ℓ) ?_
    have : q ^ 2 ≤ (ℓ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hℓ)
    rw [show ε * ℓ = H.Cw * (ℓ / q ^ 2) by simp only [ε]; ring]
    have : 1 ≤ (ℓ : ℝ) / q ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have hℓ0q : (ℓ0 : ℝ) ≤ 2 * q ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ q ^ 2 by positivity)
    nlinarith
  refine le_trans (vertical_packing ω lam hlam H.toVertHyp ε hε ℓ0 hℓ0 τ R hτ0 hτ1 hR0 hD hR4 y a K ha hK) ?_
  -- arithmetic in `q`
  have hexp : X1 * (2 * (2 * g * τ * R)) + X2 * (2 * (g / τ)) +
      3 * (g / τ) * (ε * (2 * R / hA) + ℓ0 * CW) +
      |H.Wbar| * (2 * (2 * g * τ * R) + 2 * hB * (g / τ) + 3 * H.B1 * (g / τ)) / H.hbar =
      X1 * (2 * g) * q ^ 3 + X2 * (4 * g) * q + 6 * g * q * (2 * H.Cw * q ^ 2 / hA + ℓ0 * CW) +
      |H.Wbar| * (2 * g * q ^ 3 + 4 * hB * g * q + 6 * H.B1 * g * q) / H.hbar := by
    rw [hτ, hRq]; simp only [ε]; field_simp; ring
  have e0 : (18 + lam * hB + H.Bs) * (2 * (2 * (2 / L) * τ * R)) +
      (18 * hB + lam * hB ^ 2 + H.Bs * hB) * (2 * (2 / L / τ)) +
      3 * (2 / L / τ) * (ε * (2 * R / hA) + ↑ℓ0 * (18 * hB + lam * hB ^ 2 + H.Bs * hB + |H.Wbar|)) +
      |H.Wbar| * (2 * (2 * (2 / L) * τ * R) + 2 * hB * (2 / L / τ) + 3 * H.B1 * (2 / L / τ)) / H.hbar =
      X1 * (2 * (2 * g * τ * R)) + X2 * (2 * (g / τ)) +
      3 * (g / τ) * (ε * (2 * R / hA) + ℓ0 * CW) +
      |H.Wbar| * (2 * (2 * g * τ * R) + 2 * hB * (g / τ) + 3 * H.B1 * (g / τ)) / H.hbar := rfl
  rw [e0, hexp]
  have a2 : X2 * (4 * g) * q ≤ X2 * (4 * g) * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
  have a3 : 6 * g * q * (2 * H.Cw * q ^ 2 / hA + ℓ0 * CW) ≤ 6 * g * (2 * H.Cw / hA + 2 * CW) * q ^ 3 := by
    have : (ℓ0 : ℝ) * CW ≤ 2 * q ^ 2 * CW := mul_le_mul_of_nonneg_right hℓ0q hCW
    have h6 : 0 ≤ 6 * g * q := by positivity
    calc _ ≤ 6 * g * q * (2 * H.Cw * q ^ 2 / hA + 2 * q ^ 2 * CW) :=
          mul_le_mul_of_nonneg_left (by linarith) h6
      _ = _ := by field_simp
  have a4 : |H.Wbar| * (2 * g * q ^ 3 + 4 * hB * g * q + 6 * H.B1 * g * q) / H.hbar ≤
      |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar * q ^ 3 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hhb.le
    have h1 : 4 * hB * g * q ≤ 4 * hB * g * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
    have h2 : 6 * H.B1 * g * q ≤ 6 * H.B1 * g * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
    have := abs_nonneg H.Wbar
    nlinarith
  have : C * q ^ 3 = X1 * (2 * g) * q ^ 3 + X2 * (4 * g) * q ^ 3 + 6 * g * (2 * H.Cw / hA + 2 * CW) * q ^ 3 +
      |H.Wbar| * (2 * g + 4 * hB * g + 6 * H.B1 * g) / H.hbar * q ^ 3 := by simp only [C]; ring
  rw [this]; linarith

/-- **Variance with rate**: `VertHypQ ⇒ σ²(R) ≤ C R^{3/2}`. -/
theorem var_rate_of_vertHypQ (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (H : VertHypQ ω lam) :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, ∀ R ≥ R0, ∃ M1 : ℝ, ∀ M ≥ M1,
      boxSpatialVar (Sigma7Packing ω) M R (lam * ∫ t in (-R)..R, chordLen R t) ≤ C * (R * Real.sqrt R) := by
  obtain ⟨C, hC, R0, hR01, hv⟩ := vertical_rate ω lam hlam H
  refine ⟨2 * C ^ 2 + 64000, by positivity, R0, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := le_trans hR01 hR
  obtain ⟨M1, hM1⟩ := var_upper_eps ω lam R hR1 (C * Real.sqrt (Real.sqrt R) ^ 3)
    (fun y a ha1 _ hcov => hv R hR y a (Kcov R) ha1 hcov)
  refine ⟨M1, fun M hM => le_trans (hM1 M hM) (le_of_eq ?_)⟩
  have hR0 : 0 ≤ R := by linarith
  have h6 : Real.sqrt (Real.sqrt R) ^ 6 = R * Real.sqrt R := by
    rw [show Real.sqrt (Real.sqrt R) ^ 6 = (Real.sqrt (Real.sqrt R) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), show Real.sqrt R ^ 3 = Real.sqrt R ^ 2 * Real.sqrt R by ring,
      Real.sq_sqrt hR0]
  rw [show 2 * (C * Real.sqrt (Real.sqrt R) ^ 3) ^ 2 = 2 * C ^ 2 * Real.sqrt (Real.sqrt R) ^ 6 by ring, h6]
  ring

/-- Explicit-box version of `var_rate_of_vertHypQ`: every box with `M ≥ R + L` works. -/
theorem var_rate_explicit (ω : ℤ → Bool) (lam : ℝ) (hlam : 0 ≤ lam) (H : VertHypQ ω lam) :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ R ≥ R0, ∀ M ≥ R + L,
      boxSpatialVar (Sigma7Packing ω) M R (lam * ∫ t in (-R)..R, chordLen R t) ≤ C * (R * Real.sqrt R) := by
  obtain ⟨C, hC, R0, hR01, hv⟩ := vertical_rate ω lam hlam H
  refine ⟨2 * C ^ 2 + 64000, by positivity, R0, hR01, fun R hR M hM => ?_⟩
  have hR1 : 1 ≤ R := le_trans hR01 hR
  refine le_trans (var_upper_eps' ω lam R hR1 (C * Real.sqrt (Real.sqrt R) ^ 3)
    (fun y a ha1 _ hcov => hv R hR y a (Kcov R) ha1 hcov) M hM) (le_of_eq ?_)
  have hR0 : 0 ≤ R := by linarith
  have h6 : Real.sqrt (Real.sqrt R) ^ 6 = R * Real.sqrt R := by
    rw [show Real.sqrt (Real.sqrt R) ^ 6 = (Real.sqrt (Real.sqrt R) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), show Real.sqrt R ^ 3 = Real.sqrt R ^ 2 * Real.sqrt R by ring,
      Real.sq_sqrt hR0]
  rw [show 2 * (C * Real.sqrt (Real.sqrt R) ^ 3) ^ 2 = 2 * C ^ 2 * Real.sqrt (Real.sqrt R) ^ 6 by ring, h6]
  ring

/-! ### Instances -/

/-- **Periodic `ABAB…` laminate: `σ²(R) = O(R^{3/2})`.** -/
theorem periodic_variance_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, ∀ R ≥ R0, ∃ M1 : ℝ, ∀ M ≥ M1,
      boxSpatialVar (Sigma7Packing omegaPer) M R (lamPair * ∫ t in (-R)..R, chordLen R t) ≤
        C * (R * Real.sqrt R) :=
  var_rate_of_vertHypQ omegaPer lamPair lamPair_nonneg
    (vertHyp_of_pairs omegaPer omegaPer_pair (Fw false) (fun _ => 0) 0
      (fun k => by rw [omegaPer_even]; ring) (fun _ => by simp))

/-- Explicit-box version for the periodic laminate. -/
theorem periodic_variance_explicit :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ R ≥ R0, ∀ M ≥ R + L,
      boxSpatialVar (Sigma7Packing omegaPer) M R (lamPair * ∫ t in (-R)..R, chordLen R t) ≤
        C * (R * Real.sqrt R) :=
  var_rate_explicit omegaPer lamPair lamPair_nonneg
    (vertHyp_of_pairs omegaPer omegaPer_pair (Fw false) (fun _ => 0) 0
      (fun k => by rw [omegaPer_even]; ring) (fun _ => by simp))

/-- **Thue–Morse laminate: `σ²(R) = O(R^{3/2})`.** -/
theorem thueMorse_variance_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, ∀ R ≥ R0, ∃ M1 : ℝ, ∀ M ≥ M1,
      boxSpatialVar (Sigma7Packing omegaTM) M R (lamPair * ∫ t in (-R)..R, chordLen R t) ≤
        C * (R * Real.sqrt R) := by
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
  exact var_rate_of_vertHypQ omegaTM lamPair lamPair_nonneg
    (vertHyp_of_pairs omegaTM omegaTM_pair c Ψ _ hΨ hΨb)

end

end TorquatoStillinger
