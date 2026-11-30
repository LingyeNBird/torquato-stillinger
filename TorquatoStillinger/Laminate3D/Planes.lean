module

public import TorquatoStillinger.Laminate3D.Vertical
public import TorquatoStillinger.Pisot.PisotRate

@[expose] public section


/-!
# In-plane structure: the periodic Σ7 laminate `P₂ = Sigma7Packing omegaPer`

* `mu2 ρ = λ_pair ∫ chordLen ρ = κ₂ ρ²` with `κ₂ = λ_pair π / L` (`mu2_eq`);
* on a box, the disk count is the card of a filter of a fixed finite site set, hence monotone in
  the radius (`count2_eq_card`);
* **uniform per-plane bound** (`plane_bound`): for `0 ≤ ρ ≤ R`, `R ≥ R₀`, `M ≥ R + L`,
  `boxSpatialVar P₂ M ρ (mu2 ρ) ≤ C R^{3/2} + C'`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory intervalIntegral Set Finset

abbrev omP : ℤ → Bool := omegaPer

def mu2 (ρ : ℝ) : ℝ := lamPair * ∫ t in (-ρ)..ρ, chordLen ρ t

def kap2 : ℝ := lamPair * Real.pi / L

lemma kap2_pos : 0 < kap2 := by
  unfold kap2 lamPair; have := hA_pos; have := hB_pos; have := L_pos; positivity

lemma integral_chordLen (ρ : ℝ) (hρ : 0 ≤ ρ) : ∫ t in (-ρ)..ρ, chordLen ρ t = Real.pi * ρ ^ 2 / L := by
  have hL := L_pos
  rcases eq_or_lt_of_le hρ with h0 | hpos
  · subst h0; simp
  have e : ∀ t, chordLen ρ t = (2 / L) * Real.sqrt (max (ρ ^ 2 - t ^ 2) 0) := fun t => rfl
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  -- substitute `t = ρ x`
  have hsub : ∫ t in (-ρ)..ρ, Real.sqrt (max (ρ ^ 2 - t ^ 2) 0) =
      ρ ^ 2 * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_mul_left (fun t => Real.sqrt (max (ρ ^ 2 - t ^ 2) 0))
      (show ρ ≠ 0 from hpos.ne') (a := -1) (b := 1)
    simp only [mul_neg, mul_one, smul_eq_mul] at this
    have h1 : ∫ t in (-ρ)..ρ, Real.sqrt (max (ρ ^ 2 - t ^ 2) 0) =
        ρ * ∫ x in (-1 : ℝ)..1, Real.sqrt (max (ρ ^ 2 - (ρ * x) ^ 2) 0) := by
      rw [this]; field_simp
    have h2 : ∫ x in (-1 : ℝ)..1, Real.sqrt (max (ρ ^ 2 - (ρ * x) ^ 2) 0) =
        ρ * ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply integral_congr; intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      simp only
      rw [max_eq_left (by nlinarith), show ρ ^ 2 - (ρ * x) ^ 2 = ρ ^ 2 * (1 - x ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]
    rw [h1, h2]; ring
  rw [hsub, integral_sqrt_one_sub_sq]
  field_simp

lemma mu2_eq (ρ : ℝ) (hρ : 0 ≤ ρ) : mu2 ρ = kap2 * ρ ^ 2 := by
  unfold mu2 kap2; rw [integral_chordLen ρ hρ]; ring

/-! ### Disk counts as filtered cards -/

lemma count2_eq_card (M R : ℝ) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    ∃ B : ℕ, ∀ x : Vec2, |x.1| ≤ M → |x.2| ≤ M → ∀ ρ, 0 ≤ ρ → ρ ≤ R →
      ballCount (Sigma7Packing omP) x ρ =
        ((siteBox omP B).filter (fun i => distSq (sitePos omP i) x ≤ ρ ^ 2)).card := by
  obtain ⟨B, hB, _⟩ := uniform_box_bound omP M R hM hR
  refine ⟨B, fun x hx1 hx2 ρ hρ hρR => ?_⟩
  classical
  have hset : ballSet (Sigma7Packing omP) x ρ =
      sitePos omP '' ((siteBox omP B).filter (fun i => distSq (sitePos omP i) x ≤ ρ ^ 2) : Set (Site omP)) := by
    ext p
    simp only [ballSet, Sigma7Packing, closedDisk, Set.mem_inter_iff, Set.mem_range,
      Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_siteBox]
    constructor
    · rintro ⟨⟨i, rfl⟩, hd⟩
      exact ⟨i, ⟨hB x hx1 hx2 i (le_trans hd (by nlinarith)), hd⟩, rfl⟩
    · rintro ⟨i, ⟨_, hd⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, hd⟩
  unfold ballCount
  rw [hset, Set.ncard_image_of_injective _ (sitePos_injective omP), Set.ncard_coe_finset]

/-! ### Uniform per-plane variance bound -/

lemma sq_sub_le_two (a b : ℝ) : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]

set_option maxHeartbeats 2000000 in
theorem plane_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ R0 : ℝ, 1 ≤ R0 ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R ≥ R0, ∀ ρ, 0 ≤ ρ → ρ ≤ R →
      ∀ M ≥ R + L, boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤ C * (R * Real.sqrt R) + C' := by
  obtain ⟨C, hC, R0, hR01, hv⟩ := periodic_variance_explicit
  set C' := 4 * (C * (R0 * Real.sqrt R0)) + 6 * mu2 R0 ^ 2
  have hmu0 : 0 ≤ mu2 R0 := by rw [mu2_eq R0 (by linarith)]; have := kap2_pos; positivity
  refine ⟨C, hC, R0, hR01, C', by positivity, fun R hR ρ hρ hρR M hM => ?_⟩
  have hL := L_pos
  have hR0 : 0 ≤ R := by linarith
  have hM0 : 0 < M := by linarith
  have hsqrt : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a * Real.sqrt a ≤ b * Real.sqrt b := fun a b ha hab =>
    mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _) (by linarith)
  rcases le_total R0 ρ with hbig | hsmall
  · -- large radius: the explicit rate
    have h := hv ρ hbig M (by linarith)
    unfold mu2
    have := hsqrt ρ R hρ hρR
    have : 0 ≤ C' := by positivity
    nlinarith
  · -- small radius: compare with radius `R0`
    have h0 := hv R0 le_rfl M (by linarith)
    obtain ⟨B, hB⟩ := count2_eq_card M (max R R0) hM0.le (le_trans hR0 (le_max_left _ _))
    have hmono : ∀ x ∈ sqBox M, (ballCount (Sigma7Packing omP) x ρ : ℝ) ≤ ballCount (Sigma7Packing omP) x R0 := by
      intro x hx
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
      rw [hB x (abs_le.mpr ⟨h1, h2⟩) (abs_le.mpr ⟨h3, h4⟩) ρ hρ (le_trans hρR (le_max_left _ _)),
        hB x (abs_le.mpr ⟨h1, h2⟩) (abs_le.mpr ⟨h3, h4⟩) R0 (by linarith) (le_max_right _ _)]
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun i _ hi => le_trans hi
        (by nlinarith)))
    have hmu : mu2 ρ ≤ mu2 R0 := by
      rw [mu2_eq ρ hρ, mu2_eq R0 (by linarith)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) kap2_pos.le
    have hmuρ : 0 ≤ mu2 ρ := by rw [mu2_eq ρ hρ]; have := kap2_pos; positivity
    -- pointwise: `(N_ρ - μ_ρ)² ≤ 2 N_{R0}² + 2 μ_{R0}² ≤ 4 (N_{R0} - μ_{R0})² + 6 μ_{R0}²`
    have hpt : ∀ x ∈ sqBox M, ((ballCount (Sigma7Packing omP) x ρ : ℝ) - mu2 ρ) ^ 2 ≤
        4 * ((ballCount (Sigma7Packing omP) x R0 : ℝ) - mu2 R0) ^ 2 + 6 * mu2 R0 ^ 2 := by
      intro x hx
      have hN0 : (0 : ℝ) ≤ ballCount (Sigma7Packing omP) x ρ := Nat.cast_nonneg _
      have hN := hmono x hx
      have h1 : ((ballCount (Sigma7Packing omP) x ρ : ℝ) - mu2 ρ) ^ 2 ≤
          2 * (ballCount (Sigma7Packing omP) x R0 : ℝ) ^ 2 + 2 * mu2 R0 ^ 2 := by
        have := sq_sub_le_two (ballCount (Sigma7Packing omP) x ρ : ℝ) (mu2 ρ)
        nlinarith
      have h2 := sq_sub_le_two ((ballCount (Sigma7Packing omP) x R0 : ℝ) - mu2 R0) (-mu2 R0)
      nlinarith
    have hint1 := integrableOn_ballCount_sub_sq omP M ρ (mu2 ρ) hM0.le hρ
    have hint2 := integrableOn_ballCount_sub_sq omP M R0 (mu2 R0) hM0.le (by linarith)
    have eb : Set.Icc (-M) M ×ˢ Set.Icc (-M) M = sqBox M := rfl
    rw [eb] at hint1 hint2
    have hbox : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
    have hvol : (volume : Measure Vec2).real (sqBox M) = (2 * M) ^ 2 := sqBox_real_volume M hM0.le
    have hfin : volume (sqBox M) ≠ ⊤ := by
      unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    have hI : ∫ x in sqBox M, ((ballCount (Sigma7Packing omP) x ρ : ℝ) - mu2 ρ) ^ 2 ≤
        ∫ x in sqBox M, (4 * ((ballCount (Sigma7Packing omP) x R0 : ℝ) - mu2 R0) ^ 2 + 6 * mu2 R0 ^ 2) :=
      setIntegral_mono_on hint1 ((hint2.const_mul 4).add (integrableOn_const hfin)) hbox hpt
    rw [integral_add (hint2.const_mul 4) (integrableOn_const hfin), MeasureTheory.integral_const_mul,
      setIntegral_const, hvol, smul_eq_mul] at hI
    unfold boxSpatialVar at h0 ⊢
    have e : Set.Icc (-M) M ×ˢ Set.Icc (-M) M = sqBox M := rfl
    rw [e] at h0 ⊢
    have hM2 : 0 < (2 * M) ^ 2 := by positivity
    have hsq0 : 0 ≤ C * (R * Real.sqrt R) := by positivity
    have hR0R : R0 * Real.sqrt R0 ≤ R * Real.sqrt R := hsqrt R0 R (by linarith) hR
    set Iρ := ∫ x in sqBox M, ((ballCount (Sigma7Packing omP) x ρ : ℝ) - mu2 ρ) ^ 2
    set I0 := ∫ x in sqBox M, ((ballCount (Sigma7Packing omP) x R0 : ℝ) - mu2 R0) ^ 2
    have hI' : Iρ ≤ 4 * I0 + (2 * M) ^ 2 * (6 * mu2 R0 ^ 2) := hI
    have h0' : 1 / (2 * M) ^ 2 * I0 ≤ C * (R0 * Real.sqrt R0) := h0
    have key : 1 / (2 * M) ^ 2 * Iρ ≤ 4 * (1 / (2 * M) ^ 2 * I0) + 6 * mu2 R0 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hI' (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 2)
      have e : 1 / (2 * M) ^ 2 * (4 * I0 + (2 * M) ^ 2 * (6 * mu2 R0 ^ 2)) =
          4 * (1 / (2 * M) ^ 2 * I0) + 6 * mu2 R0 ^ 2 := by field_simp
      linarith
    show 1 / (2 * M) ^ 2 * Iρ ≤ C * (R * Real.sqrt R) + C'
    have : 0 ≤ C * (R * Real.sqrt R) := by positivity
    simp only [C']
    nlinarith

end

end TorquatoStillinger
