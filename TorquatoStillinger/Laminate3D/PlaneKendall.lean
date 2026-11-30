module

public import TorquatoStillinger.Laminate3D.Planes
public import TorquatoStillinger.NonPisot.RowCount
public import TorquatoStillinger.Kendall.Box

@[expose] public section


/-!
# The periodic Σ7 plane is a crystal: Kendall's bound

`Sigma7Packing omegaPer = bs7 + Lℤ × (hA + hB)ℤ` with a 30-point basis, so Kendall's bound
gives `boxSpatialVar (Sigma7Packing omegaPer) M ρ (mu2 ρ) ≤ C ρ`.
-/

namespace TorquatoStillinger

noncomputable section

open MeasureTheory Set Finset

lemma omP_mod (n : ℤ) : omP (n % 2) = omP n := by
  simp only [omP, omegaPer]
  rw [Int.emod_emod_of_dvd n (by norm_num : (2 : ℤ) ∣ 2)]

lemma omP_add_two (n : ℤ) : omP (n + 2) = omP n := by
  rw [← omP_mod (n + 2), ← omP_mod n]; congr 1; omega

lemma bh_pair (n : ℤ) : blockHeight (omP n) + blockHeight (omP (n + 1)) = hA + hB := by
  simp only [omP, omegaPer]
  rcases Int.emod_two_eq_zero_or_one n with h | h
  · have h' : (n + 1) % 2 = 1 := by omega
    simp [h, h', hA, hB]
  · have h' : (n + 1) % 2 = 0 := by omega
    simp [h, h', hA, hB]; ring

lemma bb_add_two (n : ℤ) : blockBaseY omP (n + 2) = blockBaseY omP n + (hA + hB) := by
  rw [show n + 2 = (n + 1) + 1 by ring, blockBaseY_succ, blockBaseY_succ, ← bh_pair n]; ring

lemma bb_period (r q : ℤ) : blockBaseY omP (r + 2 * q) = blockBaseY omP r + q * (hA + hB) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show r + 2 * ((q : ℤ) + 1) = (r + 2 * q) + 2 by ring, bb_add_two, ih]; push_cast; ring
  | pred q ih =>
    have := bb_add_two (r + 2 * (-(q : ℤ) - 1))
    rw [show r + 2 * (-(q : ℤ) - 1) + 2 = r + 2 * -(q : ℤ) by ring, ih] at this
    push_cast at this ⊢; linarith

lemma rowX0_period (r q : ℤ) (d : Bool) (k : ℕ) :
    rowX0 omP (r + 2 * q) d k = rowX0 omP r d k := by
  have : omP (r + 2 * q) = omP r := by rw [← omP_mod, ← omP_mod r]; congr 1; omega
  unfold rowX0; rw [this]

lemma rowY_period (r q : ℤ) (d : Bool) (k : ℕ) :
    rowY omP (r + 2 * q) d k = rowY omP r d k + q * (hA + hB) := by
  have : omP (r + 2 * q) = omP r := by rw [← omP_mod, ← omP_mod r]; congr 1; omega
  unfold rowY; rw [this, bb_period]; split_ifs <;> ring

/-- Index set of the basis: block parity, slab, layer. -/
def idx7 : Finset (ℤ × Bool × ℕ) :=
  (({0, 1} : Finset ℤ) ×ˢ (Finset.univ : Finset Bool) ×ˢ Finset.range 9).filter
    (fun t => t.2.2 < blockH (omP t.1))

def bpt (t : ℤ × Bool × ℕ) : ℝ × ℝ := (rowX0 omP t.1 t.2.1 t.2.2, rowY omP t.1 t.2.1 t.2.2)

def bs7 : Finset (ℝ × ℝ) := idx7.image bpt

def T7 : ℝ := hA + hB

lemma T7_pos : 0 < T7 := by unfold T7; have := hA_pos; have := hB_pos; linarith

lemma mem_idx7 {t : ℤ × Bool × ℕ} : t ∈ idx7 ↔ (t.1 = 0 ∨ t.1 = 1) ∧ t.2.2 < blockH (omP t.1) := by
  unfold idx7
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_univ, Finset.mem_range, true_and]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_lt_of_le h2 (blockH_le_nine _)⟩, h2⟩

/-- Lattice points as sites. -/
lemma lat_eq_site (t : ℤ × Bool × ℕ) (ht : t ∈ idx7) (m₁ m₂ : ℤ) :
    (((bpt t).1 + m₁ * L, (bpt t).2 + m₂ * T7) : ℝ × ℝ) =
      sitePos omP ⟨t.1 + 2 * m₂, t.2.1, t.2.2, by
        rw [show omP (t.1 + 2 * m₂) = omP t.1 by rw [← omP_mod, ← omP_mod t.1]; congr 1; omega]
        exact (mem_idx7.mp ht).2, m₁⟩ := by
  rw [sitePos_row, rowX0_period, rowY_period]
  unfold bpt T7
  ext <;> simp only; ring

theorem sigma7_eq_lattice : Sigma7Packing omP = latticeSet bs7 L T7 := by
  ext p
  simp only [Sigma7Packing, latticeSet, Set.mem_range, Set.mem_ofPred_eq, bs7, Finset.mem_image]
  constructor
  · rintro ⟨⟨n, d, k, hk, m⟩, rfl⟩
    have hr : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq_zero_or_one n
    have ht : (n % 2, d, k) ∈ idx7 := mem_idx7.mpr ⟨hr, by rw [omP_mod]; exact hk⟩
    refine ⟨bpt (n % 2, d, k), ⟨_, ht, rfl⟩, m, n / 2, ?_⟩
    rw [lat_eq_site _ ht]
    have : n % 2 + 2 * (n / 2) = n := by omega
    congr 1
    simp only [this]
  · rintro ⟨b, ⟨t, ht, rfl⟩, m₁, m₂, rfl⟩
    exact ⟨_, (lat_eq_site t ht m₁ m₂).symm⟩

theorem sigma7_latInj : LatInj bs7 L T7 := by
  intro b hb b' hb' m₁ m₂ m₁' m₂' heq
  simp only [bs7, Finset.mem_image] at hb hb'
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨t', ht', rfl⟩ := hb'
  rw [lat_eq_site t ht, lat_eq_site t' ht'] at heq
  have hs := sitePos_injective omP heq
  simp only [Site.mk.injEq] at hs
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have r := (mem_idx7.mp ht).1
  have r' := (mem_idx7.mp ht').1
  have e1 : t.1 = t'.1 := by omega
  have e2 : m₂ = m₂' := by omega
  refine ⟨?_, h4, e2⟩
  have : t = t' := Prod.ext e1 (Prod.ext h2 h3)
  rw [this]

lemma idx7_card : idx7.card = 30 := by decide

lemma bs7_card : bs7.card = 30 := by
  unfold bs7
  rw [Finset.card_image_of_injOn, idx7_card]
  intro t ht t' ht' h
  have h0 : (((bpt t).1 + ((0 : ℤ) : ℝ) * L, (bpt t).2 + ((0 : ℤ) : ℝ) * T7) : ℝ × ℝ) =
      ((bpt t').1 + ((0 : ℤ) : ℝ) * L, (bpt t').2 + ((0 : ℤ) : ℝ) * T7) := by rw [h]
  rw [lat_eq_site t ht, lat_eq_site t' ht'] at h0
  have hs := sitePos_injective omP h0
  simp only [Site.mk.injEq] at hs
  obtain ⟨h1, h2, h3, _⟩ := hs
  exact Prod.ext (by omega) (Prod.ext h2 h3)

/-! ### Kendall's bound for the periodic plane -/

lemma mu2_crystal (ρ : ℝ) (hρ : 0 ≤ ρ) : mu2 ρ = ((30 : ℕ) : ℝ) * (Real.pi * ρ ^ 2) / (L * T7) := by
  rw [mu2_eq ρ hρ]
  unfold kap2 lamPair T7
  have := hA_pos; have := hB_pos; have := L_pos
  field_simp
  push_cast; ring

/-- **Linear variance of the periodic Σ7 laminate**: `σ²(ρ) ≤ C ρ` uniformly in large boxes. -/
theorem plane_kendall {ρ : ℝ} (hρ : 0 < ρ) {M : ℝ} (hM1 : L ≤ M) (hM2 : T7 ≤ M) :
    boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤ 4 * (kendallC 30 L T7 * ρ) := by
  have h := crystal_boxVar L_pos T7_pos hρ sigma7_latInj hM1 hM2
  rw [bs7_card] at h
  rw [sigma7_eq_lattice, mu2_crystal ρ hρ.le]
  exact h

/-- Comparison of a small radius with a reference radius `R0`. -/
lemma small_radius_cmp {ρ R0 M : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ ≤ R0) (hM0 : 0 < M) :
    boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤
      4 * boxSpatialVar (Sigma7Packing omP) M R0 (mu2 R0) + 6 * mu2 R0 ^ 2 := by
  have hR0 : 0 ≤ R0 := le_trans hρ hρR
  obtain ⟨B, hB⟩ := count2_eq_card M R0 hM0.le hR0
  have hmono : ∀ x ∈ sqBox M, (ballCount (Sigma7Packing omP) x ρ : ℝ) ≤ ballCount (Sigma7Packing omP) x R0 := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
    rw [hB x (abs_le.mpr ⟨h1, h2⟩) (abs_le.mpr ⟨h3, h4⟩) ρ hρ hρR,
      hB x (abs_le.mpr ⟨h1, h2⟩) (abs_le.mpr ⟨h3, h4⟩) R0 hR0 le_rfl]
    exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun i _ hi => le_trans hi
      (by nlinarith)))
  have hmu : mu2 ρ ≤ mu2 R0 := by
    rw [mu2_eq ρ hρ, mu2_eq R0 hR0]
    exact mul_le_mul_of_nonneg_left (by nlinarith) kap2_pos.le
  have hmuρ : 0 ≤ mu2 ρ := by rw [mu2_eq ρ hρ]; have := kap2_pos; positivity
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
  have hint2 := integrableOn_ballCount_sub_sq omP M R0 (mu2 R0) hM0.le hR0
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
  unfold boxSpatialVar
  rw [eb]
  have hM2 : 0 < (2 * M) ^ 2 := by positivity
  set Iρ := ∫ x in sqBox M, ((ballCount (Sigma7Packing omP) x ρ : ℝ) - mu2 ρ) ^ 2
  set I0 := ∫ x in sqBox M, ((ballCount (Sigma7Packing omP) x R0 : ℝ) - mu2 R0) ^ 2
  have := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 1 / (2 * M) ^ 2)
  have e : 1 / (2 * M) ^ 2 * (4 * I0 + (2 * M) ^ 2 * (6 * mu2 R0 ^ 2)) =
      4 * (1 / (2 * M) ^ 2 * I0) + 6 * mu2 R0 ^ 2 := by field_simp
  linarith

/-- **Linear per-plane bound** for all radii. -/
theorem plane_bound_lin :
    ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ρ, 0 ≤ ρ → ∀ M, L ≤ M → T7 ≤ M →
      boxSpatialVar (Sigma7Packing omP) M ρ (mu2 ρ) ≤ C * ρ + C' := by
  set C := 4 * kendallC 30 L T7 + 1
  have hk : 0 ≤ kendallC 30 L T7 := by
    unfold kendallC
    have := L_pos; have := T7_pos
    have : 0 ≤ ∑' n : Fin 2 → ℤ, ‖n‖ ^ (-3 : ℝ) := tsum_nonneg (fun n => by positivity)
    positivity
  refine ⟨C, by positivity, 4 * C + 6 * mu2 1 ^ 2, by positivity, fun ρ hρ M hM1 hM2 => ?_⟩
  have hM0 : 0 < M := lt_of_lt_of_le L_pos hM1
  rcases le_or_gt 1 ρ with hbig | hsmall
  · have := plane_kendall (by linarith : 0 < ρ) hM1 hM2
    have : 0 ≤ 4 * C + 6 * mu2 1 ^ 2 := by positivity
    nlinarith
  · have h1 := small_radius_cmp hρ hsmall.le hM0
    have h2 := plane_kendall one_pos hM1 hM2
    have : 0 ≤ C * ρ := by positivity
    nlinarith

end

end TorquatoStillinger
