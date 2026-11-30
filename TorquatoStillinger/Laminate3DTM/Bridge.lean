import TorquatoStillinger.Laminate3DTM.Model
import TorquatoStillinger.Laminate3D.PlaneKendall
import TorquatoStillinger.Kendall.Horiz3

/-!
# From the 3D box variance to the torus bound (Thue–Morse laminate)

At a fixed height `y`, the in-plane error `ballCount3 - κ₂ Svert` is a planar crystal error
`hY(fract(u₁/L), fract(u₂/T₇))` (step H1); on the torus it coincides a.e. with the periodised
`Fsum` of `horiz3_torus` (step H2).
-/

namespace TorquatoStillinger.TM3

noncomputable section

open MeasureTheory Set Finset Function

/-! ### Truncation level for the planar crystal -/

def Bnd7 : ℝ := ∑ b ∈ bs7, (|b.1| + |b.2|)

def KTM (R : ℝ) : ℕ := ⌈(R + Bnd7) / L⌉₊ + ⌈(R + Bnd7) / T7⌉₊

lemma Bnd7_ge (b : ℝ × ℝ) (hb : b ∈ bs7) : |b.1| ≤ Bnd7 ∧ |b.2| ≤ Bnd7 := by
  have := Finset.single_le_sum (f := fun b : ℝ × ℝ => |b.1| + |b.2|) (fun b _ => by positivity) hb
  exact ⟨by unfold Bnd7; linarith [abs_nonneg b.2], by unfold Bnd7; linarith [abs_nonneg b.1]⟩

lemma KTM_spec {R : ℝ} (hR : 0 ≤ R) : ∀ b ∈ bs7, R + |b.1| ≤ KTM R * L ∧ R + |b.2| ≤ KTM R * T7 := by
  intro b hb
  have hL := L_pos; have hT := T7_pos
  obtain ⟨h1, h2⟩ := Bnd7_ge b hb
  have hB0 : 0 ≤ Bnd7 := le_trans (abs_nonneg _) h1
  constructor
  · have := Nat.le_ceil ((R + Bnd7) / L)
    rw [div_le_iff₀ hL] at this
    have : (⌈(R + Bnd7) / L⌉₊ : ℝ) ≤ KTM R := by
      unfold KTM; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(R + Bnd7) / T7⌉₊]
    nlinarith
  · have := Nat.le_ceil ((R + Bnd7) / T7)
    rw [div_le_iff₀ hT] at this
    have : (⌈(R + Bnd7) / T7⌉₊ : ℝ) ≤ KTM R := by
      unfold KTM; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(R + Bnd7) / L⌉₊]
    nlinarith

lemma KTM_cover {R : ℝ} (hR : 0 ≤ R) : ∀ b ∈ bs7, (-b.1 - KTM R * L ≤ -R ∧ R ≤ -b.1 + (KTM R + 1) * L) ∧
    (-b.2 - KTM R * T7 ≤ -R ∧ R ≤ -b.2 + (KTM R + 1) * T7) := by
  intro b hb
  obtain ⟨c1, c2⟩ := KTM_spec hR b hb
  have hL := L_pos; have hT := T7_pos
  have := neg_abs_le b.1; have := le_abs_self b.1
  have := neg_abs_le b.2; have := le_abs_self b.2
  refine ⟨⟨by linarith, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩

/-! ### H1: the in-plane error as a crystal error -/

/-- The planar crystal error at height `y`. -/
def hY (R y : ℝ) (B : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(B : ℤ)) B, (if (Y3 n - y) ^ 2 ≤ R ^ 2 then
    cKc bs7 L T7 (rhoN R y n) (KTM R) x₁ x₂ - ((30 : ℕ) : ℝ) * (Real.pi * rhoN R y n ^ 2) / (L * T7) else 0)

lemma rhoN_le {R y : ℝ} (hR : 0 ≤ R) (n : ℤ) : 0 ≤ rhoN R y n ∧ rhoN R y n ≤ R := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold rhoN
  calc Real.sqrt (R ^ 2 - (Y3 n - y) ^ 2) ≤ Real.sqrt (R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Y3 n - y)])
    _ = R := Real.sqrt_sq hR

lemma E_eq {M R y : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hy : |y| ≤ M) (B : ℕ) (hB : M + R ≤ B)
    (u : Vec2) (hu : u ∈ sqBox M) :
    (ballCount3 lam3D (y, u) R : ℝ) - kap2 * Svert R B y =
      hY R y B (Int.fract (u.1 / L)) (Int.fract (u.2 / T7)) := by
  classical
  rw [ballCount3_eq_planes M R hM hR B hB (y, u) ⟨abs_le.mp hy, hu⟩, ← mu2_sum_eq R y B hR,
    Finset.sum_filter, ← Finset.sum_sub_distrib]
  unfold hY
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only
  split_ifs with hn
  · obtain ⟨h0, hle⟩ := rhoN_le (y := y) hR n
    rw [sigma7_eq_lattice, ballCount_crystal L_pos T7_pos h0 sigma7_latInj
      (fun b hb => by obtain ⟨a1, a2⟩ := KTM_spec hR b hb; exact ⟨by linarith, by linarith⟩),
      mu2_crystal _ h0]
  · ring

/-- Uniform bound for `hY`. -/
def ChY (R : ℝ) (B : ℕ) : ℝ :=
  (2 * B + 1) * (Cb bs7 (KTM R) + ((30 : ℕ) : ℝ) * (Real.pi * R ^ 2) / (L * T7))

lemma hY_meas (R y : ℝ) (B : ℕ) : Measurable (uncurry (hY R y B)) := by
  show Measurable (fun p : ℝ × ℝ => hY R y B p.1 p.2)
  unfold hY
  refine Finset.measurable_sum _ (fun n _ => ?_)
  split_ifs
  · exact (cK_meas (bs := bs7) (T₁ := L) (T₂ := T7) (ρ := rhoN R y n) (K := KTM R)).sub_const _
  · exact measurable_const

lemma hY_abs {R : ℝ} (hR : 0 ≤ R) (y : ℝ) (B : ℕ) (x₁ x₂ : ℝ) : |hY R y B x₁ x₂| ≤ ChY R B := by
  unfold hY ChY
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |(if (Y3 n - y) ^ 2 ≤ R ^ 2 then
      cKc bs7 L T7 (rhoN R y n) (KTM R) x₁ x₂ - ((30 : ℕ) : ℝ) * (Real.pi * rhoN R y n ^ 2) / (L * T7) else 0)|
      ≤ Cb bs7 (KTM R) + ((30 : ℕ) : ℝ) * (Real.pi * R ^ 2) / (L * T7) := by
    intro n _
    have hL := L_pos; have hT := T7_pos; have hpi := Real.pi_pos
    have hc0 : 0 ≤ Cb bs7 (KTM R) := le_trans (abs_nonneg _) (cK_abs (bs := bs7) (T₁ := L) (T₂ := T7)
      (ρ := 0) (K := KTM R) 0 0)
    split_ifs
    · obtain ⟨h0, hle⟩ := rhoN_le (y := y) hR n
      have hm : ((30 : ℕ) : ℝ) * (Real.pi * rhoN R y n ^ 2) / (L * T7) ≤
          ((30 : ℕ) : ℝ) * (Real.pi * R ^ 2) / (L * T7) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) hpi.le
      have hm0 : 0 ≤ ((30 : ℕ) : ℝ) * (Real.pi * rhoN R y n ^ 2) / (L * T7) := by positivity
      have := cK_abs (bs := bs7) (T₁ := L) (T₂ := T7) (ρ := rhoN R y n) (K := KTM R) x₁ x₂
      calc _ ≤ |cKc bs7 L T7 (rhoN R y n) (KTM R) x₁ x₂| +
            |((30 : ℕ) : ℝ) * (Real.pi * rhoN R y n ^ 2) / (L * T7)| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg hm0]; linarith
    · rw [abs_zero]; positivity
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  rw [show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega]; push_cast; ring

/-- **H1.** -/
theorem H1 {M R y : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hy : |y| ≤ M) (hML : L ≤ M) (hMT : T7 ≤ M)
    (B : ℕ) (hB : M + R ≤ B) :
    ∫ u in sqBox M, ((ballCount3 lam3D (y, u) R : ℝ) - kap2 * Svert R B y) ^ 2 ≤
      (2 * M) ^ 2 * (4 * ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, hY R y B x₁ x₂ ^ 2) := by
  have hmeas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_congr_fun hmeas (fun u hu => by
    show ((ballCount3 lam3D (y, u) R : ℝ) - kap2 * Svert R B y) ^ 2 =
      (fun a b => hY R y B a b ^ 2) (Int.fract (u.1 / L)) (Int.fract (u.2 / T7))
    rw [E_eq hM.le hR hy B hB u hu])]
  have hm2 : Measurable (uncurry fun a b => hY R y B a b ^ 2) := by
    show Measurable (fun p : ℝ × ℝ => hY R y B p.1 p.2 ^ 2)
    exact (hY_meas R y B).pow_const 2
  have hb2 : ∀ a b, |hY R y B a b ^ 2| ≤ ChY R B ^ 2 := fun a b => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_abs hR y B a b) 2
  have h := box_le_cells (fun a b => hY R y B a b ^ 2) hm2 _ hb2 (fun a b => sq_nonneg _)
    L_pos T7_pos hML hMT
  have e : sqBox M = Icc (-M) M ×ˢ Icc (-M) M := rfl
  rw [e]
  have hM2 : 0 < (2 * M) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM2] at h
  linarith

end

end TorquatoStillinger.TM3
