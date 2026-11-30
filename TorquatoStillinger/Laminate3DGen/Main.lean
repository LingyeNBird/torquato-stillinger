module

public import TorquatoStillinger.Laminate3DGen.Bridge

@[expose] public section


/-!
# Hyperuniformity of 3D laminates is decided by the vertical part

For **any** separated stacking `S` of periodic Σ7 planes, the box variance satisfies
`boxVar3 ≤ 2 V² + C R²`, where `V` bounds the vertical part `κ₂ Svert - μ` (`boxVar3_le`).
Hence the laminate is hyperuniform as soon as the vertical part is `o(R^{3/2})`
(`isHyperuniform3_of_vertical`).
-/

namespace TorquatoStillinger.Gen3

noncomputable section

open MeasureTheory Set Finset Function

variable {S : Stack}

/-! ### Splitting at a fixed height -/

lemma slice_split {M R y μ : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hy : |y| ≤ M) (B : ℕ) :
    ∫ u in sqBox M, ((ballCount3 (lam3D S) (y, u) R : ℝ) - μ) ^ 2 ≤
      2 * (2 * M) ^ 2 * (kap2 * (Svert S) R B y - μ) ^ 2 +
        2 * ∫ u in sqBox M, ((ballCount3 (lam3D S) (y, u) R : ℝ) - kap2 * (Svert S) R B y) ^ 2 := by
  have hint1 := integrableOn_slice (S := S) M R μ y hM.le hR hy
  have hint2 := integrableOn_slice (S := S) M R (kap2 * (Svert S) R B y) y hM.le hR hy
  have hbox : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume (sqBox M) ≠ ⊤ := by
    unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hc : IntegrableOn (fun _ : Vec2 => 2 * (kap2 * (Svert S) R B y - μ) ^ 2) (sqBox M) :=
    integrableOn_const hfin
  have hmono := setIntegral_mono_on hint1 (hc.add (hint2.const_mul 2)) hbox
    (fun u _ => by
      show ((ballCount3 (lam3D S) (y, u) R : ℝ) - μ) ^ 2 ≤
        2 * (kap2 * (Svert S) R B y - μ) ^ 2 + 2 * ((ballCount3 (lam3D S) (y, u) R : ℝ) - kap2 * (Svert S) R B y) ^ 2
      nlinarith [sq_nonneg ((kap2 * (Svert S) R B y - μ) - ((ballCount3 (lam3D S) (y, u) R : ℝ) - kap2 * (Svert S) R B y))])
  simp only [Pi.add_apply] at hmono
  rw [integral_add hc (hint2.const_mul 2), setIntegral_const,
    sqBox_real_volume M hM.le, smul_eq_mul, MeasureTheory.integral_const_mul] at hmono
  linarith

lemma gTor_shift_le {R M P : ℝ} (hR : 0 ≤ R) (B : ℕ) (hP : 0 < P) (hMP : 2 * M ≤ P) (hM : 0 ≤ M) :
    ∫ y in (-M)..M, (gTor S) R B P (y / P + 1 / 2) ≤ P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y' := by
  have hgm : Measurable (fun y => (gTor S) R B P (y / P + 1 / 2)) :=
    (gTor_meas (S := S) R B P).comp (by fun_prop)
  have hgi : ∀ a b : ℝ, IntervalIntegrable (fun y => (gTor S) R B P (y / P + 1 / 2)) volume a b := fun a b =>
    bounded_interval_integrable hgm (CFt R B ^ 2) (fun y => by
      rw [abs_of_nonneg (gTor_bounds (S := S) hR B P _).1]; exact (gTor_bounds (S := S) hR B P _).2) a b
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) (c := -(P / 2)) (d := P / 2)
    (show -(P / 2) ≤ -M by linarith) (show -M ≤ M by linarith) (show M ≤ P / 2 by linarith)
    (Filter.Eventually.of_forall (fun y => (gTor_bounds (S := S) hR B P _).1)) (hgi _ _)
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_comp_div_add (fun y' => (gTor S) R B P y') hP.ne' (1 / 2), smul_eq_mul]
  congr 2 <;> field_simp <;> ring

/-! ### The main bound -/

/-- Constant of the horizontal part (per `R²`). -/
def K0 : ℝ := ((1 / Real.pi + 1 / (2 * Real.pi ^ 2 * c3 L T7)) / c3 L T7 ^ 2) ^ 2

lemma Cw3_le {R : ℝ} (hR : 1 ≤ R) : Cw3 R L T7 ≤ K0 * R ^ 2 := by
  unfold Cw3 K0
  have hc := c3_pos L_pos T7_pos
  have hpi := Real.pi_pos
  have h1 : R / Real.pi + 1 / (2 * Real.pi ^ 2 * c3 L T7) ≤ R * (1 / Real.pi + 1 / (2 * Real.pi ^ 2 * c3 L T7)) := by
    have : 1 / (2 * Real.pi ^ 2 * c3 L T7) ≤ R * (1 / (2 * Real.pi ^ 2 * c3 L T7)) := by
      have : 0 ≤ 1 / (2 * Real.pi ^ 2 * c3 L T7) := by positivity
      nlinarith
    rw [mul_add, mul_one_div]; linarith
  have h0 : 0 ≤ R / Real.pi + 1 / (2 * Real.pi ^ 2 * c3 L T7) := by positivity
  calc ((R / Real.pi + 1 / (2 * Real.pi ^ 2 * c3 L T7)) / c3 L T7 ^ 2) ^ 2
      ≤ ((R * (1 / Real.pi + 1 / (2 * Real.pi ^ 2 * c3 L T7))) / c3 L T7 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h1 (by positivity)) 2
    _ = _ := by ring

/-- The horizontal constant (per `R²`). -/
def Ch : ℝ := 768 * ((bs7.card : ℝ) * (L * T7)⁻¹) ^ 2 * K0 * ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ)

set_option maxHeartbeats 8000000 in
theorem boxVar3_le (S : Stack) {R M μ V : ℝ} (hR : 1 ≤ R) (hML : L ≤ M) (hMT : T7 ≤ M) (hMR : R + 10 ≤ M)
    (hV0 : 0 ≤ V) (hVb : ∀ y, |y| ≤ M → ∀ B : ℕ, M + R < B → |kap2 * Svert S R B y - μ| ≤ V) :
    boxVar3 (lam3D S) M R μ ≤ 2 * V ^ 2 + Ch * R ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hM : 0 < M := by linarith
  set B : ℕ := ⌈M + R⌉₊ + 2 with hBdef
  have hB1 : M + R < B := by
    have := Nat.le_ceil (M + R); simp only [hBdef]; push_cast; linarith
  have hB2 : 2 ≤ B := by simp only [hBdef]; omega
  have hBle : (B : ℝ) ≤ M + R + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M + R by linarith); simp only [hBdef]; push_cast; linarith
  have hhB : 0 < S.G := lt_of_lt_of_le one_pos S.G_ge_one
  set P : ℝ := 4 * (B * S.G + M + R + 1) with hPdef
  have hP : 0 < P := by positivity
  have hY3B : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |S.Y3 n| ≤ B * S.G := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    refine (S.abs_le n).trans (mul_le_mul_of_nonneg_right ?_ hhB.le)
    have h1 : ((-(B : ℤ) : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h2 : (n : ℝ) ≤ ((B : ℤ) : ℝ) := by exact_mod_cast hn.2
    push_cast at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hfar : ∀ y, |y| ≤ M → ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |y - S.Y3 n| + R < P := by
    intro y hy n hn
    have := hY3B n hn
    have : |y - S.Y3 n| ≤ |y| + |S.Y3 n| := abs_sub _ _
    simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B]
  -- Fubini
  have hint := integrableOn_ballCount3 (S := S) M R μ hM.le hR0
  unfold boxVar3
  unfold box3 at hint ⊢
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  have hinner : IntegrableOn (fun y => ∫ u in sqBox M, ((ballCount3 (lam3D S) (y, u) R : ℝ) - μ) ^ 2)
      (Set.Icc (-M) M) := by
    have h1 : Integrable (fun z : Vec3 => ((ballCount3 (lam3D S) z R : ℝ) - μ) ^ 2)
        (((volume : Measure ℝ).restrict (Set.Icc (-M) M)).prod ((volume : Measure Vec2).restrict (sqBox M))) := by
      rw [Measure.prod_restrict]; exact hint
    exact h1.integral_prod_left
  have hV : ∀ y, |y| ≤ M → (kap2 * (Svert S) R B y - μ) ^ 2 ≤ V ^ 2 := fun y hy => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVb y hy B hB1) 2
  -- pointwise in the height
  set ψ : ℝ → ℝ := fun y => 2 * (2 * M) ^ 2 * V ^ 2 + 8 * (2 * M) ^ 2 * (gTor S) R B P (y / P + 1 / 2)
  have hpt : ∀ y ∈ Set.Icc (-M) M, ∫ u in sqBox M, ((ballCount3 (lam3D S) (y, u) R : ℝ) - μ) ^ 2 ≤ ψ y := by
    intro y hy
    have hy' : |y| ≤ M := abs_le.mpr hy
    have s1 := slice_split (S := S) (μ := μ) hM hR0 hy' B
    have s2 := H1 (S := S) hM hR0 hy' hML hMT B hB1.le
    rw [H2 (S := S) hR0 B (hfar y hy')] at s2
    have := hV y hy'
    simp only [ψ]
    nlinarith [sq_nonneg M]
  have hψi : IntegrableOn ψ (Set.Icc (-M) M) := by
    have hgm : Measurable (fun y => (gTor S) R B P (y / P + 1 / 2)) := (gTor_meas (S := S) R B P).comp (by fun_prop)
    refine (integrableOn_const (by simp)).add ?_
    refine (Measure.integrableOn_of_bounded (M := CFt R B ^ 2) (by simp) hgm.aestronglyMeasurable
      (ae_of_all _ (fun y => ?_))).const_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg (gTor_bounds (S := S) hR0 B P _).1]; exact (gTor_bounds (S := S) hR0 B P _).2
  have hmono := setIntegral_mono_on hinner hψi measurableSet_Icc hpt
  -- evaluate the bound
  have hgI : ∫ y in Set.Icc (-M) M, (gTor S) R B P (y / P + 1 / 2) ≤ P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y' := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact gTor_shift_le (S := S) hR0 B hP (by simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B]) hM.le
  have hψ : ∫ y in Set.Icc (-M) M, ψ y ≤
      (2 * M) * (2 * (2 * M) ^ 2 * V ^ 2) + 8 * (2 * M) ^ 2 * (P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y') := by
    have hgm : Measurable (fun y => (gTor S) R B P (y / P + 1 / 2)) := (gTor_meas (S := S) R B P).comp (by fun_prop)
    have hgi : IntegrableOn (fun y => (gTor S) R B P (y / P + 1 / 2)) (Set.Icc (-M) M) :=
      Measure.integrableOn_of_bounded (M := CFt R B ^ 2) (by simp) hgm.aestronglyMeasurable
        (ae_of_all _ (fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gTor_bounds (S := S) hR0 B P _).1]; exact (gTor_bounds (S := S) hR0 B P _).2))
    simp only [ψ]
    rw [integral_add (integrableOn_const (by simp)) (hgi.const_mul _), setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, MeasureTheory.integral_const_mul]
    have : 0 ≤ 8 * (2 * M) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hgI this
    linarith
  -- horizontal bound from `horiz3_torus`
  have hTor := horiz3_torus (bs := bs7) (T₁ := L) (T₂ := T7) (K := KTM R) (N := 2 * B + 1) (Kc := 1)
    (Y := (Ytor S) B P) (P := P) (R := R) (δ := 1) one_pos
    (fun i => by
      unfold Ytor
      have := S.succ_ge (-(B : ℤ) + i)
      rw [show -(B : ℤ) + ((i + 1 : ℕ) : ℤ) = -(B : ℤ) + i + 1 by push_cast; ring]
      linarith)
    (fun i hi i' hi' => by
      unfold Ytor
      have a1 := hY3B (-(B : ℤ) + i) (by simp only [Finset.mem_Icc]; constructor <;> omega)
      have a2 := hY3B (-(B : ℤ) + i') (by simp only [Finset.mem_Icc]; constructor <;> omega)
      have : |S.Y3 (-(B : ℤ) + i) + P / 2 - (S.Y3 (-(B : ℤ) + i') + P / 2)| ≤ |S.Y3 (-(B : ℤ) + i)| + |S.Y3 (-(B : ℤ) + i')| := by
        rw [show S.Y3 (-(B : ℤ) + i) + P / 2 - (S.Y3 (-(B : ℤ) + i') + P / 2) =
          S.Y3 (-(B : ℤ) + i) - S.Y3 (-(B : ℤ) + i') by ring]; exact abs_sub _ _
      simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B])
    L_pos T7_pos hP (by linarith) (KTM_cover hR0)
    (fun i hi => by
      unfold Ytor
      have a1 := hY3B (-(B : ℤ) + i) (by simp only [Finset.mem_Icc]; constructor <;> omega)
      rw [abs_le] at a1
      push_cast
      constructor <;> (simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B]))
  have hTor' : ∫ y' in (0 : ℝ)..1, (gTor S) R B P y' ≤
      2 * ((bs7.card : ℝ) * (L * T7)⁻¹) ^ 2 * (P⁻¹ ^ 2 * (8 * (((2 * B + 1 : ℕ) : ℝ)) * (⌈P⌉₊ + 1 + P / 1))) *
        Cw3 R L T7 * ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ) := hTor
  -- arithmetic
  set S3 := ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ)
  have hS3 : 0 ≤ S3 := tsum_nonneg (fun _ => by positivity)
  have hCw := Cw3_le hR
  have hK0 : 0 ≤ K0 := by unfold K0; positivity
  set A0 := ((bs7.card : ℝ) * (L * T7)⁻¹) ^ 2
  have hA0 : 0 ≤ A0 := by positivity
  have hceil : (⌈P⌉₊ : ℝ) ≤ P + 1 := (Nat.ceil_lt_add_one hP.le).le
  have hP1 : 2 ≤ P := by simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have hN : (((2 * B + 1 : ℕ) : ℝ)) ≤ 4 * M := by push_cast; linarith
  have hfac : P * (P⁻¹ ^ 2 * (8 * (((2 * B + 1 : ℕ) : ℝ)) * (⌈P⌉₊ + 1 + P / 1))) ≤ 96 * M := by
    rw [div_one]
    have e : P * (P⁻¹ ^ 2 * (8 * (((2 * B + 1 : ℕ) : ℝ)) * (⌈P⌉₊ + 1 + P))) =
        8 * (((2 * B + 1 : ℕ) : ℝ)) * ((⌈P⌉₊ + 1 + P) / P) := by field_simp
    rw [e]
    have : (⌈P⌉₊ + 1 + P) / P ≤ 3 := by rw [div_le_iff₀ hP]; linarith
    have hN0 : (0 : ℝ) ≤ (((2 * B + 1 : ℕ) : ℝ)) := Nat.cast_nonneg _
    nlinarith
  have hfin : 1 / (2 * M) ^ 3 * ∫ y in Set.Icc (-M) M, ∫ u in sqBox M,
      ((ballCount3 (lam3D S) (y, u) R : ℝ) - μ) ^ 2 ≤ 2 * V ^ 2 + Ch * R ^ 2 := by
    have hM3 : 0 < (2 * M) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM3]
    refine hmono.trans (hψ.trans ?_)
    have hP' : P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y' ≤ 96 * M * (2 * A0 * Cw3 R L T7 * S3) := by
      have h0 : 0 ≤ P := hP.le
      calc P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y'
          ≤ P * (2 * A0 * (P⁻¹ ^ 2 * (8 * (((2 * B + 1 : ℕ) : ℝ)) * (⌈P⌉₊ + 1 + P / 1))) * Cw3 R L T7 * S3) :=
            mul_le_mul_of_nonneg_left hTor' h0
        _ = (P * (P⁻¹ ^ 2 * (8 * (((2 * B + 1 : ℕ) : ℝ)) * (⌈P⌉₊ + 1 + P / 1)))) * (2 * A0 * Cw3 R L T7 * S3) := by ring
        _ ≤ 96 * M * (2 * A0 * Cw3 R L T7 * S3) := by
            apply mul_le_mul_of_nonneg_right hfac
            have : 0 ≤ Cw3 R L T7 := by unfold Cw3; positivity
            positivity
    have hCw' : 2 * A0 * Cw3 R L T7 * S3 ≤ 2 * A0 * (K0 * R ^ 2) * S3 := by
      have := mul_le_mul_of_nonneg_left hCw (by positivity : (0 : ℝ) ≤ 2 * A0)
      exact mul_le_mul_of_nonneg_right this hS3
    unfold Ch
    have hM2 : 0 ≤ 8 * (2 * M) ^ 2 := by positivity
    have e1 : 8 * (2 * M) ^ 2 * (96 * M * (2 * A0 * (K0 * R ^ 2) * S3)) =
        768 * A0 * K0 * S3 * R ^ 2 * (2 * M) ^ 3 := by ring
    have e2 : 2 * M * (2 * (2 * M) ^ 2 * V ^ 2) = 2 * V ^ 2 * (2 * M) ^ 3 := by ring
    have hP'' : P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y' ≤ 96 * M * (2 * A0 * (K0 * R ^ 2) * S3) :=
      hP'.trans (mul_le_mul_of_nonneg_left hCw' (by positivity))
    have h8 := mul_le_mul_of_nonneg_left hP'' hM2
    rw [e1] at h8
    have e3 : (2 * V ^ 2 + 768 * A0 * K0 * S3 * R ^ 2) * (2 * M) ^ 3 =
        2 * V ^ 2 * (2 * M) ^ 3 + 768 * A0 * K0 * S3 * R ^ 2 * (2 * M) ^ 3 := by ring
    calc 2 * M * (2 * (2 * M) ^ 2 * V ^ 2) +
          8 * (2 * M) ^ 2 * (P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y')
        ≤ 2 * V ^ 2 * (2 * M) ^ 3 + 768 * A0 * K0 * S3 * R ^ 2 * (2 * M) ^ 3 := by
          rw [e2]; linarith
      _ = (2 * V ^ 2 + 768 * A0 * K0 * S3 * R ^ 2) * (2 * M) ^ 3 := e3.symm
      _ = _ := by simp only [A0, S3]
  exact hfin

/-- **Criterion.** A separated stacking of periodic Σ7 planes is hyperuniform as soon as its
vertical part is `o(R^{3/2})`, uniformly in the height. -/
theorem isHyperuniform3_of_vertical (S : Stack) (μ : ℝ → ℝ)
    (hV : ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ (y : ℝ) (B : ℕ), |y| + R < B →
      |kap2 * Svert S R B y - μ R| ≤ ε * (R * Real.sqrt R)) :
    IsHyperuniform3 (lam3D S) := by
  refine ⟨μ, fun ε hε => ?_⟩
  obtain ⟨R₁, hR₁⟩ := hV (Real.sqrt (ε / 4)) (Real.sqrt_pos.mpr (by positivity))
  have hCh : 0 ≤ Ch := by
    unfold Ch K0
    have : 0 ≤ ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ) := tsum_nonneg (fun _ => by positivity)
    positivity
  refine ⟨max (max 1 R₁) (2 * Ch / ε), fun R hR M₀ => ?_⟩
  have hR1 : 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hRR₁ : R₁ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRC : 2 * Ch / ε ≤ R := le_trans (le_max_right _ _) hR
  set M := max (max M₀ (R + 10)) (max L T7)
  refine ⟨M, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  set V := Real.sqrt (ε / 4) * (R * Real.sqrt R)
  have hV0 : 0 ≤ V := by positivity
  have hb := boxVar3_le S (μ := μ R) (V := V) hR1 (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _)) hV0
    (fun (y : ℝ) (hy : |y| ≤ M) (B : ℕ) (hB : M + R < (B : ℝ)) =>
      hR₁ R hRR₁ y B (lt_of_le_of_lt (by linarith [hy] : |y| + R ≤ M + R) hB))
  refine hb.trans ?_
  have hV2 : V ^ 2 = ε / 4 * R ^ 3 := by
    simp only [V]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]; ring
  have hC : Ch * R ^ 2 ≤ ε / 2 * R ^ 3 := by
    have : Ch ≤ ε / 2 * R := by rw [div_le_iff₀ hε] at hRC; linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg R)
    nlinarith
  rw [hV2]; nlinarith

end

end TorquatoStillinger.Gen3
