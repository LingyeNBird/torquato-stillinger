module

public import TorquatoStillinger.Laminate3DTM.Bridge

@[expose] public section


/-!
# The 3D Thue–Morse laminate is hyperuniform

Copies of the periodic Σ7 laminate stacked at the Thue–Morse heights `blockBaseY omegaTM n`.
The box variance splits into

* a vertical part `≤ 2 κ₂² (C R)²` (`vert_TM`: the parabolic kernel sums to its mean up to `O(R)`), and
* a horizontal part `O(R²)` (`horiz3_torus`: Fourier in the planes, large sieve in the heights,
  3D ball decay).

So `σ²(R) = O(R²) = o(R³)`: **hyperuniform**, on the side `|λ₂| < λ₁^{-1/2}` of the conjectured
three-dimensional threshold (here `λ₂ = 0`).
-/

namespace TorquatoStillinger.TM3

noncomputable section

open MeasureTheory Set Finset Function

/-! ### Vertical part -/

lemma Y3_step_le (n : ℤ) : Y3 (n + 1) - Y3 n ≤ hB := by
  unfold Y3 Y; rw [blockBaseY_succ]; linarith [blockHeight_le_hB (omegaTM n)]

lemma Y3_abs_le (n : ℤ) : |Y3 n| ≤ |(n : ℝ)| * hB := by
  have hB0 := hB_pos
  have key : ∀ k : ℕ, ∀ a : ℤ, |Y3 (a + k) - Y3 a| ≤ k * hB := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have h1 := Y3_step_le (a + k)
      have h2 := Y3_succ_ge (a + k)
      have h3 := ih a
      rw [show a + ((k + 1 : ℕ) : ℤ) = (a + k) + 1 by push_cast; ring]
      rw [abs_le] at h3 ⊢; push_cast
      constructor <;> linarith
  rcases le_total 0 n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    have := key k 0
    rw [zero_add, Y3_zero, sub_zero] at this
    simpa [abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)] using this
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
    have := key k (-k)
    rw [show -(k : ℤ) + k = 0 by ring, Y3_zero, zero_sub, abs_neg] at this
    push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]; exact this

lemma lamTM_ge_one : 1 ≤ lamTM := by unfold lamTM; linarith [hA_gt, hB_gt]

/-- The vertical kernel sum over `Icc` is the one of `vert_TM`. -/
lemma Svert_eq {R y M : ℝ} (hR : 0 ≤ R) (hy : |y| ≤ M) (B : ℕ) (hB : M + R < B) :
    Svert R B y = ∑ n ∈ Finset.Ico (-(4 * B : ℤ)) (4 * B), Gz R (Y n - y) := by
  have hB1 : 1 ≤ B := by
    have h0 : (0 : ℝ) < B := by linarith [abs_nonneg y]
    exact_mod_cast h0
  unfold Svert
  refine Finset.sum_subset (fun n hn => by
    simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_Ico]; constructor <;> omega) (fun n _ hn => ?_)
  simp only [Finset.mem_Icc, not_and_or, not_le] at hn
  have hnB : (B : ℝ) < |(n : ℝ)| := by
    rcases hn with h | h
    · have : (n : ℝ) < -(B : ℝ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) B])]; linarith
    · have : (B : ℝ) < n := by exact_mod_cast h
      rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) B])]; exact this
  have h1 := abs_Y3_ge n
  have : R < |Y3 n - y| := by
    have := abs_sub_abs_le_abs_sub (Y3 n) y
    linarith
  unfold Gz; rw [max_eq_right]
  have : R ^ 2 < (Y3 n - y) ^ 2 := by rw [← sq_abs (Y3 n - y)]; nlinarith
  show R ^ 2 - (Y n - y) ^ 2 ≤ 0
  have : Y n = Y3 n := rfl
  rw [this]; linarith

/-- The vertical constant. -/
def Cv : ℝ := 18 * lamTM + 10 * |dTM| + |dTM| * lamTM

lemma vert_bound {R y M : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ M) (B : ℕ) (hB : M + R < B) (hB2 : 2 ≤ B) :
    |Svert R B y - 8 * R ^ 3 / (3 * lamTM)| ≤ Cv * R := by
  rw [Svert_eq (by linarith) hy B hB]
  have hl := lamTM_ge_one
  have hJ : R + |y| + 2 * lamTM ≤ 2 * (B : ℕ) * lamTM := by
    have hB' : (M + R : ℝ) < B := hB
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB2
    nlinarith [abs_nonneg y]
  have h := vert_TM R y (by linarith) B hJ
  refine h.trans ?_
  unfold Cv
  have hd := abs_nonneg dTM
  have h1 : |dTM| * lamTM ≤ |dTM| * lamTM * R := by
    have : 0 ≤ |dTM| * lamTM := mul_nonneg hd (by linarith)
    nlinarith
  nlinarith

/-! ### Splitting at a fixed height -/

lemma slice_split {M R y μ : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hy : |y| ≤ M) (B : ℕ) :
    ∫ u in sqBox M, ((ballCount3 lam3D (y, u) R : ℝ) - μ) ^ 2 ≤
      2 * (2 * M) ^ 2 * (kap2 * Svert R B y - μ) ^ 2 +
        2 * ∫ u in sqBox M, ((ballCount3 lam3D (y, u) R : ℝ) - kap2 * Svert R B y) ^ 2 := by
  have hint1 := integrableOn_slice M R μ y hM.le hR hy
  have hint2 := integrableOn_slice M R (kap2 * Svert R B y) y hM.le hR hy
  have hbox : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume (sqBox M) ≠ ⊤ := by
    unfold sqBox; rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  have hc : IntegrableOn (fun _ : Vec2 => 2 * (kap2 * Svert R B y - μ) ^ 2) (sqBox M) :=
    integrableOn_const hfin
  have hmono := setIntegral_mono_on hint1 (hc.add (hint2.const_mul 2)) hbox
    (fun u _ => by
      show ((ballCount3 lam3D (y, u) R : ℝ) - μ) ^ 2 ≤
        2 * (kap2 * Svert R B y - μ) ^ 2 + 2 * ((ballCount3 lam3D (y, u) R : ℝ) - kap2 * Svert R B y) ^ 2
      nlinarith [sq_nonneg ((kap2 * Svert R B y - μ) - ((ballCount3 lam3D (y, u) R : ℝ) - kap2 * Svert R B y))])
  simp only [Pi.add_apply] at hmono
  rw [integral_add hc (hint2.const_mul 2), setIntegral_const,
    sqBox_real_volume M hM.le, smul_eq_mul, MeasureTheory.integral_const_mul] at hmono
  linarith

lemma gTor_shift_le {R M P : ℝ} (hR : 0 ≤ R) (B : ℕ) (hP : 0 < P) (hMP : 2 * M ≤ P) (hM : 0 ≤ M) :
    ∫ y in (-M)..M, gTor R B P (y / P + 1 / 2) ≤ P * ∫ y' in (0 : ℝ)..1, gTor R B P y' := by
  have hgm : Measurable (fun y => gTor R B P (y / P + 1 / 2)) :=
    (gTor_meas R B P).comp (by fun_prop)
  have hgi : ∀ a b : ℝ, IntervalIntegrable (fun y => gTor R B P (y / P + 1 / 2)) volume a b := fun a b =>
    bounded_interval_integrable hgm (CFt R B ^ 2) (fun y => by
      rw [abs_of_nonneg (gTor_bounds hR B P _).1]; exact (gTor_bounds hR B P _).2) a b
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) (c := -(P / 2)) (d := P / 2)
    (show -(P / 2) ≤ -M by linarith) (show -M ≤ M by linarith) (show M ≤ P / 2 by linarith)
    (Filter.Eventually.of_forall (fun y => (gTor_bounds hR B P _).1)) (hgi _ _)
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_comp_div_add (fun y' => gTor R B P y') hP.ne' (1 / 2), smul_eq_mul]
  congr 2 <;> field_simp <;> ring

/-! ### The main bound -/

/-- Constant of the horizontal part (per `R²`). -/
def K0 : ℝ := ((1 / Real.pi + 1 / (2 * Real.pi ^ 2 * c3 L T7)) / c3 L T7 ^ 2) ^ 2

/-- The total constant. -/
def Ctot : ℝ := 2 * (kap2 * Cv) ^ 2 +
  768 * ((bs7.card : ℝ) * (L * T7)⁻¹) ^ 2 * K0 * ∑' v : Fin 3 → ℤ, ‖v‖ ^ (-4 : ℝ)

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

set_option maxHeartbeats 8000000 in
theorem boxVar3_TM_le {R M : ℝ} (hR : 1 ≤ R) (hML : L ≤ M) (hMT : T7 ≤ M) (hMR : R + 10 ≤ M) :
    boxVar3 lam3D M R (kap2 * (8 * R ^ 3 / (3 * lamTM))) ≤ Ctot * R ^ 2 := by
  have hR0 : 0 ≤ R := by linarith
  have hM : 0 < M := by linarith
  set μ := kap2 * (8 * R ^ 3 / (3 * lamTM))
  set B : ℕ := ⌈M + R⌉₊ + 2 with hBdef
  have hB1 : M + R < B := by
    have := Nat.le_ceil (M + R); simp only [hBdef]; push_cast; linarith
  have hB2 : 2 ≤ B := by simp only [hBdef]; omega
  have hBle : (B : ℝ) ≤ M + R + 3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M + R by linarith); simp only [hBdef]; push_cast; linarith
  have hhB := hB_pos
  set P : ℝ := 4 * (B * hB + M + R + 1) with hPdef
  have hP : 0 < P := by positivity
  have hY3B : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |Y3 n| ≤ B * hB := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    refine (Y3_abs_le n).trans (mul_le_mul_of_nonneg_right ?_ hhB.le)
    have h1 : ((-(B : ℤ) : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h2 : (n : ℝ) ≤ ((B : ℤ) : ℝ) := by exact_mod_cast hn.2
    push_cast at h1 h2
    rw [abs_le]; constructor <;> linarith
  have hfar : ∀ y, |y| ≤ M → ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |y - Y3 n| + R < P := by
    intro y hy n hn
    have := hY3B n hn
    have : |y - Y3 n| ≤ |y| + |Y3 n| := abs_sub _ _
    simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B]
  -- Fubini
  have hint := integrableOn_ballCount3 M R μ hM.le hR0
  unfold boxVar3
  unfold box3 at hint ⊢
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  have hinner : IntegrableOn (fun y => ∫ u in sqBox M, ((ballCount3 lam3D (y, u) R : ℝ) - μ) ^ 2)
      (Set.Icc (-M) M) := by
    have h1 : Integrable (fun z : Vec3 => ((ballCount3 lam3D z R : ℝ) - μ) ^ 2)
        (((volume : Measure ℝ).restrict (Set.Icc (-M) M)).prod ((volume : Measure Vec2).restrict (sqBox M))) := by
      rw [Measure.prod_restrict]; exact hint
    exact h1.integral_prod_left
  -- the vertical constant
  set V := kap2 * Cv * R
  have hk := kap2_pos
  have hV : ∀ y, |y| ≤ M → (kap2 * Svert R B y - μ) ^ 2 ≤ V ^ 2 := by
    intro y hy
    have h := vert_bound hR hy B hB1 hB2
    have : |kap2 * Svert R B y - μ| ≤ V := by
      simp only [μ, V]
      rw [show kap2 * Svert R B y - kap2 * (8 * R ^ 3 / (3 * lamTM)) =
        kap2 * (Svert R B y - 8 * R ^ 3 / (3 * lamTM)) by ring, abs_mul, abs_of_pos hk, mul_assoc]
      exact mul_le_mul_of_nonneg_left h hk.le
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  -- pointwise in the height
  set ψ : ℝ → ℝ := fun y => 2 * (2 * M) ^ 2 * V ^ 2 + 8 * (2 * M) ^ 2 * gTor R B P (y / P + 1 / 2)
  have hpt : ∀ y ∈ Set.Icc (-M) M, ∫ u in sqBox M, ((ballCount3 lam3D (y, u) R : ℝ) - μ) ^ 2 ≤ ψ y := by
    intro y hy
    have hy' : |y| ≤ M := abs_le.mpr hy
    have s1 := slice_split (μ := μ) hM hR0 hy' B
    have s2 := H1 hM hR0 hy' hML hMT B hB1.le
    rw [H2 hR0 B (hfar y hy')] at s2
    have := hV y hy'
    simp only [ψ]
    nlinarith [sq_nonneg M]
  have hψi : IntegrableOn ψ (Set.Icc (-M) M) := by
    have hgm : Measurable (fun y => gTor R B P (y / P + 1 / 2)) := (gTor_meas R B P).comp (by fun_prop)
    refine (integrableOn_const (by simp)).add ?_
    refine (Measure.integrableOn_of_bounded (M := CFt R B ^ 2) (by simp) hgm.aestronglyMeasurable
      (ae_of_all _ (fun y => ?_))).const_mul _
    rw [Real.norm_eq_abs, abs_of_nonneg (gTor_bounds hR0 B P _).1]; exact (gTor_bounds hR0 B P _).2
  have hmono := setIntegral_mono_on hinner hψi measurableSet_Icc hpt
  -- evaluate the bound
  have hgI : ∫ y in Set.Icc (-M) M, gTor R B P (y / P + 1 / 2) ≤ P * ∫ y' in (0 : ℝ)..1, gTor R B P y' := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact gTor_shift_le hR0 B hP (by simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B]) hM.le
  have hψ : ∫ y in Set.Icc (-M) M, ψ y ≤
      (2 * M) * (2 * (2 * M) ^ 2 * V ^ 2) + 8 * (2 * M) ^ 2 * (P * ∫ y' in (0 : ℝ)..1, gTor R B P y') := by
    have hgm : Measurable (fun y => gTor R B P (y / P + 1 / 2)) := (gTor_meas R B P).comp (by fun_prop)
    have hgi : IntegrableOn (fun y => gTor R B P (y / P + 1 / 2)) (Set.Icc (-M) M) :=
      Measure.integrableOn_of_bounded (M := CFt R B ^ 2) (by simp) hgm.aestronglyMeasurable
        (ae_of_all _ (fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (gTor_bounds hR0 B P _).1]; exact (gTor_bounds hR0 B P _).2))
    simp only [ψ]
    rw [integral_add (integrableOn_const (by simp)) (hgi.const_mul _), setIntegral_const,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, MeasureTheory.integral_const_mul]
    have : 0 ≤ 8 * (2 * M) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hgI this
    linarith
  -- horizontal bound from `horiz3_torus`
  have hTor := horiz3_torus (bs := bs7) (T₁ := L) (T₂ := T7) (K := KTM R) (N := 2 * B + 1) (Kc := 1)
    (Y := Ytor B P) (P := P) (R := R) (δ := 1) one_pos
    (fun i => by
      unfold Ytor
      have := Y3_succ_ge (-(B : ℤ) + i)
      rw [show -(B : ℤ) + ((i + 1 : ℕ) : ℤ) = -(B : ℤ) + i + 1 by push_cast; ring]
      linarith)
    (fun i hi i' hi' => by
      unfold Ytor
      have a1 := hY3B (-(B : ℤ) + i) (by simp only [Finset.mem_Icc]; constructor <;> omega)
      have a2 := hY3B (-(B : ℤ) + i') (by simp only [Finset.mem_Icc]; constructor <;> omega)
      have : |Y3 (-(B : ℤ) + i) + P / 2 - (Y3 (-(B : ℤ) + i') + P / 2)| ≤ |Y3 (-(B : ℤ) + i)| + |Y3 (-(B : ℤ) + i')| := by
        rw [show Y3 (-(B : ℤ) + i) + P / 2 - (Y3 (-(B : ℤ) + i') + P / 2) =
          Y3 (-(B : ℤ) + i) - Y3 (-(B : ℤ) + i') by ring]; exact abs_sub _ _
      simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B])
    L_pos T7_pos hP (by linarith) (KTM_cover hR0)
    (fun i hi => by
      unfold Ytor
      have a1 := hY3B (-(B : ℤ) + i) (by simp only [Finset.mem_Icc]; constructor <;> omega)
      rw [abs_le] at a1
      push_cast
      constructor <;> (simp only [hPdef]; nlinarith [Nat.cast_nonneg (α := ℝ) B]))
  have hTor' : ∫ y' in (0 : ℝ)..1, gTor R B P y' ≤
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
      ((ballCount3 lam3D (y, u) R : ℝ) - μ) ^ 2 ≤ Ctot * R ^ 2 := by
    have hM3 : 0 < (2 * M) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM3]
    refine hmono.trans (hψ.trans ?_)
    have hP' : P * ∫ y' in (0 : ℝ)..1, gTor R B P y' ≤ 96 * M * (2 * A0 * Cw3 R L T7 * S3) := by
      have h0 : 0 ≤ P := hP.le
      calc P * ∫ y' in (0 : ℝ)..1, gTor R B P y'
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
    unfold Ctot
    simp only [V] at *
    have hM2 : 0 ≤ 8 * (2 * M) ^ 2 := by positivity
    have e1 : 8 * (2 * M) ^ 2 * (96 * M * (2 * A0 * (K0 * R ^ 2) * S3)) =
        768 * A0 * K0 * S3 * R ^ 2 * (2 * M) ^ 3 := by ring
    have e2 : 2 * M * (2 * (2 * M) ^ 2 * (kap2 * Cv * R) ^ 2) = 2 * (kap2 * Cv) ^ 2 * R ^ 2 * (2 * M) ^ 3 := by ring
    have hP'' : P * ∫ y' in (0 : ℝ)..1, gTor R B P y' ≤ 96 * M * (2 * A0 * (K0 * R ^ 2) * S3) :=
      hP'.trans (mul_le_mul_of_nonneg_left hCw' (by positivity))
    have h8 := mul_le_mul_of_nonneg_left hP'' hM2
    rw [e1] at h8
    have e3 : (2 * (kap2 * Cv) ^ 2 + 768 * A0 * K0 * S3) * R ^ 2 * (2 * M) ^ 3 =
        2 * (kap2 * Cv) ^ 2 * R ^ 2 * (2 * M) ^ 3 + 768 * A0 * K0 * S3 * R ^ 2 * (2 * M) ^ 3 := by ring
    calc 2 * M * (2 * (2 * M) ^ 2 * (kap2 * Cv * R) ^ 2) +
          8 * (2 * M) ^ 2 * (P * ∫ y' in (0 : ℝ)..1, gTor R B P y')
        ≤ 2 * (kap2 * Cv) ^ 2 * R ^ 2 * (2 * M) ^ 3 + 768 * A0 * K0 * S3 * R ^ 2 * (2 * M) ^ 3 := by
          rw [e2]; linarith
      _ = (2 * (kap2 * Cv) ^ 2 + 768 * A0 * K0 * S3) * R ^ 2 * (2 * M) ^ 3 := e3.symm
      _ = _ := by simp only [A0, S3]
  exact hfin

/-- **The 3D Thue–Morse laminate is hyperuniform.** -/
theorem lam3D_TM_hyperuniform : IsHyperuniform3 lam3D := by
  refine ⟨fun R => kap2 * (8 * R ^ 3 / (3 * lamTM)), fun ε hε => ⟨max 1 (Ctot / ε), fun R hR M₀ => ?_⟩⟩
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRC : Ctot / ε ≤ R := le_trans (le_max_right _ _) hR
  refine ⟨max (max M₀ (R + 10)) (max L T7), le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  have hb := boxVar3_TM_le hR1 (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
    (M := max (max M₀ (R + 10)) (max L T7))
  refine hb.trans ?_
  have hC : Ctot ≤ ε * R := by rw [div_le_iff₀ hε] at hRC; linarith
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  calc Ctot * R ^ 2 ≤ ε * R * R ^ 2 := mul_le_mul_of_nonneg_right hC hR2
    _ = ε * R ^ 3 := by ring

end

end TorquatoStillinger.TM3
