module

public import TorquatoStillinger.Laminate3DGen.Model
public import TorquatoStillinger.Laminate3D.PlaneKendall
public import TorquatoStillinger.Kendall.Horiz3

@[expose] public section


/-!
# From the 3D box variance to the torus bound (arbitrary stacking)

Generic version of `Laminate3DTM/Bridge.lean`.
-/

namespace TorquatoStillinger.Gen3

noncomputable section

open MeasureTheory Set Finset Function

variable {S : Stack}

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
def hY (S : Stack) (R y : ℝ) (B : ℕ) (x₁ x₂ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(B : ℤ)) B, (if (S.Y3 n - y) ^ 2 ≤ R ^ 2 then
    cKc bs7 L T7 ((rhoN S) R y n) (KTM R) x₁ x₂ - ((30 : ℕ) : ℝ) * (Real.pi * (rhoN S) R y n ^ 2) / (L * T7) else 0)

lemma rhoN_le {R y : ℝ} (hR : 0 ≤ R) (n : ℤ) : 0 ≤ (rhoN S) R y n ∧ (rhoN S) R y n ≤ R := by
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  unfold rhoN
  calc Real.sqrt (R ^ 2 - (S.Y3 n - y) ^ 2) ≤ Real.sqrt (R ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (S.Y3 n - y)])
    _ = R := Real.sqrt_sq hR

lemma E_eq {M R y : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hy : |y| ≤ M) (B : ℕ) (hB : M + R ≤ B)
    (u : Vec2) (hu : u ∈ sqBox M) :
    (ballCount3 (lam3D S) (y, u) R : ℝ) - kap2 * (Svert S) R B y =
      (hY S) R y B (Int.fract (u.1 / L)) (Int.fract (u.2 / T7)) := by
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

/-- Uniform bound for `(hY S)`. -/
def ChY (R : ℝ) (B : ℕ) : ℝ :=
  (2 * B + 1) * (Cb bs7 (KTM R) + ((30 : ℕ) : ℝ) * (Real.pi * R ^ 2) / (L * T7))

lemma hY_meas (R y : ℝ) (B : ℕ) : Measurable (uncurry ((hY S) R y B)) := by
  show Measurable (fun p : ℝ × ℝ => (hY S) R y B p.1 p.2)
  unfold hY
  refine Finset.measurable_sum _ (fun n _ => ?_)
  split_ifs
  · exact (cK_meas (bs := bs7) (T₁ := L) (T₂ := T7) (ρ := (rhoN S) R y n) (K := KTM R)).sub_const _
  · exact measurable_const

lemma hY_abs {R : ℝ} (hR : 0 ≤ R) (y : ℝ) (B : ℕ) (x₁ x₂ : ℝ) : |(hY S) R y B x₁ x₂| ≤ ChY R B := by
  unfold hY ChY
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |(if (S.Y3 n - y) ^ 2 ≤ R ^ 2 then
      cKc bs7 L T7 ((rhoN S) R y n) (KTM R) x₁ x₂ - ((30 : ℕ) : ℝ) * (Real.pi * (rhoN S) R y n ^ 2) / (L * T7) else 0)|
      ≤ Cb bs7 (KTM R) + ((30 : ℕ) : ℝ) * (Real.pi * R ^ 2) / (L * T7) := by
    intro n _
    have hL := L_pos; have hT := T7_pos; have hpi := Real.pi_pos
    have hc0 : 0 ≤ Cb bs7 (KTM R) := le_trans (abs_nonneg _) (cK_abs (bs := bs7) (T₁ := L) (T₂ := T7)
      (ρ := 0) (K := KTM R) 0 0)
    split_ifs
    · obtain ⟨h0, hle⟩ := rhoN_le (y := y) hR n
      have hm : ((30 : ℕ) : ℝ) * (Real.pi * (rhoN S) R y n ^ 2) / (L * T7) ≤
          ((30 : ℕ) : ℝ) * (Real.pi * R ^ 2) / (L * T7) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) hpi.le
      have hm0 : 0 ≤ ((30 : ℕ) : ℝ) * (Real.pi * (rhoN S) R y n ^ 2) / (L * T7) := by positivity
      have := cK_abs (bs := bs7) (T₁ := L) (T₂ := T7) (ρ := (rhoN S) R y n) (K := KTM R) x₁ x₂
      calc _ ≤ |cKc bs7 L T7 ((rhoN S) R y n) (KTM R) x₁ x₂| +
            |((30 : ℕ) : ℝ) * (Real.pi * (rhoN S) R y n ^ 2) / (L * T7)| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg hm0]; linarith
    · rw [abs_zero]; positivity
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  rw [show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega]; push_cast; ring

/-- **H1.** -/
theorem H1 {M R y : ℝ} (hM : 0 < M) (hR : 0 ≤ R) (hy : |y| ≤ M) (hML : L ≤ M) (hMT : T7 ≤ M)
    (B : ℕ) (hB : M + R ≤ B) :
    ∫ u in sqBox M, ((ballCount3 (lam3D S) (y, u) R : ℝ) - kap2 * (Svert S) R B y) ^ 2 ≤
      (2 * M) ^ 2 * (4 * ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, (hY S) R y B x₁ x₂ ^ 2) := by
  have hmeas : MeasurableSet (sqBox M) := measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_congr_fun hmeas (fun u hu => by
    show ((ballCount3 (lam3D S) (y, u) R : ℝ) - kap2 * (Svert S) R B y) ^ 2 =
      (fun a b => (hY S) R y B a b ^ 2) (Int.fract (u.1 / L)) (Int.fract (u.2 / T7))
    rw [E_eq hM.le hR hy B hB u hu])]
  have hm2 : Measurable (uncurry fun a b => (hY S) R y B a b ^ 2) := by
    show Measurable (fun p : ℝ × ℝ => (hY S) R y B p.1 p.2 ^ 2)
    exact (hY_meas R y B).pow_const 2
  have hb2 : ∀ a b, |(hY S) R y B a b ^ 2| ≤ ChY R B ^ 2 := fun a b => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_abs hR y B a b) 2
  have h := box_le_cells (fun a b => (hY S) R y B a b ^ 2) hm2 _ hb2 (fun a b => sq_nonneg _)
    L_pos T7_pos hML hMT
  have e : sqBox M = Icc (-M) M ×ˢ Icc (-M) M := rfl
  rw [e]
  have hM2 : 0 < (2 * M) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM2] at h
  linarith

/-! ### H2: the torus profile -/

/-- Torus heights. -/
def Ytor (S : Stack) (B : ℕ) (P : ℝ) (i : ℕ) : ℝ := S.Y3 (-(B : ℤ) + i) + P / 2

lemma sum_Ico_range (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.Ico a (a + n), f k = ∑ j ∈ Finset.range n, f (a + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]; ring

/-- Exceptional abscissae where a zero-radius crystal count is nonzero. -/
def S1 (K : ℕ) : Finset ℝ :=
  (bs7 ×ˢ Finset.Icc (-(K : ℤ)) K).image (fun q => (q.1.1 + q.2 * L) / L)

lemma cKc_zero_radius (K : ℕ) (x₁ x₂ : ℝ) (hx : x₁ ∉ S1 K) : cKc bs7 L T7 0 K x₁ x₂ = 0 := by
  unfold cKc
  refine Finset.sum_eq_zero (fun b hb => Finset.sum_eq_zero (fun m₁ hm₁ => Finset.sum_eq_zero (fun m₂ _ => ?_)))
  unfold psiD
  rw [if_neg]
  intro h
  have h1 : (L * x₁ - b.1 - m₁ * L) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (T7 * x₂ - b.2 - m₂ * T7)]
  have h2 : L * x₁ - b.1 - m₁ * L = 0 := by nlinarith [sq_nonneg (L * x₁ - b.1 - m₁ * L)]
  apply hx
  simp only [S1, Finset.mem_image, Finset.mem_product]
  refine ⟨(b, m₁), ⟨hb, hm₁⟩, ?_⟩
  have hL := L_pos
  field_simp; linarith

lemma Icc_m1_1 : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide

/-- **H2 (pointwise).** Off the finite set `S1`, the torus `Fsum` is the crystal error `(hY S)`. -/
lemma Fsum_eq_hY {R y P : ℝ} (hR : 0 ≤ R) (B : ℕ)
    (hfar : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |y - S.Y3 n| + R < P) (x₁ x₂ : ℝ) (hx : x₁ ∉ S1 (KTM R)) :
    Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R (y / P + 1 / 2)) x₁ x₂ =
      (hY S) R y B x₁ x₂ := by
  have hP : 0 < P := by
    have := hfar 0 (by simp); linarith [abs_nonneg (y - S.Y3 0)]
  unfold Fsum I3
  rw [Finset.sum_product]
  unfold hY
  rw [TM3.Icc_eq_Ico B, sum_Ico_range]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hn : -(B : ℤ) + i ∈ Finset.Icc (-(B : ℤ)) B := by
    have := Finset.mem_range.mp hi; simp only [Finset.mem_Icc]; constructor <;> omega
  have hfar' := hfar _ hn
  have harg : ∀ m : ℤ, P * (y / P + 1 / 2) - (Ytor S) B P i - m * P = (y - S.Y3 (-(B : ℤ) + i)) - m * P := by
    intro m; unfold Ytor; field_simp; ring
  have hzero : ∀ m : ℤ, m ≠ 0 → rho3 ((Ytor S) B P) P R (y / P + 1 / 2) (i, m) = 0 := by
    intro m hm
    unfold rho3; simp only
    rw [harg]
    apply Real.sqrt_eq_zero'.mpr
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have : R < |(y - S.Y3 (-(B : ℤ) + i)) - m * P| := by
      have h1 : |(m : ℝ) * P| ≤ |(y - S.Y3 (-(B : ℤ) + i)) - m * P| + |y - S.Y3 (-(B : ℤ) + i)| := by
        have := abs_sub_abs_le_abs_sub ((m : ℝ) * P) (y - S.Y3 (-(B : ℤ) + i))
        rw [abs_sub_comm] at this
        calc |(m : ℝ) * P| = |(y - S.Y3 (-(B : ℤ) + i)) - m * P - (y - S.Y3 (-(B : ℤ) + i))| := by
              rw [show (y - S.Y3 (-(B : ℤ) + i)) - m * P - (y - S.Y3 (-(B : ℤ) + i)) = -(m * P) by ring, abs_neg]
          _ ≤ _ := abs_sub _ _
      rw [abs_mul, abs_of_pos hP] at h1
      nlinarith
    have : R ^ 2 < ((y - S.Y3 (-(B : ℤ) + i)) - m * P) ^ 2 := by
      rw [← sq_abs ((y - S.Y3 (-(B : ℤ) + i)) - m * P)]; nlinarith
    linarith
  have hterm0 : ∀ m : ℤ, m ≠ 0 → cKc bs7 L T7 (rho3 ((Ytor S) B P) P R (y / P + 1 / 2) (i, m)) (KTM R) x₁ x₂ -
      ((bs7.card : ℕ) : ℝ) * (Real.pi * rho3 ((Ytor S) B P) P R (y / P + 1 / 2) (i, m) ^ 2) / (L * T7) = 0 := by
    intro m hm
    rw [hzero m hm, cKc_zero_radius _ x₁ x₂ hx]; ring
  simp only [Nat.cast_one]
  rw [Icc_m1_1]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hterm0 (-1) (by decide), hterm0 1 (by decide), zero_add, add_zero, bs7_card]
  -- the `m = 0` term
  have hr0 : rho3 ((Ytor S) B P) P R (y / P + 1 / 2) (i, 0) = Real.sqrt (R ^ 2 - (S.Y3 (-(B : ℤ) + i) - y) ^ 2) := by
    unfold rho3; simp only; rw [harg]; congr 1; push_cast; ring
  rw [hr0]
  split_ifs with hnear
  · rfl
  · push Not at hnear
    rw [Real.sqrt_eq_zero'.mpr (by linarith), cKc_zero_radius _ x₁ x₂ hx]; ring

/-- The torus profile `g(y') = ∫∫ Fsum(y')²`. -/
def gTor (S : Stack) (R : ℝ) (B : ℕ) (P y' : ℝ) : ℝ :=
  ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1,
    Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R y') x₁ x₂ ^ 2

lemma H2 {R y P : ℝ} (hR : 0 ≤ R) (B : ℕ)
    (hfar : ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |y - S.Y3 n| + R < P) :
    ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, (hY S) R y B x₁ x₂ ^ 2 = (gTor S) R B P (y / P + 1 / 2) := by
  unfold gTor
  have hnull : volume (↑(S1 (KTM R)) : Set ℝ) = 0 := (S1 (KTM R)).finite_toSet.measure_zero volume
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x₁ hx₁ _
  refine intervalIntegral.integral_congr (fun x₂ _ => ?_)
  show (hY S) R y B x₁ x₂ ^ 2 = _
  rw [Fsum_eq_hY hR B hfar x₁ x₂ hx₁]

lemma gTor_meas (R : ℝ) (B : ℕ) (P : ℝ) : Measurable ((gTor S) R B P) := by
  unfold gTor
  have hj := (FH3_meas (bs := bs7) (T₁ := L) (T₂ := T7) (K := KTM R) (N := 2 * B + 1) (Kc := 1)
    (Y := (Ytor S) B P) (P := P) (R := R)).pow_const 2
  have hin : Measurable (fun p : ℝ × ℝ => ∫ x₂ in (0 : ℝ)..1,
      Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R p.1) p.2 x₂ ^ 2) := by
    refine meas_param_gen (fun (p : ℝ × ℝ) x₂ =>
      Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R p.1) p.2 x₂ ^ 2) ?_ zero_le_one
    have e : (uncurry fun (p : ℝ × ℝ) x₂ =>
        Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R p.1) p.2 x₂ ^ 2) =
        (fun p : ℝ × ℝ × ℝ => Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R p.1) p.2.1 p.2.2 ^ 2) ∘
          (fun q : (ℝ × ℝ) × ℝ => (q.1.1, (q.1.2, q.2))) := by funext q; rfl
    rw [e]; exact hj.comp (by fun_prop)
  exact meas_param (fun y' x₁ => ∫ x₂ in (0 : ℝ)..1,
    Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R y') x₁ x₂ ^ 2) hin zero_le_one

/-- Uniform bound for the torus `Fsum`. -/
def CFt (R : ℝ) (B : ℕ) : ℝ :=
  ∑ q ∈ I3 (2 * B + 1) 1, (Cb bs7 (KTM R) + bs7.card * (Real.pi * R ^ 2) / (L * T7))

lemma Fsum_tor_abs {R : ℝ} (hR : 0 ≤ R) (B : ℕ) (P y' x₁ x₂ : ℝ) :
    |Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R y') x₁ x₂| ≤ CFt R B := by
  refine (Fsum_abs x₁ x₂).trans (Finset.sum_le_sum (fun q _ => ?_))
  have hq := rho3_bounds (Y := (Ytor S) B P) (P := P) hR y' q
  have hL := L_pos; have hT := T7_pos
  rw [abs_of_nonneg (by have := Real.pi_pos; positivity)]
  have : bs7.card * (Real.pi * rho3 ((Ytor S) B P) P R y' q ^ 2) / (L * T7) ≤ bs7.card * (Real.pi * R ^ 2) / (L * T7) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.1 hq.2 2) Real.pi_pos.le
  linarith

lemma gTor_bounds {R : ℝ} (hR : 0 ≤ R) (B : ℕ) (P y' : ℝ) :
    0 ≤ (gTor S) R B P y' ∧ (gTor S) R B P y' ≤ CFt R B ^ 2 := by
  unfold gTor
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one (fun x₁ _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun x₂ _ => sq_nonneg _))
  · have hin : ∀ x₁, ∫ x₂ in (0 : ℝ)..1,
        Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R y') x₁ x₂ ^ 2 ≤ CFt R B ^ 2 := by
      intro x₁
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := CFt R B ^ 2)
        (f := fun x₂ => Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R y') x₁ x₂ ^ 2)
        (fun x₂ _ => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (Fsum_tor_abs hR B P y' x₁ x₂) 2)
      simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans this
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := CFt R B ^ 2)
      (f := fun x₁ => ∫ x₂ in (0 : ℝ)..1,
        Fsum bs7 L T7 (KTM R) (I3 (2 * B + 1) 1) (rho3 ((Ytor S) B P) P R y') x₁ x₂ ^ 2)
      (fun x₁ _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one
          (fun x₂ _ => sq_nonneg _))]
        exact hin x₁)
    simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this

/-- **H3.** Integration over the heights. -/
lemma H3 {R M P : ℝ} (hR : 0 ≤ R) (B : ℕ) (hP : 0 < P) (hMP : 2 * M ≤ P) (hM : 0 ≤ M)
    (hfar : ∀ y, |y| ≤ M → ∀ n ∈ Finset.Icc (-(B : ℤ)) B, |y - S.Y3 n| + R < P) :
    ∫ y in (-M)..M, ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, (hY S) R y B x₁ x₂ ^ 2 ≤
      P * ∫ y' in (0 : ℝ)..1, (gTor S) R B P y' := by
  have hcongr : ∫ y in (-M)..M, ∫ x₁ in (0 : ℝ)..1, ∫ x₂ in (0 : ℝ)..1, (hY S) R y B x₁ x₂ ^ 2 =
      ∫ y in (-M)..M, (gTor S) R B P (y / P + 1 / 2) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact H2 hR B (hfar y (abs_le.mpr ⟨hy.1, hy.2⟩))
  rw [hcongr]
  have hgm : Measurable (fun y => (gTor S) R B P (y / P + 1 / 2)) :=
    (gTor_meas R B P).comp (by fun_prop)
  have hgi : ∀ a b : ℝ, IntervalIntegrable (fun y => (gTor S) R B P (y / P + 1 / 2)) volume a b := fun a b =>
    bounded_interval_integrable hgm (CFt R B ^ 2) (fun y => by
      rw [abs_of_nonneg (gTor_bounds hR B P _).1]; exact (gTor_bounds hR B P _).2) a b
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) (c := -(P / 2)) (d := P / 2)
    (show -(P / 2) ≤ -M by linarith) (show -M ≤ M by linarith) (show M ≤ P / 2 by linarith)
    (Filter.Eventually.of_forall (fun y => (gTor_bounds hR B P _).1)) (hgi _ _)
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_comp_div_add (fun y' => (gTor S) R B P y') hP.ne' (1 / 2), smul_eq_mul]
  congr 2 <;> field_simp <;> ring

end

end TorquatoStillinger.Gen3
